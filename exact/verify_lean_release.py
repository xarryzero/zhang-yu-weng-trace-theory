"""Independently rebuild a dependency-closed selection of Lean release modules.

Run inside a pinned lake environment. No project oleans are imported from a
previous compiler run. The optional --resume flag accepts only a newly computed
source/dependency fingerprint from THIS working directory's prior successful run.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--src", type=Path, default=Path(__file__).resolve().parents[1] / "lean")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--journal",default="audit.json",help="Separate journal for a coordinated build lane in the same clean output.")
    parser.add_argument("targets", nargs="+")
    args = parser.parse_args()
    src, out = args.src.resolve(), args.out.resolve()
    known = {p.stem: p for p in src.glob("*.lean")}
    if src == out or src in out.parents:
        parser.error("Use a separate build directory outside the source tree.")
    if out.exists() and any(out.iterdir()) and not args.resume:
        parser.error("Use an empty output directory for an independent build.")
    out.mkdir(parents=True, exist_ok=True)
    if not re.fullmatch(r"audit[\w.-]*\.json",args.journal): parser.error("Invalid journal filename")
    manifest = out / args.journal
    old = json.loads(manifest.read_text(encoding="utf8")) if manifest.exists() else {"modules": {}}
    libs = []
    for folder in os.environ.get("LEAN_PATH", "").split(os.pathsep):
        if not folder:
            continue
        loc = Path(folder).resolve()
        if loc == src or loc == out or any((loc / (m + ".olean")).exists() for m in known):
            continue
        libs.append(str(loc))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out)] + libs))
    version = subprocess.check_output([args.lean, "--version"],text=True,encoding="utf8").strip()
    if old.get("lean",version) != version:
        parser.error("Resume requires the identical compiler.")
    old["lean"] = version
    old["mode"] = "source rebuild, warnings as errors, external dependencies only"
    source_hashes = {m: sha(p) for m,p in known.items()}
    imports = {}
    for m,p in known.items():
        names = re.findall(r"^import\s+([\w.]+)",p.read_text(encoding="utf-8-sig"),re.M)
        imports[m] = [n for n in names if n in known]
    visited = set()
    visiting = set()
    def build(m):
        if m not in known:
            raise ValueError("Unknown local module "+m)
        if m in visiting:
            raise ValueError("Circular local imports at "+m)
        if m in visited:
            return
        visiting.add(m)
        for d in imports[m]:
            build(d)
        visiting.remove(m)
        dependency_hashes = {d:old["modules"][d]["fingerprint"] for d in imports[m]}
        key = hashlib.sha256(json.dumps([version,source_hashes[m],dependency_hashes],sort_keys=True).encode()).hexdigest()
        object_file = out / (m + ".olean")
        prev = old["modules"].get(m,{})
        if args.resume and prev.get("fingerprint") != key:
            for other in out.glob("audit*.json"):
                if other == manifest: continue
                record = json.loads(other.read_text(encoding="utf8")).get("modules",{}).get(m,{})
                if record.get("fingerprint") == key:
                    prev = record
                    old["modules"][m] = record
                    break
        if args.resume and prev.get("fingerprint") == key and object_file.exists() and sha(object_file)==prev.get("object_sha256"):
            visited.add(m)
            return
        source = known[m]
        if sha(source) != source_hashes[m]:
            raise RuntimeError("Source changed during this pass: "+m)
        text = source.read_text(encoding="utf-8-sig")
        unsafe = re.search(r"(?m)^\s*(?:axiom|unsafe\s+(?:theorem|def))\s|\b(?:sorry|admit|native_decide|sorryAx|ofReduceBool)\b",text)
        if unsafe:
            raise RuntimeError(f"{m}: {unsafe.group().strip()} under proof-source audit")
        print("Checking",m,flush=True)
        start = time.monotonic()
        log = out / (m + ".log")
        with log.open("wb") as outlog:
            child = subprocess.run([args.lean,"-DwarningAsError=true","-o",str(object_file),source.name],cwd=src,env=env,
                                   stdout=outlog,stderr=subprocess.STDOUT,
                                   creationflags=(subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name == "nt" else 0))
        if child.returncode or not object_file.exists():
            print(log.read_text(encoding="utf8",errors="replace")[-2000:],file=sys.stderr)
            raise RuntimeError(f"{m} exited {child.returncode}")
        if sha(source) != source_hashes[m]:
            raise RuntimeError("Source changed while compiling "+m)
        old["modules"][m]={"fingerprint":key,"source_sha256":source_hashes[m],
             "object_sha256":sha(object_file),"dependencies":imports[m],
             "seconds":round(time.monotonic()-start,2),"exit":0}
        tmp = manifest.with_suffix(".tmp")
        tmp.write_text(json.dumps(old,indent=2,sort_keys=True)+"\n",encoding="utf8")
        tmp.replace(manifest)
        visited.add(m)
    for m in args.targets:
        build(m.removesuffix(".lean"))
    tmp = manifest.with_suffix(".tmp")
    tmp.write_text(json.dumps(old,indent=2,sort_keys=True)+"\n",encoding="utf8")
    tmp.replace(manifest)
    print(f"Verified {len(visited)} transitive modules for the requested targets.",flush=True)


if __name__=="__main__":
    main()


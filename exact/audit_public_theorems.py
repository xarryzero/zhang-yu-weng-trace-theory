"""Generate and validate the named public-theorem audit of the release sources."""
import argparse
import json
from pathlib import Path
import re

ROOTS = ["ZYWTrilogy","ReleaseAudit","Audit"]
ALLOWED = {"propext","Quot.sound","Classical.choice"}
NS = re.compile(r"^namespace\s+([\w.]+)")
START = re.compile(r"^(?:noncomputable\s+)?section\b")
DEC = re.compile(r"^(?:@\[[^]]+\]\s*)*(?:protected\s+)?(?:theorem|lemma)\s+([\w.']+)",re.UNICODE)


def declarations(src):
    manifest = {}
    modules = {}
    def read(m):
        if m in modules:
            return
        p = src / (m+".lean")
        text = p.read_text(encoding="utf-8-sig")
        deps = [d for d in re.findall(r"^import\s+([\w.]+)",text,re.M) if (src/(d+".lean")).exists()]
        modules[m] = deps
        for d in deps:
            read(d)
        stack = []
        for n,line in enumerate(text.splitlines(),1):
            ns = NS.match(line)
            if ns:
                stack.append(ns.group(1));continue
            if START.match(line):
                stack.append("");continue
            if re.match(r"^end(?:\s|$)",line):
                if stack: stack.pop()
                continue
            decl = DEC.match(line)
            if decl:
                name = ".".join([x for x in stack if x]+[decl.group(1)])
                if name in manifest:
                    raise ValueError("Duplicate declaration "+name)
                manifest[name] = [m,n]
    for m in ROOTS: read(m)
    return modules,dict(sorted(manifest.items()))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root",type=Path,default=Path(__file__).resolve().parents[1])
    ap.add_argument("--log",type=Path)
    ap.add_argument("--report",type=Path)
    args=ap.parse_args()
    src=args.root/"lean"
    deps,ds=declarations(src)
    check=src/"ZYWPublicAudit.lean"
    content="\n".join("import "+m for m in ROOTS)+"\n\n"+"\n".join("#print axioms "+n for n in ds)+"\n"
    if not args.log:
        check.write_text(content,encoding="utf8")
        print(f"Generated {len(ds)} named public theorem checks for {len(deps)} dependency-closed modules.")
        return
    if check.read_text(encoding="utf8")!=content:
        raise RuntimeError("Stale generated audit source")
    text=args.log.read_text(encoding="utf-8-sig")
    printed={}
    for name,none,axioms in re.findall(r"'([\w.']+)' (does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",text):
        ax=sorted(a.strip() for a in axioms.split(",") if a.strip())
        if set(ax)-ALLOWED:
            raise RuntimeError(f"{name}: unexpected axiom {ax}")
        printed[name]=ax
    if set(printed)!=set(ds):
        raise RuntimeError(f"Missing {set(ds)-set(printed)}, unexpected {set(printed)-set(ds)}")
    report={"named_public_theorems":len(ds),"source_modules":len(deps),"allowed_axioms":sorted(ALLOWED),
            "declarations":{n:{"module":m,"line":line,"axioms":printed[n]} for n,(m,line) in ds.items()}}
    if args.report: args.report.write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n",encoding="utf8")
    print(f"Verified all {len(ds)} public declaration axiom reports.")
if __name__=="__main__":main()


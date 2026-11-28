# Zhang–Yu–Weng Trilogy

**Sharp spectral bounds, alternating extremality and Hermitian realization in tenth-order noncommutative trace theory**

[Kaizhe Zhang](https://orcid.org/0009-0007-5676-122X), Jialong Yu and Meirui Weng contributed equally and share first authorship.

[Zenodo preprint DOI](https://doi.org/10.5281/zenodo.24592812) · [Zenodo software DOI](https://doi.org/10.5281/zenodo.24592586) · [Research preprint (PDF)](paper/note.pdf) · [English poster](figures/poster-EN.pdf) · [中文海报](figures/poster-ZH.pdf) · [Lean verification](reports/LEAN_VERIFICATION.md)

Five copies of each of two matrices can be multiplied in 252 distinct orders. This project asks how the trace of the alternating product compares with those 252 traces when the matrices are positive semidefinite. The three results address restricted configurations and a reduction on a Hermitian pencil. The general three-dimensional (5,5) product bound remains open in this investigation.

1. **Spectral-Diameter Theorem.** For the explicit fixed matrix in the manuscript, the mean trace minus the alternating trace is bounded below by the fifth power of the first matrix's spectral diameter times the optimal constant `4299809774490/181561972207`. Lean checks the fixed spectrum and the complete equality locus.
2. **Alternation Theorem.** For independently ordered nonnegative spectra and a Householder reflection with normal `(t,1,1)`, every word has trace at least `tr((AB)^5)` when `t² ≥ 2`. For nonalternating words equality holds precisely when the matrices commute. The reflection threshold formula `800t⁴(t²−2) / [3(t²+2)⁴]` is the designated mixed coefficient of the averaged trace gap. The full coefficient list is nonnegative exactly when `t = 0` or `t² ≥ 2`.
3. **Realization Theorem.** With the first factor diagonal and of simple ordered spectrum, every complex Hermitian positive semidefinite second factor has a real symmetric positive semidefinite representative that preserves the characteristic pencil and the mean word trace while weakly increasing the alternating trace.

All three theorems passed two Lean 4 source builds. The independent build checked 94 modules, the audits agreed on axiom dependencies for 375 public theorems and lemmas, and an independent Python replay multiplied integer matrices at all 126,126 grid entries. The 252 words fall into 26 cyclic classes. The integer coefficient tables have 77,468 positive entries and 48,658 zeros. [Statement mapping](reports/THEOREM_LEAN_CORRESPONDENCE.md) · [Historical priority audit](reports/PRIORITY_AUDIT.md)

## Reproduce the verification

Install the pinned Lean toolchain via Elan and use Python 3 for the recompile driver. From the repository root, run the Lean checks in sequence. The memory-intensive closed arithmetic equalities are compiled one at a time.

```sh
cd lean
lake exe cache get
lake env python ../exact/verify_lean_release.py --out ../fresh-kernel ZYWPublicAudit
python ../exact/audit_public_theorems.py --log ../fresh-kernel/ZYWPublicAudit.log
```

From the repository root, reproduce the exact calculations.

```sh
python -m pip install -r requirements.txt
python exact/replay_words.py
python exact/replay_reflection.py
python exact/principal_angles.py
python exact/replay_diameter.py
```

The preprint builds from `paper/note.tex` with Tectonic. Run `tectonic -X compile note.tex` in `paper/`. The Chinese poster uses SimHei. Any required local font retains its own license.

AI tools assisted with mathematical exploration, formalization, independent computational checks, literature searches and manuscript preparation. The reported proof verification uses the Lean kernel and exact integer arithmetic.

## Cite and reuse

Please cite the manuscript and this software release using [CITATION.cff](CITATION.cff). The manuscript and project artwork use CC BY 4.0. Original Lean and Python code and the generated integer certificates use MIT. [License details](LICENSES.md)

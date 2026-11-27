# Lean 4 verification

Both builds check the three core statements with Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The independent build compiled 94 project modules from source, including all 26 packed arithmetic equalities. The two runs agree on the axiom dependencies of all 375 named public theorems and lemmas. The axiom set is `propext`, `Classical.choice`, and `Quot.sound`. Of the audited declarations, 37 use zero axioms.

* [Theorem-to-Lean correspondence](THEOREM_LEAN_CORRESPONDENCE.md)
* [Independent build provenance and source hashes](INDEPENDENT_BUILD.json)
* [Declaration-level axiom record](PUBLIC_AXIOMS.json)
* [Primary axiom output](PUBLIC_AXIOMS.log)
* [Independent axiom output](INDEPENDENT_AXIOMS.log)

Lean checks the physical matrix words and their exact equality conditions. It proves equality of the archived coefficients and the original trace gap via injective signed mixed-radix encoding. Tensor interpolation unisolvence and the equality of the direct integer matrix products with the stored polynomials at all 126,126 grid entries also have Lean declarations. A separate Python implementation checks the grid by direct integer matrix multiplication.

import Words
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Tactic.NoncommRing
namespace BMV55.Mixed
noncomputable section
abbrev E := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Algebra6 (H : Type*) [Ring H] := AddMonoidAlgebra H E
variable {H : Type*} [Ring H]
def mono (d : E) (x : H) : Algebra6 H := AddMonoidAlgebra.single d x
def aa (P R : H) : Algebra6 H := mono (1,0,0,0,0,0) 1 + mono (0,1,0,0,0,0) P + mono (0,0,1,0,0,0) R
def bb (S T : H) : Algebra6 H := mono (0,0,0,1,0,0) 1 + mono (0,0,0,0,1,0) S + mono (0,0,0,0,0,1) T
def alt (A B : Algebra6 H) : ℕ → Algebra6 H
| 0 => 1
| n+1 => (if n%2 = 1 then A else B) * alt A B n
theorem alt_ten (A B : Algebra6 H) : alt A B 10 = (A*B)^5 := by
  norm_num [alt,pow_succ,mul_assoc]
lemma mono_at (x : H) (m d : E) (p : Algebra6 H) :
    (mono m x * p) (m+d) = x * p d :=
  AddMonoidAlgebra.single_mul_apply_aux _ _ _ _ _ fun _ _ => add_left_cancel_iff
lemma wleft (A B : Algebra6 H) (n : ℕ) : wordSum A B (n+1) 0 = A * wordSum A B n 0 := by
  cases n <;> simp [wordSum,pow_succ']
lemma wright (A B : Algebra6 H) (n : ℕ) : wordSum A B 0 (n+1) = B * wordSum A B 0 n := by
  simp [wordSum,pow_succ']
lemma apply_add (p q : Algebra6 H) (k : E) : (p+q) k = p k + q k := rfl
lemma spreadA (P R : H) (f : Algebra6 H) (k : E) :
 (aa P R * f) k = (mono (1,0,0,0,0,0) (1 : H) * f) k + (mono (0,1,0,0,0,0) P * f) k + (mono (0,0,1,0,0,0) R * f) k := by simp only [aa,add_mul,apply_add]
lemma spreadB (S T : H) (f : Algebra6 H) (k : E) :
 (bb S T * f) k = (mono (0,0,0,1,0,0) (1 : H) * f) k + (mono (0,0,0,0,1,0) S * f) k + (mono (0,0,0,0,0,1) T * f) k := by simp only [bb,add_mul,apply_add]
lemma zero0 (x : H) (p : Algebra6 H) (d1 d2 d3 d4 d5 : ℕ) :
  (mono (1, 0, 0, 0, 0, 0) x * p) (0, d1, d2, d3, d4, d5) = 0 := by
  apply AddMonoidAlgebra.single_mul_apply_of_not_exists_add
  rintro ⟨d, eq⟩
  have ho := congrArg (fun z : E => z.1) eq
  change 0 = 1 + _ at ho
  omega
lemma succ0 (x : H) (p : Algebra6 H) (d0 d1 d2 d3 d4 d5 : ℕ) :
  (mono (1, 0, 0, 0, 0, 0) x * p) (d0+1, d1, d2, d3, d4, d5) = x * p (d0, d1, d2, d3, d4, d5) := by
  simpa only [Prod.mk_add_mk,zero_add,add_comm 1] using mono_at x (1, 0, 0, 0, 0, 0) (d0, d1, d2, d3, d4, d5) p
lemma zero1 (x : H) (p : Algebra6 H) (d0 d2 d3 d4 d5 : ℕ) :
  (mono (0, 1, 0, 0, 0, 0) x * p) (d0, 0, d2, d3, d4, d5) = 0 := by
  apply AddMonoidAlgebra.single_mul_apply_of_not_exists_add
  rintro ⟨d, eq⟩
  have ho := congrArg (fun z : E => z.2.1) eq
  change 0 = 1 + _ at ho
  omega
lemma succ1 (x : H) (p : Algebra6 H) (d0 d1 d2 d3 d4 d5 : ℕ) :
  (mono (0, 1, 0, 0, 0, 0) x * p) (d0, d1+1, d2, d3, d4, d5) = x * p (d0, d1, d2, d3, d4, d5) := by
  simpa only [Prod.mk_add_mk,zero_add,add_comm 1] using mono_at x (0, 1, 0, 0, 0, 0) (d0, d1, d2, d3, d4, d5) p
lemma zero2 (x : H) (p : Algebra6 H) (d0 d1 d3 d4 d5 : ℕ) :
  (mono (0, 0, 1, 0, 0, 0) x * p) (d0, d1, 0, d3, d4, d5) = 0 := by
  apply AddMonoidAlgebra.single_mul_apply_of_not_exists_add
  rintro ⟨d, eq⟩
  have ho := congrArg (fun z : E => z.2.2.1) eq
  change 0 = 1 + _ at ho
  omega
lemma succ2 (x : H) (p : Algebra6 H) (d0 d1 d2 d3 d4 d5 : ℕ) :
  (mono (0, 0, 1, 0, 0, 0) x * p) (d0, d1, d2+1, d3, d4, d5) = x * p (d0, d1, d2, d3, d4, d5) := by
  simpa only [Prod.mk_add_mk,zero_add,add_comm 1] using mono_at x (0, 0, 1, 0, 0, 0) (d0, d1, d2, d3, d4, d5) p
lemma zero3 (x : H) (p : Algebra6 H) (d0 d1 d2 d4 d5 : ℕ) :
  (mono (0, 0, 0, 1, 0, 0) x * p) (d0, d1, d2, 0, d4, d5) = 0 := by
  apply AddMonoidAlgebra.single_mul_apply_of_not_exists_add
  rintro ⟨d, eq⟩
  have ho := congrArg (fun z : E => z.2.2.2.1) eq
  change 0 = 1 + _ at ho
  omega
lemma succ3 (x : H) (p : Algebra6 H) (d0 d1 d2 d3 d4 d5 : ℕ) :
  (mono (0, 0, 0, 1, 0, 0) x * p) (d0, d1, d2, d3+1, d4, d5) = x * p (d0, d1, d2, d3, d4, d5) := by
  simpa only [Prod.mk_add_mk,zero_add,add_comm 1] using mono_at x (0, 0, 0, 1, 0, 0) (d0, d1, d2, d3, d4, d5) p
lemma zero4 (x : H) (p : Algebra6 H) (d0 d1 d2 d3 d5 : ℕ) :
  (mono (0, 0, 0, 0, 1, 0) x * p) (d0, d1, d2, d3, 0, d5) = 0 := by
  apply AddMonoidAlgebra.single_mul_apply_of_not_exists_add
  rintro ⟨d, eq⟩
  have ho := congrArg (fun z : E => z.2.2.2.2.1) eq
  change 0 = 1 + _ at ho
  omega
lemma succ4 (x : H) (p : Algebra6 H) (d0 d1 d2 d3 d4 d5 : ℕ) :
  (mono (0, 0, 0, 0, 1, 0) x * p) (d0, d1, d2, d3, d4+1, d5) = x * p (d0, d1, d2, d3, d4, d5) := by
  simpa only [Prod.mk_add_mk,zero_add,add_comm 1] using mono_at x (0, 0, 0, 0, 1, 0) (d0, d1, d2, d3, d4, d5) p
lemma zero5 (x : H) (p : Algebra6 H) (d0 d1 d2 d3 d4 : ℕ) :
  (mono (0, 0, 0, 0, 0, 1) x * p) (d0, d1, d2, d3, d4, 0) = 0 := by
  apply AddMonoidAlgebra.single_mul_apply_of_not_exists_add
  rintro ⟨d, eq⟩
  have ho := congrArg (fun z : E => z.2.2.2.2.2) eq
  change 0 = 1 + _ at ho
  omega
lemma succ5 (x : H) (p : Algebra6 H) (d0 d1 d2 d3 d4 d5 : ℕ) :
  (mono (0, 0, 0, 0, 0, 1) x * p) (d0, d1, d2, d3, d4, d5+1) = x * p (d0, d1, d2, d3, d4, d5) := by
  simpa only [Prod.mk_add_mk,zero_add,add_comm 1] using mono_at x (0, 0, 0, 0, 0, 1) (d0, d1, d2, d3, d4, d5) p
end
end BMV55.Mixed

import ZYWThresholdZero
import ZYWAlgebraSemantics
import ZYWWordsLift
import Mathlib.Algebra.MvPolynomial.Funext
namespace BMV55.Threshold
open BMV55.Mixed
noncomputable section
abbrev MV := MvPolynomial (Fin 6) ℝ
def exponent (d : E) : (Fin 6 →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  ![d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2.1,d.2.2.2.2.2]
theorem exponent_inj : Function.Injective exponent := by
  intro a b h
  have he := Finsupp.equivFunOnFinite.symm.injective h
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  have h3 := congrFun he 3
  have h4 := congrFun he 4
  have h5 := congrFun he 5
  rcases a with ⟨a0,a1,a2,a3,a4,a5⟩
  rcases b with ⟨b0,b1,b2,b3,b4,b5⟩
  simpa using congrArg₂ Prod.mk h0 (congrArg₂ Prod.mk h1 (congrArg₂ Prod.mk h2 (congrArg₂ Prod.mk h3 (congrArg₂ Prod.mk h4 h5))))
def tracePolynomial : Algebra6 (M3 ℝ) →+ MV :=
  Finsupp.liftAddHom fun d => ((MvPolynomial.monomial (exponent d)).toAddMonoidHom.comp (Matrix.traceAddMonoidHom _ _))
lemma tracePoly_single (d : E) (m : M3 ℝ) :
 tracePolynomial (mono d m) = MvPolynomial.monomial (exponent d) m.trace :=
  Finsupp.liftAddHom_apply_single _ _ _
theorem coeff_tracePolynomial (p : Algebra6 (M3 ℝ)) (k : E) :
 MvPolynomial.coeff (exponent k) (tracePolynomial p) = (p k).trace := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simpa only [map_add,MvPolynomial.coeff_add,Finsupp.add_apply,Matrix.trace_add] using congrArg₂ (·+·) hp hq
  | single d m =>
    change MvPolynomial.coeff _ (tracePolynomial (mono d m)) = _
    rw [tracePoly_single,MvPolynomial.coeff_monomial,Finsupp.single_apply]
    by_cases h : d=k
    · subst k; simp
    · simp [h,exponent_inj.eq_iff]
theorem eval_tracePolynomial (p : Algebra6 (M3 ℝ)) (g : Fin 6 → ℝ) :
 MvPolynomial.eval g (tracePolynomial p) = (evaluate g p).trace := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, Matrix.trace_add,hp,hq]
  | single d m =>
    change MvPolynomial.eval _ (tracePolynomial (mono d m)) = (evaluate g (mono d m)).trace
    rw [tracePoly_single,MvPolynomial.eval_monomial,evaluate_mono,Matrix.trace_smul,
      Finsupp.prod_fintype _ _ (by intro i; simp)]
    simp [exponent,monValue,Fin.prod_univ_succ,smul_eq_mul]
    ring
/-- Trace polynomials are uniquely determined by evaluating their underlying
noncommutative matrix polynomials at all assignments of the six real gaps. -/
theorem coeff_nonnegative_of_witness (p : Algebra6 (M3 ℝ)) (f : MV)
    (hn : ∀ k, 0 ≤ MvPolynomial.coeff k f)
    (he : ∀ g, MvPolynomial.eval g f = (evaluate g p).trace) :
    ∀ k, 0 ≤ (p k).trace := by
  have eq : f = tracePolynomial p := MvPolynomial.funext (fun g => (he g).trans (eval_tracePolynomial p g).symm)
  intro k
  simpa only [eq,coeff_tracePolynomial] using hn (exponent k)
end
end BMV55.Threshold

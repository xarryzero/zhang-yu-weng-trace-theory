import ZYWAlgebraModel
import ZYWWordsFrame
namespace BMV55.ZYWAlgebra
open BMV55.ReflectionFrame
open Matrix
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

noncomputable def vals (u a x y b p q : ℝ) : Nat → ℝ
| 0 => u | 1 => a | 2 => x | 3 => y | 4 => b | 5 => p | 6 => q | _ => 0
noncomputable def vec (v : Nat → ℝ) (x : V P) : Fin 3 → ℝ := ![ev 7 v x.l, ev 7 v x.m, ev 7 v x.r]
noncomputable def hh (u : ℝ) : M3 ℝ := !![-u,-2,-2; -2*(u+2),u+2,-2; -2*(u+2),-2,u+2]

theorem vec_diagAct (i : Nat) (hi : i+2<7) (v : Nat → ℝ) (x : V P) :
    vec v (diagAct i x) = D (v i) (v (i+1)) (v (i+2)) *ᵥ vec v x := by
  funext j
  fin_cases j <;> simp [vec,diagAct,sh,plus,D,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
    ev_shift 7 v i _ (by omega), ev_shift 7 v (i+1) _ (by omega),ev_shift 7 v (i+2) _ hi] <;> ring

theorem vec_houseAct (v : Nat → ℝ) (x : V P) :
    vec v (houseAct x) = hh (v 0) *ᵥ vec v x := by
  funext j
  fin_cases j <;> simp [vec,houseAct,sh,plus,times,hh,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem vec_run (v : Nat → ℝ) (w : List Bool) (x : V P) :
    vec v (run w x) =
    Necklace.eval (D (v 1) (v 2) (v 3)) (hh (v 0)*D (v 4) (v 5) (v 6)*hh (v 0)) w *ᵥ vec v x := by
  induction w with
  | nil => simp [run,Necklace.eval]
  | cons h w ih =>
    have ih':=ih
    unfold run at ih'
    cases h <;> simp only [run,List.foldr_cons,Bool.false_eq_true,if_false,if_true,Necklace.eval,
      vec_houseAct,vec_diagAct 1 (by decide),vec_diagAct 4 (by decide)] <;>
      rw [ih'] <;> simp [Matrix.mulVec_mulVec, mul_assoc]

theorem eval_traceP (v : Nat → ℝ) (w : List Bool) :
    ev 7 v (traceP w) =
    (Necklace.eval (D (v 1) (v 2) (v 3)) (hh (v 0)*D (v 4) (v 5) (v 6)*hh (v 0)) w).trace := by
  let e := z 7
  let o := c 7 1
  let X := Necklace.eval (D (v 1) (v 2) (v 3)) (hh (v 0)*D (v 4) (v 5) (v 6)*hh (v 0)) w
  have h0 := congrFun (vec_run v w ⟨o,e,e⟩) 0
  have h1 := congrFun (vec_run v w ⟨e,o,e⟩) 1
  have h2 := congrFun (vec_run v w ⟨e,e,o⟩) 2
  change _ = trace X
  change _ = (X *ᵥ _) 0 at h0
  change _ = (X *ᵥ _) 1 at h1
  change _ = (X *ᵥ _) 2 at h2
  simp [vec,o,e,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h0 h1 h2
  simp only [traceP,plus,ev_add,h0,h1,h2,Matrix.trace,Matrix.diag,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  <;> rfl

noncomputable def S (t : ℝ) : M3 ℝ := !![t,0,0;0,1,0;0,0,1]

theorem D_S (a x y t : ℝ) : D a x y * S t = S t * D a x y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [D,S,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem F_S (t : ℝ) : F t * S t = S t * hh (t^2-2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [F,S,hh,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem clear_B (t b p q : ℝ) : ((t^2+2)^2) • B t b p q = F t * D b p q * F t := by
  have h := (denominator_pos t).ne'
  
  rw [B,Q_symmetric]
  simp only [Q, Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [show (t^2+2)^2 * ((t^2+2)⁻¹ * (t^2+2)⁻¹) = 1 by field_simp; ring]
  exact one_smul _ _

theorem eval_scaleB (A B : M3 ℝ) (k : ℝ) (w : List Bool) :
    Necklace.eval A (k • B) w = (k ^ w.count false) • Necklace.eval A B w := by
  induction w with
  | nil => simp [Necklace.eval]
  | cons h w ih => cases h <;>
    simp [Necklace.eval,ih, Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_succ]

theorem eval_intertwine {A B C E S : M3 ℝ} (w : List Bool) (hA : A*S=S*C) (hB : B*S=S*E) :
    Necklace.eval A B w * S = S * Necklace.eval C E w := by
  induction w with
  | nil => simp [Necklace.eval]
  | cons h w ih =>
    cases h <;> simp only [Necklace.eval,Bool.false_eq_true,if_false,if_true] <;>
    rw [mul_assoc,ih,← mul_assoc]
    · rw [hB,mul_assoc]
    · rw [hA,mul_assoc]

theorem equalTrace_of_S {X Y : M3 ℝ} {t : ℝ} (ht : t ≠ 0) (h : X*S t=S t*Y) :
    X.trace=Y.trace := by
  have ha := congrFun (congrFun h 0) 0
  have hb := congrFun (congrFun h 1) 1
  have hc := congrFun (congrFun h 2) 2
  simp [S,Matrix.mul_apply,Fin.sum_univ_succ] at ha hb hc
  rw [mul_comm] at ha
  have hd := mul_left_cancel₀ ht ha
  simp [Matrix.trace, Fin.sum_univ_succ,Matrix.diag,hd,hb,hc]

theorem physical_trace (t a x y b p q : ℝ) (ht : t ≠ 0) (w : List Bool) :
    ev 7 (vals (t^2-2) a x y b p q) (traceP w) =
      ((t^2+2)^2)^w.count false * (Necklace.eval (D a x y) (B t b p q) w).trace := by
  rw [eval_traceP]
  simp only [vals]
  have h := F_S t
  have hb : (F t * D b p q * F t) * S t = S t * (hh (t^2-2) * D b p q * hh (t^2-2)) := by
    calc
      _ = F t * (D b p q * (F t * S t)) := by simp [mul_assoc]
      _ = F t * ((D b p q * S t) * hh (t^2-2)) := by rw [h,mul_assoc]
      _ = (F t * S t) * (D b p q * hh (t^2-2)) := by rw [D_S]; simp [mul_assoc]
      _ = _ := by rw [h]; simp [mul_assoc]
  have he := equalTrace_of_S ht (eval_intertwine w (D_S a x y t) hb)
  rw [← clear_B,eval_scaleB,Matrix.trace_smul] at he
  exact he.symm

end BMV55.ZYWAlgebra





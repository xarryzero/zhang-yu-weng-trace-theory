import ZYWAlgebraLift
namespace BMV55.ZYWAlgebra
open ReflectionFrame Matrix
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false

/-- Upper block-triangular matrices with identical diagonal blocks. -/
private structure Corner (X Y : M3 ℝ) : Prop where
  x1 : X 1 0 = 0
  x2 : X 2 0 = 0
  y1 : Y 1 0 = 0
  y2 : Y 2 0 = 0
  e0 : X 0 0 = Y 0 0
  e11 : X 1 1 = Y 1 1
  e12 : X 1 2 = Y 1 2
  e21 : X 2 1 = Y 2 1
  e22 : X 2 2 = Y 2 2

private theorem Corner.mul {X Y U V : M3 ℝ} (h : Corner X Y) (k : Corner U V) : Corner (X*U) (Y*V) := by
  constructor <;> simp only [Matrix.mul_apply,Fin.sum_univ_succ,Fin.val_zero,
    h.x1,h.x2,h.y1,h.y2,k.x1,k.x2,k.y1,k.y2,h.e0,h.e11,h.e12,h.e21,h.e22,
    k.e0,k.e11,k.e12,k.e21,k.e22] <;> simp [h.x1,h.x2,h.y1,h.y2,k.x1,k.x2,k.y1,k.y2,
    h.e0,h.e11,h.e12,h.e21,h.e22,k.e0,k.e11,k.e12,k.e21,k.e22]

private theorem Corner.same_trace {X Y : M3 ℝ} (h : Corner X Y) : X.trace = Y.trace := by
  simp [Matrix.trace,Matrix.diag,Fin.sum_univ_succ,h.e0,h.e11,h.e22]

private theorem Corner.word {A B C E : M3 ℝ} (h : Corner A C) (k : Corner B E) (w : List Bool) :
    Corner (Necklace.eval A B w) (Necklace.eval C E w) := by
  induction w with
  | nil => constructor <;> simp [Necklace.eval,Matrix.one_apply]
  | cons i w ih =>
    cases i
    · exact k.mul ih
    · exact h.mul ih

private theorem diag_corner (a x y : ℝ) : Corner (D a x y) (D a x y) := by
  constructor <;> simp [D]
private theorem special_corner : Corner (hh (-2)) (F 0) := by
  constructor <;> norm_num [hh,F] <;> rfl

/-- Valid even for the singular change of basis at t=0; the two cleared
matrices there share the same diagonal blocks. -/
theorem physical_trace_all (t a x y b p q : ℝ) (w : List Bool) :
    ev 7 (vals (t^2-2) a x y b p q) (traceP w) =
       ((t^2+2)^2)^w.count false * (Necklace.eval (D a x y) (B t b p q) w).trace := by
  by_cases ht : t=0
  · subst t
    rw [eval_traceP]
    simp only [vals,zero_pow (by decide : 2 ≠ 0),zero_sub]
    have hb := (special_corner.mul (diag_corner b p q)).mul special_corner
    have he := ((diag_corner a x y).word hb w).same_trace
    rw [← clear_B,eval_scaleB,Matrix.trace_smul] at he
    simpa using he
  · exact physical_trace _ _ _ _ _ _ _ ht w

/-- Compare with products of the integer-valued numerator F(t)D(b)F(t)^T.
The only field used for this statement is the exact ordered field of reals. -/
noncomputable def numeratorB (t b p q : ℝ) := F t * D b p q * (F t).transpose

theorem traceP_cleared (t a x y b p q : ℝ) (w : List Bool) :
    ev 7 (vals (t^2-2) a x y b p q) (traceP w) =
       (Necklace.eval (D a x y) (numeratorB t b p q) w).trace := by
  have hs : (F t).transpose=F t := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [numeratorB,hs,← clear_B,eval_scaleB,Matrix.trace_smul]
  exact physical_trace_all t a x y b p q w

theorem defect_cleared (i : Fin 26) (t a x y b p q : ℝ) :
    ev 7 (vals (t^2-2) a x y b p q) (defect i) =
    ((Necklace.representative i).map (fun e => (D a x y)^e * numeratorB t b p q)).prod.trace -
    ((D a x y * numeratorB t b p q)^5).trace := by
  have he : Necklace.eval (D a x y) (numeratorB t b p q) alternating =
      (D a x y * numeratorB t b p q)^5 := Necklace.eval_alternating _ _
  simp only [defect,plus,times,ev_add,ev_scale,traceP_cleared,he,Necklace.eval_expand]
  norm_num
  <;> ring

def simplex : Finset (Fin 6 × Fin 6) := Finset.univ.filter (fun ij => ij.1.val + ij.2.val ≤ 5)
theorem simplex_node_count : simplex.card = 21 := by decide
abbrev GridNode := Fin 26 × Fin 11 × {x // x ∈ simplex} × {y // y ∈ simplex}
theorem replay_grid_card : Fintype.card GridNode = 126126 := by
  simp only [GridNode,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,simplex_node_count]

end BMV55.ZYWAlgebra



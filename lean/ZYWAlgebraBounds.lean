import ZYWBoundsDefs
import ZYWAlgebraModel
set_option linter.unnecessarySeqFocus false
namespace BMV55.Radix
open ZYWAlgebra

theorem fits_mono (n : ℕ) {w v : ℕ → ℕ} (hw : ∀ i, w i ≤ v i) (x : Poly n)
    (h : Fits n w x) : Fits n v x := by
  induction n generalizing w v with
  | zero => trivial
  | succ n ih => exact ⟨h.1.trans (hw 0), fun a m => ih (fun i => hw (i+1)) a (h.2 a m)⟩

theorem bounded_mono (n : ℕ) {k l : ℕ} (hk : k ≤ l) (p : Poly n) (h : Bounded n k p) :
    Bounded n l p := by
  induction n with
  | zero => exact Nat.le_trans h hk
  | succ n ih => exact fun a m => ih a (h a m)

theorem fits_z (n : ℕ) (w : ℕ → ℕ) : Fits n w (z n) := by
  cases n <;> simp [Fits,z] <;> intro a h <;> cases h
theorem bound_z (n k : ℕ) : Bounded n k (z n) := by
  cases n <;> simp [Bounded,z] <;> intro a h <;> cases h
theorem fits_c (n : ℕ) (w : ℕ → ℕ) (hw : ∀ i, 1 ≤ w i) (k : Int) : Fits n w (c n k) := by
  induction n generalizing w with
  | zero => trivial
  | succ n ih =>
    refine ⟨hw 0,?_⟩
    intro x hx
    have he : x = c n k := List.mem_singleton.mp hx
    subst x; exact ih _ (fun i => hw (i+1))
theorem bound_c (n : ℕ) (k : Int) : Bounded n k.natAbs (c n k) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    intro x hx
    have he : x = c n k := List.mem_singleton.mp hx
    subst x; exact ih

private theorem addL_len {α : Type} (f : α → α → α) (x y) :
    (addL f x y).length = max x.length y.length := by
  induction x generalizing y with
  | nil => simp [addL]
  | cons a x ih => cases y <;> simp [addL,ih,Nat.succ_max_succ]

private theorem addL_every {α : Type} (f : α → α → α) (K L M : α → Prop)
    (kf : ∀ a, K a → M a) (lf : ∀ a, L a → M a) (hf : ∀ a b, K a → L b → M (f a b))
    (xs ys : List α) (hx : ∀ a ∈ xs,K a) (hy : ∀ a ∈ ys,L a) :
    ∀ a ∈ addL f xs ys,M a := by
  induction xs generalizing ys with
  | nil => simpa only [addL] using fun a m => lf a (hy a m)
  | cons a xs ih =>
    cases ys with
    | nil => exact fun q m => kf q (hx q m)
    | cons b ys =>
      simp only [addL,List.mem_cons,forall_eq_or_imp]
      exact ⟨hf a b (hx _ (.head _)) (hy _ (.head _)),ih ys (fun q m => hx q (.tail _ m)) (fun q m => hy q (.tail _ m))⟩

theorem fits_add (n : ℕ) (w : ℕ → ℕ) (x y : Poly n) (hx : Fits n w x) (hy : Fits n w y) :
    Fits n w (add n x y) := by
  induction n generalizing w with
  | zero => trivial
  | succ n ih => exact ⟨(addL_len _ _ _).trans_le (max_le hx.1 hy.1),
      addL_every _ _ _ _ (fun _ h => h) (fun _ h => h) (ih _) x y hx.2 hy.2⟩
theorem bound_add (n k l : ℕ) (x y : Poly n) (hx : Bounded n k x) (hy : Bounded n l y) :
    Bounded n (k+l) (add n x y) := by
  induction n with
  | zero => exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hx hy)
  | succ n ih =>
    exact addL_every _ _ _ _ (fun a h => bounded_mono n (by omega : k ≤ k+l) a h)
      (fun a h => bounded_mono n (by omega : l ≤ k+l) a h) ih x y hx hy

theorem fits_scale (n : ℕ) (w : ℕ → ℕ) (k : Int) (x : Poly n) (h : Fits n w x) :
    Fits n w (scale n k x) := by
  induction n generalizing w with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_,?_⟩
    · simpa [scale] using h.1
    · intro a ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
      exact ih _ _ (h.2 _ hy)
theorem bound_scale (n m : ℕ) (k : Int) (p : Poly n) (h : Bounded n m p) :
    Bounded n (k.natAbs*m) (scale n k p) := by
  induction n with
  | zero =>
    change (k*(p:Int)).natAbs ≤ _
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ h
  | succ n ih =>
    intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    exact ih _ (h _ hy)

theorem fits_shift (n i : ℕ) (w v : ℕ → ℕ) (hw : ∀ j, w j + (if j=i then 1 else 0) ≤ v j)
    (p : Poly n) (h : Fits n w p) : Fits n v (shift n i p) := by
  induction n generalizing i w v with
  | zero => trivial
  | succ n ih => cases i with
    | zero =>
      cases p with
      | nil => simp [Fits,shift,shiftL]; intro a m; cases m
      | cons a xs =>
        refine ⟨?_,?_⟩
        · have hc:= h.1; have hv:=hw 0
          simp [shift,shiftL] at *; omega
        · intro q mq
          rcases List.mem_cons.mp mq with rfl | mq
          · exact fits_z _ _
          · exact fits_mono _ (fun j => by simpa using hw (j+1)) q (h.2 q mq)
    | succ i =>
      refine ⟨?_,?_⟩
      · simpa [shift] using h.1.trans (by simpa using hw 0)
      · intro q mq
        obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mq
        exact ih i _ _ (fun j => by simpa using hw (j+1)) a (h.2 a ma)
theorem bound_shift (n i m : ℕ) (p : Poly n) (h : Bounded n m p) :
    Bounded n m (shift n i p) := by
  induction n generalizing i with
  | zero => exact h
  | succ n ih => cases i with
    | zero =>
      cases p with
      | nil => simp [Bounded,shift,shiftL]; intro a m; cases m
      | cons a xs =>
        intro q mq
        rcases List.mem_cons.mp mq with rfl | mq
        · exact bound_z _ _
        · exact h _ mq
    | succ i =>
      intro q mq
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mq
      exact ih i a (h a ma)
end BMV55.Radix




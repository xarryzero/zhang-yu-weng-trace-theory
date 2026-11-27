import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

namespace BMV55.ZYWAlgebra

/-- Dense outside, sparse at zero: successive coefficient lists, constant term first. -/
@[reducible] def Poly : Nat → Type
| 0 => Int
| n+1 => List (Poly n)

def z : (n : Nat) → Poly n
| 0 => (0 : Int)
| _+1 => []

def c : (n : Nat) → Int → Poly n
| 0, k => k
| n+1, k => [c n k]

def addL {α : Type} (f : α → α → α) : List α → List α → List α
| [], ys => ys
| xs, [] => xs
| x::xs, y::ys => f x y :: addL f xs ys

def add : (n : Nat) → Poly n → Poly n → Poly n
| 0 => Int.add
| n+1 => addL (add n)

def neg : (n : Nat) → Poly n → Poly n
| 0 => Int.neg
| n+1 => List.map (neg n)

def shiftL {α : Type} (zero : α) : List α → List α
| [] => []
| x::xs => zero::x::xs

def mulL {α : Type} (a m : α → α → α) (zero : α) (ys : List α) : List α → List α
| [] => []
| x::xs => addL a (ys.map (m x)) (shiftL zero (mulL a m zero ys xs))

def mul : (n : Nat) → Poly n → Poly n → Poly n
| 0 => Int.mul
| n+1 => fun xs ys => if ys.isEmpty then [] else mulL (add n) (mul n) (z n) ys xs

def horner {α : Type} (f : α → ℝ) (t : ℝ) : List α → ℝ
| [] => 0
| x::xs => f x + t * horner f t xs

def ev : (n : Nat) → (Nat → ℝ) → Poly n → ℝ
| 0, _, a => a
| n+1, v, a => horner (ev n (fun i => v (i+1))) (v 0) a

@[simp] theorem ev_z (n v) : ev n v (z n) = 0 := by cases n <;> simp [ev,z,horner]
@[simp] theorem ev_c (n v k) : ev n v (c n k) = k := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [ev,c,horner,ih]

private theorem horner_add {α : Type} (f : α → ℝ) (a : α → α → α)
    (h : ∀ x y, f (a x y) = f x + f y) (t xs ys) :
    horner f t (addL a xs ys) = horner f t xs + horner f t ys := by
  induction xs generalizing ys with
  | nil => simp [addL,horner]
  | cons x xs ih => cases ys with
    | nil => simp [addL,horner]
    | cons y ys => simp only [addL,horner,h,ih]; ring

@[simp] theorem ev_add (n v x y) : ev n v (add n x y) = ev n v x + ev n v y := by
  induction n generalizing v with
  | zero => exact Int.cast_add _ _
  | succ n ih => exact horner_add _ _ (ih _) _ _ _

@[simp] theorem ev_neg (n v x) : ev n v (neg n x) = -ev n v x := by
  induction n generalizing v with
  | zero => exact Int.cast_neg _
  | succ n ih =>
    change horner _ _ (List.map _ x) = -horner _ _ x
    induction x with
    | nil => simp [horner]
    | cons a xs h => simp only [List.map_cons,horner,ih,h]; ring

private theorem horner_map_mul {α : Type} (f : α → ℝ) (m : α → α → α)
    (hm : ∀ x y, f (m x y) = f x * f y) (t x ys) :
    horner f t (ys.map (m x)) = f x * horner f t ys := by
  induction ys with
  | nil => simp [horner]
  | cons y ys ih => simp only [List.map_cons,horner,hm,ih]; ring

private theorem horner_shift {α : Type} (f : α → ℝ) (q : α) (hz : f q = 0) (t xs) :
    horner f t (shiftL q xs) = t * horner f t xs := by cases xs <;> simp [horner,shiftL,hz]

private theorem horner_mul {α : Type} (f : α → ℝ) (a m : α → α → α) (q : α)
    (ha : ∀ x y, f (a x y) = f x + f y) (hm : ∀ x y, f (m x y) = f x * f y)
    (hz : f q = 0) (t xs ys) :
    horner f t (mulL a m q ys xs) = horner f t xs * horner f t ys := by
  induction xs with
  | nil => simp [mulL,horner]
  | cons x xs ih =>
    simp only [mulL,horner_add f a ha,horner_map_mul f m hm,horner_shift f q hz,horner,ih]
    ring

@[simp] theorem ev_mul (n v x y) : ev n v (mul n x y) = ev n v x * ev n v y := by
  induction n generalizing v with
  | zero => exact Int.cast_mul _ _
  | succ n ih =>
    cases y with
    | nil => simp [mul,ev,horner]
    | cons b bs => exact horner_mul _ _ _ _ (ev_add n _) (ih _) (ev_z n _) _ _ _

def pos : (n : Nat) → Poly n → Bool
| 0 => fun x => decide ((0 : Int) ≤ (x : Int))
| n+1 => fun xs => xs.all (pos n)

theorem ev_nonneg (n v x) (hv : ∀ i, 0 ≤ v i) (h : pos n x = true) : 0 ≤ ev n v x := by
  induction n generalizing v with
  | zero => change (0 : ℝ) ≤ ((x : Int) : ℝ); exact_mod_cast (of_decide_eq_true h : (0 : Int) ≤ x)
  | succ n ih =>
    change 0 ≤ horner _ _ x
    change x.all (pos n) = true at h
    induction x with
    | nil => exact le_rfl
    | cons a xs hi =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact add_nonneg (ih _ _ (fun i => hv (i+1)) h.1) (mul_nonneg (hv _) (hi h.2))

def var : (n : Nat) → Nat → Poly n
| 0, _ => 0
| n+1, 0 => [z n, c n 1]
| n+1, j+1 => [var n j]

@[simp] theorem ev_var (n v i) (h : i < n) : ev n v (var n i) = v i := by
  induction n generalizing v i with
  | zero => omega
  | succ n ih => cases i with
    | zero => simp [ev,var,horner]
    | succ i => simp [ev,var,horner,ih _ i (by omega)]

def scale : (n : Nat) → Int → Poly n → Poly n
| 0,k,x => k*x
| n+1,k,x => x.map (scale n k)

@[simp] theorem ev_scale (n v k x) : ev n v (scale n k x) = k * ev n v x := by
  induction n generalizing v with
  | zero => exact Int.cast_mul _ _
  | succ n ih =>
    change horner _ _ (List.map _ x) = _ * horner _ _ x
    induction x with
    | nil => simp [horner]
    | cons a xs h => simp only [List.map_cons,horner,ih,h]; ring

def shift : (n : Nat) → Nat → Poly n → Poly n
| 0,_,x => x
| n+1,0,x => shiftL (z n) x
| n+1,i+1,x => x.map (shift n i)

@[simp] theorem ev_shift (n v i x) (hlt : i < n) : ev n v (shift n i x) = v i * ev n v x := by
  induction n generalizing v i with
  | zero => omega
  | succ n ih => cases i with
    | zero => exact horner_shift _ _ (ev_z _ _) _ _
    | succ i =>
      change horner _ _ (List.map _ x) = _ * horner _ _ x
      induction x with
      | nil => simp [horner]
      | cons a xs h => simp only [List.map_cons,horner,ih _ i _ (Nat.lt_of_succ_lt_succ hlt),h]; ring

end BMV55.ZYWAlgebra







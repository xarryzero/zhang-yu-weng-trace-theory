import ZYWAlgebraEndpoint
import ZYWWordsCertificate
namespace BMV55.IntegerReplay
open ZYWAlgebra ReflectionFrame Necklace

def ihorner {α : Type} (f : α → Int) (t : Int) : List α → Int
| [] => 0
| x::xs => f x + t * ihorner f t xs
def intEval : (n : Nat) → (Nat → Int) → Poly n → Int
| 0,_,z => z
| d+1,v,p => ihorner (intEval d (fun i => v (i+1))) (v 0) p

theorem cast_eval (n : Nat) (v : Nat → Int) (p : Poly n) :
    (intEval n v p : ℝ) = ev n (fun j => (v j : ℝ)) p := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    change (ihorner _ _ p : ℝ) = horner _ _ p
    induction p with
    | nil => simp [ihorner,horner]
    | cons a xs h => simp only [ihorner,horner,Int.cast_add,Int.cast_mul,ih,h]

def Di (a x y : Int) : M3 Int := !![a,0,0;0,a+x,0;0,0,a+x+y]
def Fi (t : Int) : M3 Int := !![2-t^2,-2*t,-2*t;-2*t,t^2,-2;-2*t,-2,t^2]
noncomputable def φ : M3 Int →+* M3 ℝ := (Int.castRingHom ℝ).mapMatrix
theorem cast_Di (a x y : Int) : φ (Di a x y) = D a x y := by
  ext i j
  change ((Di a x y i j : Int) : ℝ) = _
  fin_cases i <;> fin_cases j <;> simp [Di,D]
theorem cast_Fi (t : Int) : φ (Fi t) = F t := by
  ext i j
  change ((Fi t i j : Int) : ℝ) = _
  fin_cases i <;> fin_cases j <;> simp [Fi,F]
theorem cast_tr (T : M3 Int) : (T.trace : ℝ) = (φ T).trace := by
  simp only [Matrix.trace,Matrix.diag,Int.cast_sum]; rfl

theorem map_eval (w : List Bool) (A B : M3 Int) :
    φ (eval A B w) = eval (φ A) (φ B) w := by
  induction w with
  | nil => exact map_one _
  | cons i w ih => cases i <;> simp [eval,ih]

def ivals (u a x y b p q : Int) : Nat → Int
| 0 => u | 1 => a | 2 => x | 3 => y | 4 => b | 5 => p | 6 => q | _ => 0
theorem cast_vals (t a x y b p q : Int) :
    (fun j => (ivals (t^2-2) a x y b p q j : ℝ)) = vals ((t:ℝ)^2-2) a x y b p q := by
  funext j
  cases j with
  | zero => norm_num [ivals,vals]
  | succ j =>
    rcases j with _|j <;> first | rfl | skip
    rcases j with _|j <;> first | rfl | skip
    rcases j with _|j <;> first | rfl | skip
    rcases j with _|j <;> first | rfl | skip
    rcases j with _|j <;> first | rfl | skip
    rcases j with _|j <;> simp [ivals,vals]

theorem integral_replay_from_expansion
    (H : ∀ i v, ev 7 v (defect i) = ev 7 v (Archive55.certificate i))
    (i : Fin 26) (t a x y b p q : Int) :
    let A := Di a x y
    let B := Fi t * Di b p q * (Fi t).transpose
    intEval 7 (ivals (t^2-2) a x y b p q) (Archive55.certificate i) =
      (eval A B (expand (representative i))).trace - ((A*B)^5).trace := by
  dsimp only
  apply Int.cast_injective (α := ℝ)
  rw [cast_eval,cast_vals,← H,defect_cleared,Int.cast_sub,cast_tr,cast_tr,map_eval,
    map_pow,map_mul,cast_Di]
  have ht : φ ((Fi t).transpose) = (F t).transpose := by
    have hh := congrArg Matrix.transpose (cast_Fi t)
    exact hh
  simp only [map_mul,cast_Di,cast_Fi,ht,eval_expand,numeratorB]

end BMV55.IntegerReplay


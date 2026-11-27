import Mathlib.Tactic.FinCases
import ZYWWordsCertificate
import ZYWWords
namespace BMV55.PrincipalAngles
open ZYWAlgebra
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option linter.unnecessarySeqFocus false

def power1 (x : Poly 1) : Nat → Poly 1
| 0 => c 1 1
| n+1 => mul 1 x (power1 x n)
def denom : Poly 1 := [16,8,1]
def numer : Bool → Bool → Poly 1
| false,false => [0,0,1]
| true,true => [4,4,1]
| _,_ => [8,4,1]
def runs (i : Fin 26) := ((Necklace.representative i).filter (fun k=>k>0)).length
def column (i : Fin 26) (j k : Bool) : Poly 1 :=
  (List.range 11).map (fun α => (Archive55.value i α (if j then 0 else 5) (if k then 0 else 5) : Int))
def target (i : Fin 26) (j k : Bool) : Poly 1 :=
  add 1 (mul 1 (power1 (numer j k) (runs i)) (power1 denom (5-runs i))) (neg 1 (power1 (numer j k) 5))
def columnMatches (i : Fin 26) : Prop := ∀ j k : Bool, (column i j k : List Int) = target i j k
instance (i : Fin 26) : Decidable (columnMatches i) := by unfold columnMatches; infer_instance
private theorem check0 : columnMatches 0 := by decide +kernel
private theorem check1 : columnMatches 1 := by decide +kernel
private theorem check2 : columnMatches 2 := by decide +kernel
private theorem check3 : columnMatches 3 := by decide +kernel
private theorem check4 : columnMatches 4 := by decide +kernel
private theorem check5 : columnMatches 5 := by decide +kernel
private theorem check6 : columnMatches 6 := by decide +kernel
private theorem check7 : columnMatches 7 := by decide +kernel
private theorem check8 : columnMatches 8 := by decide +kernel
private theorem check9 : columnMatches 9 := by decide +kernel
private theorem check10 : columnMatches 10 := by decide +kernel
private theorem check11 : columnMatches 11 := by decide +kernel
private theorem check12 : columnMatches 12 := by decide +kernel
private theorem check13 : columnMatches 13 := by decide +kernel
private theorem check14 : columnMatches 14 := by decide +kernel
private theorem check15 : columnMatches 15 := by decide +kernel
private theorem check16 : columnMatches 16 := by decide +kernel
private theorem check17 : columnMatches 17 := by decide +kernel
private theorem check18 : columnMatches 18 := by decide +kernel
private theorem check19 : columnMatches 19 := by decide +kernel
private theorem check20 : columnMatches 20 := by decide +kernel
private theorem check21 : columnMatches 21 := by decide +kernel
private theorem check22 : columnMatches 22 := by decide +kernel
private theorem check23 : columnMatches 23 := by decide +kernel
private theorem check24 : columnMatches 24 := by decide +kernel
private theorem check25 : columnMatches 25 := by decide +kernel
theorem all_match (i : Fin 26) : columnMatches i := by
  fin_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
@[simp] theorem ev_power1 (v x n) : ev 1 v (power1 x n) = (ev 1 v x)^n := by
  induction n with
  | zero => simp [power1]
  | succ n ih => simp [power1,ih,pow_succ']

/-- Complete integer-polynomial replay of each pure-increment column of the
archived coefficient table for each cyclic class and all four projection pairs. -/
theorem pure_column (i : Fin 26) (j k : Bool) (u : ℝ) :
  let v : Nat → ℝ := fun _ => u
  let N := ev 1 v (numer j k)
  ev 1 v (column i j k) = N^(runs i)*(u+4)^(2*(5-runs i))-N^5 := by
  dsimp only
  have h := all_match i j k
  change column i j k = target i j k at h
  rw [h,target,ev_add,ev_mul,ev_neg,ev_power1,ev_power1,ev_power1]
  have hd : ev 1 (fun _ => u) denom = (u+4)^2 := by
    simp [denom,ev,horner]; ring
  rw [hd,← pow_mul]; ring

end BMV55.PrincipalAngles


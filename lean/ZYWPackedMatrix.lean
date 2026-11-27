import ZYWWordsPacking
import ZYWAlgebraModel
namespace BMV55.PackedMatrix
open ZYWAlgebra Radix
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 5000000

def widths (i : Nat) := if i=0 then 11 else 6
def base : Nat := 2^100
def stride (i : Nat) := 100*6^(6-i)

def shiftInt (n : Nat) : Int → Int
| .ofNat z => Int.ofNat (z <<< n)
| .negSucc z => -(Int.ofNat ((z+1) <<< n))

theorem shiftInt_spec (n : Nat) (x : Int) : shiftInt n x = (2:Int)^n*x := by
  cases x with
  | ofNat z => simp [shiftInt,Nat.shiftLeft_eq]; ring
  | negSucc z =>
    simp [shiftInt,Nat.shiftLeft_eq,Int.negSucc_eq]
    ring

theorem coordinate_stride (i : Nat) (h : i < 7) :
    coordinate base 7 widths i = (2:Int)^(stride i) := by
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (↑((2^100 : ℕ)^46656) : ℤ) = (2:ℤ)^4665600
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    rfl
  · change (↑((2^100 : ℕ)^7776) : ℤ) = (2:ℤ)^777600
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    rfl
  · change (↑((2^100 : ℕ)^1296) : ℤ) = (2:ℤ)^129600
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    rfl
  · change (↑((2^100 : ℕ)^216) : ℤ) = (2:ℤ)^21600
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    rfl
  · change (↑((2^100 : ℕ)^36) : ℤ) = (2:ℤ)^3600
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    rfl
  · change (↑((2^100 : ℕ)^6) : ℤ) = (2:ℤ)^600
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    rfl
  · change (↑((2^100 : ℕ)^1) : ℤ) = (2:ℤ)^100
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    rfl

def S (i : Nat) (v : Int) := shiftInt (stride i) v
def p (x : P) := packed base 7 widths x
def pv (x : V P) : V Int := ⟨p x.l,p x.m,p x.r⟩

def dact (i : Nat) (x : V Int) : V Int :=
  ⟨S i x.l,S i x.m+S (i+1) x.m,S i x.r+(S (i+1) x.r+S (i+2) x.r)⟩

def hact (x : V Int) : V Int :=
  let f (y : Int) := S 0 y + 4*y
  let k := -2*(S 0 x.l+(2*x.l+(x.m+x.r)))
  ⟨f x.l+k,f x.m+k,f x.r+k⟩

def irun (w : List Bool) (x : V Int) : V Int :=
  w.foldr (fun h z => if h then dact 1 z else hact (dact 4 (hact z))) x

def itrace (w : List Bool) : Int :=
  (irun w ⟨1,0,0⟩).l + ((irun w ⟨0,1,0⟩).m + (irun w ⟨0,0,1⟩).r)

def igap (i : Fin 26) := itrace (Necklace.expand (Necklace.representative i)) - itrace alternating

theorem p_shift (i : Nat) (h : i<7) (x : P) : p (sh i x) = S i (p x) := by
  rw [sh,p,packed_shift _ _ _ _ _ h,coordinate_stride _ h,S,shiftInt_spec,p]
theorem pv_dact (i : Nat) (hi : i+2<7) (x : V P) :
    pv (diagAct i x) = dact i (pv x) := by
  have hi0 : i<7 := by omega
  have hi1 : i+1<7 := by omega
  simp [pv,diagAct,dact,plus,p,packed_shift,sh,hi0,hi1,hi,
    coordinate_stride _ hi0,coordinate_stride _ hi1,coordinate_stride _ hi,S,shiftInt_spec]

theorem pv_hact (x : V P) : pv (houseAct x) = hact (pv x) := by
  simp [pv,houseAct,hact,sh,plus,times,p,S,shiftInt_spec,coordinate_stride 0 (by decide)]

theorem pv_run (w : List Bool) (x : V P) : pv (run w x) = irun w (pv x) := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    cases h <;> simp only [run,irun,List.foldr_cons,Bool.false_eq_true,if_false,if_true]
    · exact (pv_hact _).trans (congrArg hact ((pv_dact 4 (by decide) _).trans
        (congrArg (dact 4) ((pv_hact _).trans (congrArg hact ih)))))
    · exact (pv_dact 1 (by decide) _).trans (congrArg (dact 1) ih)

theorem p_trace (w : List Bool) : p (traceP w) = itrace w := by
  have h0 := congrArg V.l (pv_run w ⟨c 7 1,z 7,z 7⟩)
  have h1 := congrArg V.m (pv_run w ⟨z 7,c 7 1,z 7⟩)
  have h2 := congrArg V.r (pv_run w ⟨z 7,z 7,c 7 1⟩)
  simp only [pv,p,packed_constant,packed_zero] at h0 h1 h2
  simp only [p,traceP,plus,packed_add,itrace,h0,h1,h2]

theorem packed_defect (i : Fin 26) : p (defect i) = igap i := by
  change p (add 7 _ (scale 7 (-1) _)) = _
  rw [p, packed_add, packed_scale]
  change p (traceP _) + (-1)*p (traceP _) = _
  rw [p_trace,p_trace,igap,neg_one_mul,sub_eq_add_neg]

end BMV55.PackedMatrix


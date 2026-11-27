import ZYWBoundsDefs
import ZYWWordsRadix
namespace BMV55.Radix
open BMV55.ZYWAlgebra

/-- Number of scalar digit positions occupied by an array with these axes. -/
def volume : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | d+1, w => volume d (fun i => w (i+1)) * w 0

/-- Signed Kronecker evaluation, outermost axis slowest. -/
def packed (base : Nat) : (d : Nat) → (Nat → Nat) → Poly d → Int
  | 0, _, a => a
  | d+1, w, p =>
    let tail := fun i => w (i+1)
    evaluate (↑(base ^ volume d tail) : Int) (p.map (packed base d tail))

private theorem horner_abs_bound (b : Nat) (c : List Int)
    (h : ∀ x ∈ c, x.natAbs < b) :
    (evaluate (b : Int) c).natAbs < b^c.length := by
  induction c with
  | nil => simp [evaluate]
  | cons v c ih =>
    have h0 := h v (by simp)
    have hs := ih (fun x hx => h x (by simp [hx]))
    change (v+(b:Int)*evaluate (b:Int) c).natAbs < b^(c.length+1)
    calc
      _ ≤ v.natAbs + ((b:Int)*evaluate (b:Int) c).natAbs := Int.natAbs_add_le _ _
      _ = v.natAbs + b*(evaluate (b:Int) c).natAbs := by simp [Int.natAbs_mul]
      _ < b + b*(evaluate (b:Int) c).natAbs := Nat.add_lt_add_right h0 _
      _ = b*((evaluate (b:Int) c).natAbs+1) := by ring
      _ ≤ b*(b^c.length) := Nat.mul_le_mul_left b hs
      _ = b^(c.length+1) := by rw [pow_succ']

theorem packed_abs_lt (base : Nat) (hb : 0 < base) (m : Nat) (hm : m < base)
    (d : Nat) (w : Nat → Nat) (p : Poly d) (hf : Fits d w p) (hc : Bounded d m p) :
    (packed base d w p).natAbs < base ^ volume d w := by
  induction d generalizing w with
  | zero =>
    simpa [packed,volume] using Nat.lt_of_le_of_lt hc hm
  | succ d ih =>
    obtain ⟨hL,hr⟩ := hf
    let tail := fun i => w (i+1)
    let q := base^volume d tail
    have hq : 0 < q := pow_pos hb _
    have hc' : ∀ x ∈ p.map (packed base d tail), x.natAbs < q := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact ih tail y (hr y hy) (hc y hy)
    apply lt_of_lt_of_le (horner_abs_bound q _ hc')
    simpa [q,tail,volume,pow_mul] using Nat.pow_le_pow_right hq (show (p.map (packed base d tail)).length ≤ w 0 by simpa using hL)

private theorem horner_zero {α : Type} (f : α → ℝ) (z : ℝ) (p : List α)
    (h : ∀ a ∈ p, f a = 0) : horner f z p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [horner,h a (by simp),ih (fun x hx => h x (by simp [hx]))]
    simp

/-- A single integer evaluation certifies vanishing at every real coordinate,
when the degree box and the uniform coefficient bound have been proved. -/
theorem kronecker_zero (base : Nat) (hb : 0 < base) (m : Nat) (hm : m < base)
    (d : Nat) (w : Nat → Nat) (p : Poly d) (hf : Fits d w p) (hc : Bounded d m p)
    (h0 : packed base d w p = 0) : ∀ v, ev d v p = 0 := by
  induction d generalizing w with
  | zero =>
    intro v
    change (p : ℝ) = 0
    change (p : Int) = 0 at h0
    exact_mod_cast h0
  | succ d ih =>
    obtain ⟨_,hr⟩ := hf
    let tail := fun i => w (i+1)
    let q := base^volume d tail
    have hq : 0 < (q:Int) := by exact_mod_cast (pow_pos hb _ : 0 < q)
    have hc' : ∀ x ∈ p.map (packed base d tail), x.natAbs < (q:Int).natAbs := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact packed_abs_lt base hb m hm d tail y (hr y hy) (hc y hy)
    have hz := zero_coefficients (q:Int) hq.ne' _ hc' h0
    intro v
    apply horner_zero
    intro y hy
    exact ih tail y (hr y hy) (hc y hy) (hz _ (List.mem_map_of_mem hy)) _
end BMV55.Radix

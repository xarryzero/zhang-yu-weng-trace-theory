import ZYWWordsPacking
import ZYWWordsArchive

namespace BMV55.Archive55
open ZYWAlgebra Radix

def widths (i : Nat) := if i = 0 then 11 else 6

/-- Index of (a,b,5-a-b) in the lexicographic simplex table. -/
def triangleIndex (a b : Nat) := a * (13-a) / 2 + b

def value (i : Fin 26) (k r c : Nat) : Nat :=
  digit ((block i)[k*21+r]?.getD 0) c

theorem value_lt (i k r c) : value i k r c < 1073741824 :=
  Nat.mod_lt _ (by decide : 0 < base)

def tab {α : Type} (n : Nat) (f : Nat → α) := (List.range n).map f
def mon (n j : Nat) (x : Poly n) : Poly (n+1) := List.replicate j (z n) ++ [x]

def build (f : Nat → Nat → Nat → Nat) : Poly 7 :=
  tab 11 fun k =>
    tab 6 fun a =>
      tab (6-a) fun b =>
        mon 3 (5-a-b) (
          tab 6 fun c =>
            tab (6-c) fun d =>
              mon 0 (5-c-d) (Int.ofNat (f k (triangleIndex a b) (triangleIndex c d))))

def certificate (i : Fin 26) := build (value i)

private def Good (d : Nat) (w : Nat → Nat) (p : Poly d) : Prop :=
  Fits d w p ∧ Bounded d 1073741824 p ∧ pos d p = true

private theorem good_z (d w) : Good d w (z d) := by
  cases d with
  | zero => exact ⟨True.intro,Nat.zero_le _,rfl⟩
  | succ d => exact ⟨⟨Nat.zero_le _, fun _ h => by cases h⟩, (fun _ h => by cases h),rfl⟩

private theorem good_tab (d : Nat) (w : Nat → Nat) (k : Nat) (f : Nat → Poly d)
    (hk : k ≤ w 0) (h : ∀ j < k, Good d (fun l => w (l+1)) (f j)) :
    Good (d+1) w (tab k f) := by
  have H : ∀ x ∈ tab k f, Good d (fun l => w (l+1)) x := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact h _ (List.mem_range.mp hj)
  exact ⟨⟨by simpa [tab] using hk, fun x hx => (H x hx).1⟩,
    (fun x hx => (H x hx).2.1),List.all_eq_true.mpr (fun x hx => (H x hx).2.2)⟩

private theorem good_mon (d : Nat) (w : Nat → Nat) (k : Nat) (p : Poly d)
    (hk : k+1 ≤ w 0) (h : Good d (fun l => w (l+1)) p) : Good (d+1) w (mon d k p) := by
  have H : ∀ x ∈ mon d k p, Good d (fun l => w (l+1)) x := by
    intro x hx
    rcases List.mem_append.mp hx with left | right
    · rw [(List.mem_replicate.mp left).2]; exact good_z _ _
    · simpa using (List.mem_singleton.mp right) ▸ h
  exact ⟨⟨by simpa [mon] using hk,fun x hx => (H x hx).1⟩,
    (fun x hx => (H x hx).2.1),List.all_eq_true.mpr (fun x hx => (H x hx).2.2)⟩

private theorem good_build (f : Nat → Nat → Nat → Nat) (hf : ∀ k r c, f k r c ≤ 1073741824) :
    Good 7 widths (build f) := by
  apply good_tab 6 _ _ _ (by decide); intro k hk
  apply good_tab 5 _ _ _ (by decide); intro a ha
  apply good_tab 4 _ _ _ (by change 6-a ≤ 6; omega); intro b hb
  apply good_mon 3 _ _ _ (by change 5-a-b+1 ≤ 6; omega)
  apply good_tab 2 _ _ _ (by decide); intro c hc
  apply good_tab 1 _ _ _ (by change 6-c ≤ 6; omega); intro d hd
  apply good_mon 0 _ _ _ (by change 5-c-d+1 ≤ 6; omega)
  exact ⟨True.intro,hf _ _ _, decide_eq_true (Int.natCast_nonneg (f k (triangleIndex a b) (triangleIndex c d)))⟩

theorem certFits (i : Fin 26) : Fits 7 widths (certificate i) :=
  (good_build (value i) (fun k r c => Nat.le_of_lt (value_lt _ k r c))).1

theorem certBounded (i : Fin 26) : Bounded 7 1073741824 (certificate i) :=
  (good_build (value i) (fun k r c => Nat.le_of_lt (value_lt _ k r c))).2.1

theorem certPos (i : Fin 26) : pos 7 (certificate i) = true :=
  (good_build (value i) (fun k r c => Nat.le_of_lt (value_lt _ k r c))).2.2

/-- Base-two shift implementation of nested Horner evaluation on nonnegative tables. -/
def fastPacked (bits : Nat) : (d : Nat) → (Nat → Nat) → Poly d → Nat
  | 0, _, p => Int.toNat p
  | n+1,w,p =>
    let tail := fun j => w (j+1)
    let count := bits * volume n tail
    p.foldr (fun x h => fastPacked bits n tail x + (h <<< count)) 0

private theorem fast_fold {α : Type} (f : α → Nat) (g : α → Int) (k : Nat) (xs : List α)
    (ok : ∀ x ∈ xs, (f x:Int) = g x) :
    ((xs.foldr (fun x h => f x + (h <<< k)) 0 : Nat) : Int) =
    evaluate (↑(2^k : Nat) : Int) (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons,List.map_cons,Int.natCast_add,
      ok x (by simp)]
    change _ = g x + (↑(2^k : Nat) : Int) * evaluate _ _
    rw [Nat.shiftLeft_eq,Int.natCast_mul,ih (fun z hz => ok z (by simp [hz])),mul_comm]

theorem fast_eq (bits d w p) (hp : pos d p = true) :
    (fastPacked bits d w p : Int) = packed (2^bits) d w p := by
  induction d generalizing w with
  | zero =>
    change decide ((0 : Int) ≤ p) = true at hp
    exact Int.toNat_of_nonneg (of_decide_eq_true hp)
  | succ d ih =>
    rw [fastPacked]
    rw [fast_fold _ (packed (2^bits) d (fun i => w (i+1))) _ _ (fun x hx =>
      ih _ x (List.all_eq_true.mp hp x hx))]
    simp [packed,pow_mul]

def fast (i : Fin 26) := fastPacked 100 7 widths (certificate i)
theorem packed_certificate (i : Fin 26) :
    packed (2^100) 7 widths (certificate i) = (fast i : Int) := (fast_eq _ _ _ _ (certPos i)).symm
end BMV55.Archive55

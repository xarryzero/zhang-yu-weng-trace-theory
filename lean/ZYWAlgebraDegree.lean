import ZYWAlgebraBounds
set_option linter.unnecessarySeqFocus false
namespace BMV55.Radix
open ZYWAlgebra
def width (u a b i : ℕ) : ℕ := if i=0 then u+1 else if i≤3 then a+1 else b+1
def Good (u a b m : ℕ) (p : P) := Fits 7 (width u a b) p ∧ Bounded 7 m p
def VG (u a b m : ℕ) (v : V P) := Good u a b m v.l ∧ Good u a b m v.m ∧ Good u a b m v.r

theorem Good.relax {u a b m u' a' b' m' p} (h : Good u a b m p)
    (hu : u≤u') (ha : a≤a') (hb : b≤b') (hm : m≤m') : Good u' a' b' m' p := by
  refine ⟨fits_mono _ (fun i => ?_) _ h.1, bounded_mono _ hm _ h.2⟩
  simp only [width]; split_ifs <;> omega

theorem Good.sum {u a b m l p q} (h : Good u a b m p) (g : Good u a b l q) :
    Good u a b (m+l) (plus p q) := ⟨fits_add _ _ _ _ h.1 g.1,bound_add _ _ _ _ _ h.2 g.2⟩
theorem Good.mult {u a b m p} (h : Good u a b m p) (k : Int) :
    Good u a b (k.natAbs*m) (times k p) := ⟨fits_scale _ _ _ _ h.1,bound_scale _ _ _ _ h.2⟩
theorem Good.shifts {u a b m p} (h : Good u a b m p) (i : ℕ) :
    Good (u+(if i=0 then 1 else 0)) (a+(if 1≤i ∧ i≤3 then 1 else 0))
      (b+(if 3<i then 1 else 0)) m (sh i p) := by
  refine ⟨fits_shift _ _ _ _ (fun j => ?_) _ h.1, bound_shift _ _ _ _ h.2⟩
  simp only [width]
  split_ifs <;> omega

theorem good_DA {u a b m x} (h : VG u a b m x) : VG u (a+1) b (3*m) (diagAct 1 x) := by
  obtain ⟨h0,h1,h2⟩ := h
  have s {i : ℕ} (hi : i ∈ [1,2,3]) {p : P} (hp : Good u a b m p) : Good u (a+1) b m (sh i p) := by
    simp at hi; rcases hi with rfl|rfl|rfl <;> simpa using hp.shifts _
  exact ⟨(s (by decide : 1∈[1,2,3]) h0).relax (by omega) (by omega) (by omega) (by omega),
    ((s (by decide) h1).sum (s (by decide) h1)).relax (by omega) (by omega) (by omega) (by omega),
    ((s (by decide) h2).sum ((s (by decide) h2).sum (s (by decide) h2))).relax (by omega) (by omega) (by omega) (by omega)⟩
theorem good_DB {u a b m x} (h : VG u a b m x) : VG u a (b+1) (3*m) (diagAct 4 x) := by
  obtain ⟨h0,h1,h2⟩ := h
  have s {i : ℕ} (hi : i ∈ [4,5,6]) {p : P} (hp : Good u a b m p) : Good u a (b+1) m (sh i p) := by
    simp at hi; rcases hi with rfl|rfl|rfl <;> simpa using hp.shifts _
  exact ⟨(s (by decide : 4∈[4,5,6]) h0).relax (by omega) (by omega) (by omega) (by omega),
    ((s (by decide) h1).sum (s (by decide) h1)).relax (by omega) (by omega) (by omega) (by omega),
    ((s (by decide) h2).sum ((s (by decide) h2).sum (s (by decide) h2))).relax (by omega) (by omega) (by omega) (by omega)⟩

theorem good_H {u a b m x} (h : VG u a b m x) : VG (u+1) a b (15*m) (houseAct x) := by
  obtain ⟨h0,h1,h2⟩ := h
  have s {p : P} (hp : Good u a b m p) : Good (u+1) a b m (sh 0 p) := by simpa using hp.shifts 0
  have lift {p : P} (hp : Good u a b m p) : Good (u+1) a b m p := hp.relax (by omega) le_rfl le_rfl le_rfl
  have hh {p : P} (hp : Good u a b m p) := (s hp).sum ((lift hp).mult 4)
  have com := ((s h0).sum (((lift h0).mult 2).sum ((lift h1).sum (lift h2)))).mult (-2)
  refine ⟨((hh h0).sum com).relax le_rfl le_rfl le_rfl ?_,
    ((hh h1).sum com).relax le_rfl le_rfl le_rfl ?_,
    ((hh h2).sum com).relax le_rfl le_rfl le_rfl ?_⟩ <;> norm_num <;> omega

def weight (w : List Bool) : ℕ := 3^(w.count true)*675^(w.count false)
theorem good_run (w : List Bool) (x : V P) (h : VG 0 0 0 1 x) :
    VG (2*w.count false) (w.count true) (w.count false) (weight w) (run w x) := by
  induction w with
  | nil => simpa [weight,run] using h
  | cons b w ih =>
    cases b with
    | false =>
      have hh := good_H (good_DB (good_H ih))
      convert hh using 1 <;> simp [run,weight,pow_succ] <;> ring
    | true =>
      have hh := good_DA ih
      convert hh using 1 <;> simp [run,weight,pow_succ] <;> ring

theorem good_trace (w : List Bool) :
    Good (2*w.count false) (w.count true) (w.count false) (3*weight w) (traceP w) := by
  have he : Good 0 0 0 1 (z 7) := ⟨fits_z _ _,bound_z _ _⟩
  have ho : Good 0 0 0 1 (c 7 1) := ⟨fits_c _ _ (by intro i; unfold width; split_ifs <;> omega) _,bound_c 7 1⟩
  have h0:= (good_run w ⟨c 7 1,z 7,z 7⟩ ⟨ho,he,he⟩).1
  have h1:= (good_run w ⟨z 7,c 7 1,z 7⟩ ⟨he,ho,he⟩).2.1
  have h2:= (good_run w ⟨z 7,z 7,c 7 1⟩ ⟨he,he,ho⟩).2.2
  exact (h0.sum (h1.sum h2)).relax le_rfl le_rfl le_rfl (by omega)

theorem good_defect (i : Fin 26) : Good 10 5 5 (6*3^5*675^5) (defect i) := by
  have hc : ∀ j : Fin 26, (Necklace.expand (Necklace.representative j)).count true=5 ∧
      (Necklace.expand (Necklace.representative j)).count false=5 := by decide +kernel
  have h0:= good_trace (Necklace.expand (Necklace.representative i))
  have h1:= good_trace alternating
  have ha : alternating.count true=5 ∧ alternating.count false=5 := by decide
  simp only [weight,(hc i).1,(hc i).2] at h0
  simp only [weight,ha.1,ha.2] at h1
  exact (h0.sum (h1.mult (-1))).relax le_rfl le_rfl le_rfl (by decide)

end BMV55.Radix




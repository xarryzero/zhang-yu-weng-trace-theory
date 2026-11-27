import ZYWWords
import Words
namespace BMV55.Necklace

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

def alternatingClass (w : List Bool) : Prop :=
  ∃ k : Fin 10, w = cut k.val (expand [1,1,1,1,1])

theorem eval_alternating {R : Type*} [Monoid R] (A B : R) :
    eval A B (expand [1,1,1,1,1]) = (A*B)^5 := by
  rw [eval_expand]
  simp [pow_succ']

theorem lower_of_representatives (A B : M3 ℝ)
    (hl : ∀ i : Fin 26, ((A*B)^5).trace ≤
      ((representative i).map (fun e => A^e*B)).prod.trace)
    (w : List Bool) (hb : balanced w) :
    ((A*B)^5).trace ≤ (eval A B w).trace := by
  obtain ⟨i,hi⟩ := trace_classify A B w hb
  simpa [hi] using hl i

theorem strict_of_representatives (A B : M3 ℝ)
    (hl : ∀ i : Fin 26, representative i ≠ [1,1,1,1,1] →
      ((A*B)^5).trace < ((representative i).map (fun e => A^e*B)).prod.trace)
    (w : List Bool) (hb : balanced w) (hn : ¬ alternatingClass w) :
    ((A*B)^5).trace < (eval A B w).trace := by
  obtain ⟨i,k,rfl⟩ := classify w hb
  have h : representative i ≠ [1,1,1,1,1] := by
    intro eq
    exact hn ⟨k,by rw [eq]⟩
  rw [trace_cut,eval_expand]
  exact hl i h

theorem alternating_equality (A B : M3 ℝ) (w : List Bool) (h : alternatingClass w) :
    (eval A B w).trace = ((A*B)^5).trace := by
  obtain ⟨k,rfl⟩ := h
  rw [trace_cut,eval_alternating]

theorem eval_when_commuting {R : Type*} [Monoid R] (A B : R) (h : Commute A B) (w : List Bool) :
    eval A B w = A^(w.count true) * B^(w.count false) := by
  induction w with
  | nil => simp [eval]
  | cons b w ih =>
    cases b
    · simp [eval,ih,List.count_cons,pow_succ',← mul_assoc]
      rw [← (h.pow_left _).eq]
    · simp [eval,ih,List.count_cons,pow_succ',mul_assoc]

private theorem count_sum (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp only [List.count_cons, List.length_cons] <;> simp <;> omega

theorem commuting_equality {R : Type*} [Monoid R] (A B : R) (h : Commute A B)
    (w : List Bool) (hb : balanced w) : eval A B w = (A*B)^5 := by
  obtain ⟨hlen,hA⟩ := hb
  have ct := count_sum w
  have hB : w.count false = 5 := by omega
  rw [eval_when_commuting A B h,hA,hB,h.mul_pow]

def enumerate : ℕ → ℕ → List (List Bool)
  | 0,m => [List.replicate m false]
  | n+1,0 => [List.replicate (n+1) true]
  | n+1,m+1 => ((enumerate (n+1) m).map (false :: ·)) ++ ((enumerate n (m+1)).map (true :: ·))

private theorem eval_bs {R : Type*} [Monoid R] (A B : R) (j : ℕ) :
    eval A B (List.replicate j false) = B^j := by
  induction j with
  | zero => simp [eval]
  | succ _ ih => simp [List.replicate_succ,eval,ih,pow_succ']

private theorem eval_prefix_sum {R : Type*} [Semiring R] (A B : R) (b : Bool) (ws : List (List Bool)) :
    ((ws.map (b :: ·)).map (eval A B)).sum = (if b then A else B) * (ws.map (eval A B)).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp only [List.map_cons,List.sum_cons,ih,eval,mul_add]

theorem enumerate_sum {R : Type*} [Semiring R] (A B : R) : ∀ i j,
    ((enumerate i j).map (eval A B)).sum = wordSum A B i j
  | 0,m => by simp [enumerate,wordSum,eval_bs]
  | n+1,0 => by simp [enumerate,wordSum,eval_as]
  | n+1,m+1 => by
    simp only [enumerate,List.map_append,List.sum_append,eval_prefix_sum,
      enumerate_sum A B (n+1) m, enumerate_sum A B n (m+1), wordSum]
    exact add_comm _ _

private theorem enumerate55 : enumerate 5 5 = allWords := by
  simp only [enumerate]
  decide

theorem literal_word_sum {R : Type*} [Semiring R] (A B : R) :
    (allWords.map (eval A B)).sum = wordSum A B 5 5 := by
  rw [← enumerate55,enumerate_sum]

end BMV55.Necklace

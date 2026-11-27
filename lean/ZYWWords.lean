import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum

namespace BMV55.Necklace

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

/-- A is true and B is false. -/
def eval {R : Type*} [Monoid R] (A B : R) : List Bool → R
  | [] => 1
  | h :: rest => (if h then A else B) * eval A B rest

theorem eval_append {R : Type*} [Monoid R] (A B : R) (l k : List Bool) :
    eval A B (l ++ k) = eval A B l * eval A B k := by
  induction l with
  | nil => simp [eval]
  | cons _ _ ih => simp [eval,ih,mul_assoc]

def cut (k : ℕ) (w : List Bool) : List Bool := w.drop k ++ w.take k

theorem trace_cut {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (A B : Matrix n n R) (w : List Bool) (k : ℕ) :
    (eval A B (cut k w)).trace = (eval A B w).trace := by
  rw [cut,eval_append,Matrix.trace_mul_comm,← eval_append,List.take_append_drop]

def expand : List ℕ → List Bool
  | [] => []
  | e :: es => List.replicate e true ++ false :: expand es

theorem eval_as {R : Type*} [Monoid R] (A B : R) (n : ℕ) :
    eval A B (List.replicate n true) = A^n := by
  induction n with
  | zero => simp [eval]
  | succ _ ih => simp [List.replicate_succ,eval,ih,pow_succ']

theorem eval_expand {R : Type*} [Monoid R] (A B : R) (v : List ℕ) :
    eval A B (expand v) = (v.map (fun e => A^e*B)).prod := by
  induction v with
  | nil => simp [expand,eval]
  | cons _ _ ih => simp [expand,eval_append,eval_as,eval,ih,mul_assoc]

def reps : List (List ℕ) := [[0,0,0,0,5],
  [0,0,0,1,4],
  [0,0,0,2,3],
  [0,0,0,3,2],
  [0,0,0,4,1],
  [0,0,1,0,4],
  [0,0,1,1,3],
  [0,0,1,2,2],
  [0,0,1,3,1],
  [0,0,2,0,3],
  [0,0,2,1,2],
  [0,0,2,2,1],
  [0,0,3,0,2],
  [0,0,3,1,1],
  [0,0,4,0,1],
  [0,1,0,1,3],
  [0,1,0,2,2],
  [0,1,0,3,1],
  [0,1,1,0,3],
  [0,1,1,1,2],
  [0,1,1,2,1],
  [0,1,2,0,2],
  [0,1,2,1,1],
  [0,2,0,2,1],
  [0,2,1,1,1],
  [1,1,1,1,1]]

def balanced (w : List Bool) : Prop := w.length = 10 ∧ w.count true = 5

def cube : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => ((cube n).map (false :: ·)) ++ ((cube n).map (true :: ·))

theorem mem_cube (w : List Bool) (n : ℕ) : w ∈ cube n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [cube]
  | succ n ih =>
    cases w with
    | nil => simp [cube]
    | cons h t => cases h <;> simp [cube,ih]

def allWords : List (List Bool) := (cube 10).filter (fun w => w.count true == 5)

theorem mem_allWords (w : List Bool) : w ∈ allWords ↔ balanced w := by
  simp [allWords,mem_cube,balanced]

/-- Each pair is (necklace index, cut in letters). The kernel checks the table
in the same order as the independent enumeration of all ten-letter words. -/
private def routing : List (Fin 26 × Fin 10) :=
 [(0,9),(1,9),(2,9),(3,9),(4,9),(0,0),(5,9),(6,9),(7,9),(8,9),(1,0),(9,9),(10,9),(11,9),
  (2,0),(12,9),(13,9),(3,0),(14,9),(4,0),(0,1),(14,6),(15,9),(16,9),(17,9),(5,0),(18,9),(19,9),
  (20,9),(6,0),(21,9),(22,9),(7,0),(15,2),(8,0),(1,1),(12,5),(21,5),(23,9),(9,0),(23,3),(24,9),
  (10,0),(16,2),(11,0),(2,1),(9,4),(18,4),(12,0),(17,2),(13,0),(3,1),(5,3),(14,0),(4,1),(0,2),
  (4,7),(8,7),(11,7),(13,7),(14,7),(17,7),(20,7),(22,7),(15,0),(23,7),(24,7),(16,0),(18,2),(17,0),
  (5,1),(13,5),(22,5),(24,5),(18,0),(24,3),(25,1),(19,0),(19,2),(20,0),(6,1),(10,4),(19,4),(21,0),
  (20,2),(22,0),(7,1),(6,3),(15,3),(8,1),(1,2),(3,6),(7,6),(10,6),(12,6),(16,6),(19,6),(21,6),
  (21,2),(23,0),(9,1),(11,4),(20,4),(23,4),(22,2),(24,0),(10,1),(7,3),(16,3),(11,1),(2,2),(2,5),
  (6,5),(9,5),(15,5),(18,5),(12,1),(8,3),(17,3),(13,1),(3,2),(1,4),(5,4),(14,1),(4,2),(0,3),
  (0,8),(1,8),(2,8),(3,8),(4,8),(5,8),(6,8),(7,8),(8,8),(9,8),(10,8),(11,8),(12,8),(13,8),
  (14,8),(14,5),(15,8),(16,8),(17,8),(18,8),(19,8),(20,8),(21,8),(22,8),(15,1),(12,4),(21,4),(23,8),
  (23,2),(24,8),(16,1),(9,3),(18,3),(17,1),(5,2),(4,6),(8,6),(11,6),(13,6),(17,6),(20,6),(22,6),
  (23,6),(24,6),(18,1),(13,4),(22,4),(24,4),(24,2),(25,0),(19,1),(10,3),(19,3),(20,1),(6,2),(3,5),
  (7,5),(10,5),(16,5),(19,5),(21,1),(11,3),(20,3),(22,1),(7,2),(2,4),(6,4),(15,4),(8,2),(1,3),
  (0,7),(1,7),(2,7),(3,7),(5,7),(6,7),(7,7),(9,7),(10,7),(12,7),(14,4),(15,7),(16,7),(18,7),
  (19,7),(21,7),(12,3),(21,3),(23,1),(9,2),(4,5),(8,5),(11,5),(17,5),(20,5),(23,5),(13,3),(22,3),
  (24,1),(10,2),(3,4),(7,4),(16,4),(11,2),(2,3),(0,6),(1,6),(2,6),(5,6),(6,6),(9,6),(14,3),
  (15,6),(18,6),(12,2),(4,4),(8,4),(17,4),(13,2),(3,3),(0,5),(1,5),(5,5),(14,2),(4,3),(0,4)]

def representative (i : Fin 26) : List ℕ := reps[i.val]'(by exact i.isLt)
private def decode (s : Fin 26 × Fin 10) := cut s.2.val (expand (representative s.1))

private theorem routing_correct : allWords = routing.map decode := by decide

theorem word_count : allWords.length = 252 := by decide
theorem necklace_count : reps.length = 26 := by decide

theorem representative_mem (i : Fin 26) : representative i ∈ reps := by
  exact List.getElem_mem _

theorem classify (w : List Bool) (h : balanced w) :
    ∃ i : Fin 26, ∃ k : Fin 10, w = cut k.val (expand (representative i)) := by
  have hw := (mem_allWords w).2 h
  rw [routing_correct,List.mem_map] at hw
  obtain ⟨⟨i,k⟩,_,rfl⟩ := hw
  exact ⟨i,k,rfl⟩

theorem trace_classify {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (A B : Matrix n n R) (w : List Bool) (h : balanced w) :
    ∃ i : Fin 26, (eval A B w).trace = ((representative i).map (fun e => A^e*B)).prod.trace := by
  obtain ⟨i,k,rfl⟩ := classify w h
  exact ⟨i,by rw [trace_cut,eval_expand]⟩

/-- Direct finite comparison: no two representatives differ by a cyclic cut. -/
theorem disjoint_representatives : reps.Pairwise (fun e f =>
    ∀ k : Fin 10, cut k.val (expand e) ≠ expand f) := by decide

end BMV55.Necklace

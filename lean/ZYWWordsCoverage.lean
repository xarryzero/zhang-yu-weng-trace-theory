import ZYWWords
namespace BMV55.Necklace
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Distinct word count counts distinct literal lists, including the two alternating words. -/
theorem distinct_literal_words : allWords.Nodup := by decide

def orbit (i : Fin 26) : List (List Bool) :=
  ((List.range 10).map (fun k => cut k (expand (representative i)))).eraseDups

theorem orbit_sizes : ∀ i : Fin 26, (orbit i).length = if i = 25 then 2 else 10 := by decide

theorem representative_balanced : ∀ i : Fin 26,
    (expand (representative i)).length = 10 ∧ (expand (representative i)).count true = 5 := by decide

end BMV55.Necklace
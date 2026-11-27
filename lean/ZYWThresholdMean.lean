import ZYWThresholdSeries
namespace BMV55.Mixed
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000
variable {H : Type*} [Ring H] (P R S T : H)
private lemma mean000000 :
  (wordSum (aa P R) (bb S T) 0 0) (0, 0, 0, 0, 0, 0) = 1 := by
  simp only [alt,wordSum,pow_zero]
  change (AddMonoidAlgebra.single (0 : E) (1 : H)) (0 : E) = 1
  simp [AddMonoidAlgebra.single]
private lemma mean000001 :
  (wordSum (aa P R) (bb S T) 0 1) (0, 0, 0, 0, 0, 1) = (T) := by
  rw [wright]
  simp only [spreadA, spreadB, apply_add, zero3, zero4, succ5, mean000000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean000010 :
  (wordSum (aa P R) (bb S T) 0 1) (0, 0, 0, 0, 1, 0) = (S) := by
  rw [wright]
  simp only [spreadA, spreadB, apply_add, zero3, succ4, zero5, mean000000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean000100 :
  (wordSum (aa P R) (bb S T) 0 1) (0, 0, 0, 1, 0, 0) = 1 := by
  rw [wright]
  simp only [spreadA, spreadB, apply_add, succ3, zero4, zero5, mean000000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean001000 :
  (wordSum (aa P R) (bb S T) 1 0) (0, 0, 1, 0, 0, 0) = (R) := by
  rw [wleft]
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, mean000000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean010000 :
  (wordSum (aa P R) (bb S T) 1 0) (0, 1, 0, 0, 0, 0) = (P) := by
  rw [wleft]
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, mean000000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean100000 :
  (wordSum (aa P R) (bb S T) 1 0) (1, 0, 0, 0, 0, 0) = 1 := by
  rw [wleft]
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, mean000000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean000011 :
  (wordSum (aa P R) (bb S T) 0 2) (0, 0, 0, 0, 1, 1) = (S * T) + (T * S) := by
  rw [wright]
  simp only [spreadA, spreadB, apply_add, zero3, succ4, succ5, mean000001, mean000010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean000101 :
  (wordSum (aa P R) (bb S T) 0 2) (0, 0, 0, 1, 0, 1) = (2 : H) * (T) := by
  rw [wright]
  simp only [spreadA, spreadB, apply_add, succ3, zero4, succ5, mean000001, mean000100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean000110 :
  (wordSum (aa P R) (bb S T) 0 2) (0, 0, 0, 1, 1, 0) = (2 : H) * (S) := by
  rw [wright]
  simp only [spreadA, spreadB, apply_add, succ3, succ4, zero5, mean000010, mean000100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean000200 :
  (wordSum (aa P R) (bb S T) 0 2) (0, 0, 0, 2, 0, 0) = 1 := by
  rw [wright]
  simp only [spreadA, spreadB, apply_add, succ3, zero4, zero5, mean000100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean001001 :
  (wordSum (aa P R) (bb S T) 1 1) (0, 0, 1, 0, 0, 1) = (R * T) + (T * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 1 + bb S T * wordSum (aa P R) (bb S T) 1 0) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, zero3, zero4, succ5, mean000001, mean001000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean001010 :
  (wordSum (aa P R) (bb S T) 1 1) (0, 0, 1, 0, 1, 0) = (R * S) + (S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 1 + bb S T * wordSum (aa P R) (bb S T) 1 0) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, zero3, succ4, zero5, mean000010, mean001000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean001100 :
  (wordSum (aa P R) (bb S T) 1 1) (0, 0, 1, 1, 0, 0) = (2 : H) * (R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 1 + bb S T * wordSum (aa P R) (bb S T) 1 0) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, succ3, zero4, zero5, mean000100, mean001000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean010001 :
  (wordSum (aa P R) (bb S T) 1 1) (0, 1, 0, 0, 0, 1) = (P * T) + (T * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 1 + bb S T * wordSum (aa P R) (bb S T) 1 0) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, zero3, zero4, succ5, mean000001, mean010000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean010010 :
  (wordSum (aa P R) (bb S T) 1 1) (0, 1, 0, 0, 1, 0) = (P * S) + (S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 1 + bb S T * wordSum (aa P R) (bb S T) 1 0) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, zero3, succ4, zero5, mean000010, mean010000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean010100 :
  (wordSum (aa P R) (bb S T) 1 1) (0, 1, 0, 1, 0, 0) = (2 : H) * (P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 1 + bb S T * wordSum (aa P R) (bb S T) 1 0) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, succ3, zero4, zero5, mean000100, mean010000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean011000 :
  (wordSum (aa P R) (bb S T) 2 0) (0, 1, 1, 0, 0, 0) = (P * R) + (R * P) := by
  rw [wleft]
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, mean001000, mean010000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean100001 :
  (wordSum (aa P R) (bb S T) 1 1) (1, 0, 0, 0, 0, 1) = (2 : H) * (T) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 1 + bb S T * wordSum (aa P R) (bb S T) 1 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, zero3, zero4, succ5, mean000001, mean100000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean100010 :
  (wordSum (aa P R) (bb S T) 1 1) (1, 0, 0, 0, 1, 0) = (2 : H) * (S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 1 + bb S T * wordSum (aa P R) (bb S T) 1 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, zero3, succ4, zero5, mean000010, mean100000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean100100 :
  (wordSum (aa P R) (bb S T) 1 1) (1, 0, 0, 1, 0, 0) = (2 : H) * 1 := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 1 + bb S T * wordSum (aa P R) (bb S T) 1 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, zero4, zero5, mean000100, mean100000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean101000 :
  (wordSum (aa P R) (bb S T) 2 0) (1, 0, 1, 0, 0, 0) = (2 : H) * (R) := by
  rw [wleft]
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, mean001000, mean100000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean110000 :
  (wordSum (aa P R) (bb S T) 2 0) (1, 1, 0, 0, 0, 0) = (2 : H) * (P) := by
  rw [wleft]
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, mean010000, mean100000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean200000 :
  (wordSum (aa P R) (bb S T) 2 0) (2, 0, 0, 0, 0, 0) = 1 := by
  rw [wleft]
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, mean100000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean000111 :
  (wordSum (aa P R) (bb S T) 0 3) (0, 0, 0, 1, 1, 1) = (3 : H) * (S * T) + (3 : H) * (T * S) := by
  rw [wright]
  simp only [spreadA, spreadB, apply_add, succ3, succ4, succ5, mean000011, mean000101, mean000110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean000201 :
  (wordSum (aa P R) (bb S T) 0 3) (0, 0, 0, 2, 0, 1) = (3 : H) * (T) := by
  rw [wright]
  simp only [spreadA, spreadB, apply_add, succ3, zero4, succ5, mean000101, mean000200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean000210 :
  (wordSum (aa P R) (bb S T) 0 3) (0, 0, 0, 2, 1, 0) = (3 : H) * (S) := by
  rw [wright]
  simp only [spreadA, spreadB, apply_add, succ3, succ4, zero5, mean000110, mean000200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean000300 :
  (wordSum (aa P R) (bb S T) 0 3) (0, 0, 0, 3, 0, 0) = 1 := by
  rw [wright]
  simp only [spreadA, spreadB, apply_add, succ3, zero4, zero5, mean000200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean001011 :
  (wordSum (aa P R) (bb S T) 1 2) (0, 0, 1, 0, 1, 1) = (R * S * T) + (R * T * S) + (S * R * T) + (S * T * R) + (T * R * S) + (T * S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 2 + bb S T * wordSum (aa P R) (bb S T) 1 1) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, zero3, succ4, succ5, mean000011, mean001001, mean001010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean001101 :
  (wordSum (aa P R) (bb S T) 1 2) (0, 0, 1, 1, 0, 1) = (3 : H) * (R * T) + (3 : H) * (T * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 2 + bb S T * wordSum (aa P R) (bb S T) 1 1) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, succ3, zero4, succ5, mean000101, mean001001, mean001100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean001110 :
  (wordSum (aa P R) (bb S T) 1 2) (0, 0, 1, 1, 1, 0) = (3 : H) * (R * S) + (3 : H) * (S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 2 + bb S T * wordSum (aa P R) (bb S T) 1 1) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, succ3, succ4, zero5, mean000110, mean001010, mean001100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean001200 :
  (wordSum (aa P R) (bb S T) 1 2) (0, 0, 1, 2, 0, 0) = (3 : H) * (R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 2 + bb S T * wordSum (aa P R) (bb S T) 1 1) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, succ3, zero4, zero5, mean000200, mean001100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean010011 :
  (wordSum (aa P R) (bb S T) 1 2) (0, 1, 0, 0, 1, 1) = (P * S * T) + (P * T * S) + (S * P * T) + (S * T * P) + (T * P * S) + (T * S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 2 + bb S T * wordSum (aa P R) (bb S T) 1 1) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, zero3, succ4, succ5, mean000011, mean010001, mean010010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean010101 :
  (wordSum (aa P R) (bb S T) 1 2) (0, 1, 0, 1, 0, 1) = (3 : H) * (P * T) + (3 : H) * (T * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 2 + bb S T * wordSum (aa P R) (bb S T) 1 1) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, succ3, zero4, succ5, mean000101, mean010001, mean010100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean010110 :
  (wordSum (aa P R) (bb S T) 1 2) (0, 1, 0, 1, 1, 0) = (3 : H) * (P * S) + (3 : H) * (S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 2 + bb S T * wordSum (aa P R) (bb S T) 1 1) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, succ3, succ4, zero5, mean000110, mean010010, mean010100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean010200 :
  (wordSum (aa P R) (bb S T) 1 2) (0, 1, 0, 2, 0, 0) = (3 : H) * (P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 2 + bb S T * wordSum (aa P R) (bb S T) 1 1) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, succ3, zero4, zero5, mean000200, mean010100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean011001 :
  (wordSum (aa P R) (bb S T) 2 1) (0, 1, 1, 0, 0, 1) = (P * R * T) + (P * T * R) + (R * P * T) + (R * T * P) + (T * P * R) + (T * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 1 + bb S T * wordSum (aa P R) (bb S T) 2 0) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, zero3, zero4, succ5, mean001001, mean010001, mean011000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean011010 :
  (wordSum (aa P R) (bb S T) 2 1) (0, 1, 1, 0, 1, 0) = (P * R * S) + (P * S * R) + (R * P * S) + (R * S * P) + (S * P * R) + (S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 1 + bb S T * wordSum (aa P R) (bb S T) 2 0) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, zero3, succ4, zero5, mean001010, mean010010, mean011000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean011100 :
  (wordSum (aa P R) (bb S T) 2 1) (0, 1, 1, 1, 0, 0) = (3 : H) * (P * R) + (3 : H) * (R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 1 + bb S T * wordSum (aa P R) (bb S T) 2 0) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, succ3, zero4, zero5, mean001100, mean010100, mean011000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean100011 :
  (wordSum (aa P R) (bb S T) 1 2) (1, 0, 0, 0, 1, 1) = (3 : H) * (S * T) + (3 : H) * (T * S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 2 + bb S T * wordSum (aa P R) (bb S T) 1 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, zero3, succ4, succ5, mean000011, mean100001, mean100010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean100101 :
  (wordSum (aa P R) (bb S T) 1 2) (1, 0, 0, 1, 0, 1) = (6 : H) * (T) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 2 + bb S T * wordSum (aa P R) (bb S T) 1 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, zero4, succ5, mean000101, mean100001, mean100100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean100110 :
  (wordSum (aa P R) (bb S T) 1 2) (1, 0, 0, 1, 1, 0) = (6 : H) * (S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 2 + bb S T * wordSum (aa P R) (bb S T) 1 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, succ4, zero5, mean000110, mean100010, mean100100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean100200 :
  (wordSum (aa P R) (bb S T) 1 2) (1, 0, 0, 2, 0, 0) = (3 : H) * 1 := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 2 + bb S T * wordSum (aa P R) (bb S T) 1 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, zero4, zero5, mean000200, mean100100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean101001 :
  (wordSum (aa P R) (bb S T) 2 1) (1, 0, 1, 0, 0, 1) = (3 : H) * (R * T) + (3 : H) * (T * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 1 + bb S T * wordSum (aa P R) (bb S T) 2 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, zero3, zero4, succ5, mean001001, mean100001, mean101000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean101010 :
  (wordSum (aa P R) (bb S T) 2 1) (1, 0, 1, 0, 1, 0) = (3 : H) * (R * S) + (3 : H) * (S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 1 + bb S T * wordSum (aa P R) (bb S T) 2 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, zero3, succ4, zero5, mean001010, mean100010, mean101000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean101100 :
  (wordSum (aa P R) (bb S T) 2 1) (1, 0, 1, 1, 0, 0) = (6 : H) * (R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 1 + bb S T * wordSum (aa P R) (bb S T) 2 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, zero4, zero5, mean001100, mean100100, mean101000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean110001 :
  (wordSum (aa P R) (bb S T) 2 1) (1, 1, 0, 0, 0, 1) = (3 : H) * (P * T) + (3 : H) * (T * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 1 + bb S T * wordSum (aa P R) (bb S T) 2 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, zero3, zero4, succ5, mean010001, mean100001, mean110000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean110010 :
  (wordSum (aa P R) (bb S T) 2 1) (1, 1, 0, 0, 1, 0) = (3 : H) * (P * S) + (3 : H) * (S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 1 + bb S T * wordSum (aa P R) (bb S T) 2 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, zero3, succ4, zero5, mean010010, mean100010, mean110000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean110100 :
  (wordSum (aa P R) (bb S T) 2 1) (1, 1, 0, 1, 0, 0) = (6 : H) * (P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 1 + bb S T * wordSum (aa P R) (bb S T) 2 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, zero4, zero5, mean010100, mean100100, mean110000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean111000 :
  (wordSum (aa P R) (bb S T) 3 0) (1, 1, 1, 0, 0, 0) = (3 : H) * (P * R) + (3 : H) * (R * P) := by
  rw [wleft]
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, mean011000, mean101000, mean110000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean200001 :
  (wordSum (aa P R) (bb S T) 2 1) (2, 0, 0, 0, 0, 1) = (3 : H) * (T) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 1 + bb S T * wordSum (aa P R) (bb S T) 2 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, zero3, zero4, succ5, mean100001, mean200000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean200010 :
  (wordSum (aa P R) (bb S T) 2 1) (2, 0, 0, 0, 1, 0) = (3 : H) * (S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 1 + bb S T * wordSum (aa P R) (bb S T) 2 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, zero3, succ4, zero5, mean100010, mean200000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean200100 :
  (wordSum (aa P R) (bb S T) 2 1) (2, 0, 0, 1, 0, 0) = (3 : H) * 1 := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 1 + bb S T * wordSum (aa P R) (bb S T) 2 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, zero4, zero5, mean100100, mean200000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean201000 :
  (wordSum (aa P R) (bb S T) 3 0) (2, 0, 1, 0, 0, 0) = (3 : H) * (R) := by
  rw [wleft]
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, mean101000, mean200000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean210000 :
  (wordSum (aa P R) (bb S T) 3 0) (2, 1, 0, 0, 0, 0) = (3 : H) * (P) := by
  rw [wleft]
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, mean110000, mean200000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean300000 :
  (wordSum (aa P R) (bb S T) 3 0) (3, 0, 0, 0, 0, 0) = 1 := by
  rw [wleft]
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, mean200000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean000211 :
  (wordSum (aa P R) (bb S T) 0 4) (0, 0, 0, 2, 1, 1) = (6 : H) * (S * T) + (6 : H) * (T * S) := by
  rw [wright]
  simp only [spreadA, spreadB, apply_add, succ3, succ4, succ5, mean000111, mean000201, mean000210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean000301 :
  (wordSum (aa P R) (bb S T) 0 4) (0, 0, 0, 3, 0, 1) = (4 : H) * (T) := by
  rw [wright]
  simp only [spreadA, spreadB, apply_add, succ3, zero4, succ5, mean000201, mean000300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean000310 :
  (wordSum (aa P R) (bb S T) 0 4) (0, 0, 0, 3, 1, 0) = (4 : H) * (S) := by
  rw [wright]
  simp only [spreadA, spreadB, apply_add, succ3, succ4, zero5, mean000210, mean000300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean001111 :
  (wordSum (aa P R) (bb S T) 1 3) (0, 0, 1, 1, 1, 1) = (4 : H) * (R * S * T) + (4 : H) * (R * T * S) + (4 : H) * (S * R * T) + (4 : H) * (S * T * R) + (4 : H) * (T * R * S) + (4 : H) * (T * S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 3 + bb S T * wordSum (aa P R) (bb S T) 1 2) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, succ3, succ4, succ5, mean000111, mean001011, mean001101, mean001110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean001201 :
  (wordSum (aa P R) (bb S T) 1 3) (0, 0, 1, 2, 0, 1) = (6 : H) * (R * T) + (6 : H) * (T * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 3 + bb S T * wordSum (aa P R) (bb S T) 1 2) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, succ3, zero4, succ5, mean000201, mean001101, mean001200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean001210 :
  (wordSum (aa P R) (bb S T) 1 3) (0, 0, 1, 2, 1, 0) = (6 : H) * (R * S) + (6 : H) * (S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 3 + bb S T * wordSum (aa P R) (bb S T) 1 2) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, succ3, succ4, zero5, mean000210, mean001110, mean001200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean001300 :
  (wordSum (aa P R) (bb S T) 1 3) (0, 0, 1, 3, 0, 0) = (4 : H) * (R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 3 + bb S T * wordSum (aa P R) (bb S T) 1 2) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, succ3, zero4, zero5, mean000300, mean001200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean010111 :
  (wordSum (aa P R) (bb S T) 1 3) (0, 1, 0, 1, 1, 1) = (4 : H) * (P * S * T) + (4 : H) * (P * T * S) + (4 : H) * (S * P * T) + (4 : H) * (S * T * P) + (4 : H) * (T * P * S) + (4 : H) * (T * S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 3 + bb S T * wordSum (aa P R) (bb S T) 1 2) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, succ3, succ4, succ5, mean000111, mean010011, mean010101, mean010110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean010201 :
  (wordSum (aa P R) (bb S T) 1 3) (0, 1, 0, 2, 0, 1) = (6 : H) * (P * T) + (6 : H) * (T * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 3 + bb S T * wordSum (aa P R) (bb S T) 1 2) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, succ3, zero4, succ5, mean000201, mean010101, mean010200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean010210 :
  (wordSum (aa P R) (bb S T) 1 3) (0, 1, 0, 2, 1, 0) = (6 : H) * (P * S) + (6 : H) * (S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 3 + bb S T * wordSum (aa P R) (bb S T) 1 2) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, succ3, succ4, zero5, mean000210, mean010110, mean010200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean010300 :
  (wordSum (aa P R) (bb S T) 1 3) (0, 1, 0, 3, 0, 0) = (4 : H) * (P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 3 + bb S T * wordSum (aa P R) (bb S T) 1 2) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, succ3, zero4, zero5, mean000300, mean010200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean011011 :
  (wordSum (aa P R) (bb S T) 2 2) (0, 1, 1, 0, 1, 1) = (P * R * S * T) + (P * R * T * S) + (P * S * R * T) + (P * S * T * R) + (P * T * R * S) + (P * T * S * R) + (R * P * S * T) + (R * P * T * S) + (R * S * P * T) + (R * S * T * P) + (R * T * P * S) + (R * T * S * P) + (S * P * R * T) + (S * P * T * R) + (S * R * P * T) + (S * R * T * P) + (S * T * P * R) + (S * T * R * P) + (T * P * R * S) + (T * P * S * R) + (T * R * P * S) + (T * R * S * P) + (T * S * P * R) + (T * S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 2 + bb S T * wordSum (aa P R) (bb S T) 2 1) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, zero3, succ4, succ5, mean001011, mean010011, mean011001, mean011010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean011101 :
  (wordSum (aa P R) (bb S T) 2 2) (0, 1, 1, 1, 0, 1) = (4 : H) * (P * R * T) + (4 : H) * (P * T * R) + (4 : H) * (R * P * T) + (4 : H) * (R * T * P) + (4 : H) * (T * P * R) + (4 : H) * (T * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 2 + bb S T * wordSum (aa P R) (bb S T) 2 1) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, succ3, zero4, succ5, mean001101, mean010101, mean011001, mean011100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean011110 :
  (wordSum (aa P R) (bb S T) 2 2) (0, 1, 1, 1, 1, 0) = (4 : H) * (P * R * S) + (4 : H) * (P * S * R) + (4 : H) * (R * P * S) + (4 : H) * (R * S * P) + (4 : H) * (S * P * R) + (4 : H) * (S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 2 + bb S T * wordSum (aa P R) (bb S T) 2 1) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, succ3, succ4, zero5, mean001110, mean010110, mean011010, mean011100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean011200 :
  (wordSum (aa P R) (bb S T) 2 2) (0, 1, 1, 2, 0, 0) = (6 : H) * (P * R) + (6 : H) * (R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 2 + bb S T * wordSum (aa P R) (bb S T) 2 1) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, succ3, zero4, zero5, mean001200, mean010200, mean011100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean100111 :
  (wordSum (aa P R) (bb S T) 1 3) (1, 0, 0, 1, 1, 1) = (12 : H) * (S * T) + (12 : H) * (T * S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 3 + bb S T * wordSum (aa P R) (bb S T) 1 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, succ4, succ5, mean000111, mean100011, mean100101, mean100110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean100201 :
  (wordSum (aa P R) (bb S T) 1 3) (1, 0, 0, 2, 0, 1) = (12 : H) * (T) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 3 + bb S T * wordSum (aa P R) (bb S T) 1 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, zero4, succ5, mean000201, mean100101, mean100200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean100210 :
  (wordSum (aa P R) (bb S T) 1 3) (1, 0, 0, 2, 1, 0) = (12 : H) * (S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 3 + bb S T * wordSum (aa P R) (bb S T) 1 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, succ4, zero5, mean000210, mean100110, mean100200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean100300 :
  (wordSum (aa P R) (bb S T) 1 3) (1, 0, 0, 3, 0, 0) = (4 : H) * 1 := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 3 + bb S T * wordSum (aa P R) (bb S T) 1 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, zero4, zero5, mean000300, mean100200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean101011 :
  (wordSum (aa P R) (bb S T) 2 2) (1, 0, 1, 0, 1, 1) = (4 : H) * (R * S * T) + (4 : H) * (R * T * S) + (4 : H) * (S * R * T) + (4 : H) * (S * T * R) + (4 : H) * (T * R * S) + (4 : H) * (T * S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 2 + bb S T * wordSum (aa P R) (bb S T) 2 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, zero3, succ4, succ5, mean001011, mean100011, mean101001, mean101010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean101101 :
  (wordSum (aa P R) (bb S T) 2 2) (1, 0, 1, 1, 0, 1) = (12 : H) * (R * T) + (12 : H) * (T * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 2 + bb S T * wordSum (aa P R) (bb S T) 2 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, zero4, succ5, mean001101, mean100101, mean101001, mean101100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean101110 :
  (wordSum (aa P R) (bb S T) 2 2) (1, 0, 1, 1, 1, 0) = (12 : H) * (R * S) + (12 : H) * (S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 2 + bb S T * wordSum (aa P R) (bb S T) 2 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, succ4, zero5, mean001110, mean100110, mean101010, mean101100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean101200 :
  (wordSum (aa P R) (bb S T) 2 2) (1, 0, 1, 2, 0, 0) = (12 : H) * (R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 2 + bb S T * wordSum (aa P R) (bb S T) 2 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, zero4, zero5, mean001200, mean100200, mean101100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean110011 :
  (wordSum (aa P R) (bb S T) 2 2) (1, 1, 0, 0, 1, 1) = (4 : H) * (P * S * T) + (4 : H) * (P * T * S) + (4 : H) * (S * P * T) + (4 : H) * (S * T * P) + (4 : H) * (T * P * S) + (4 : H) * (T * S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 2 + bb S T * wordSum (aa P R) (bb S T) 2 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, zero3, succ4, succ5, mean010011, mean100011, mean110001, mean110010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean110101 :
  (wordSum (aa P R) (bb S T) 2 2) (1, 1, 0, 1, 0, 1) = (12 : H) * (P * T) + (12 : H) * (T * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 2 + bb S T * wordSum (aa P R) (bb S T) 2 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, zero4, succ5, mean010101, mean100101, mean110001, mean110100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean110110 :
  (wordSum (aa P R) (bb S T) 2 2) (1, 1, 0, 1, 1, 0) = (12 : H) * (P * S) + (12 : H) * (S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 2 + bb S T * wordSum (aa P R) (bb S T) 2 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, succ4, zero5, mean010110, mean100110, mean110010, mean110100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean110200 :
  (wordSum (aa P R) (bb S T) 2 2) (1, 1, 0, 2, 0, 0) = (12 : H) * (P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 2 + bb S T * wordSum (aa P R) (bb S T) 2 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, zero4, zero5, mean010200, mean100200, mean110100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean111001 :
  (wordSum (aa P R) (bb S T) 3 1) (1, 1, 1, 0, 0, 1) = (4 : H) * (P * R * T) + (4 : H) * (P * T * R) + (4 : H) * (R * P * T) + (4 : H) * (R * T * P) + (4 : H) * (T * P * R) + (4 : H) * (T * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 1 + bb S T * wordSum (aa P R) (bb S T) 3 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, zero3, zero4, succ5, mean011001, mean101001, mean110001, mean111000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean111010 :
  (wordSum (aa P R) (bb S T) 3 1) (1, 1, 1, 0, 1, 0) = (4 : H) * (P * R * S) + (4 : H) * (P * S * R) + (4 : H) * (R * P * S) + (4 : H) * (R * S * P) + (4 : H) * (S * P * R) + (4 : H) * (S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 1 + bb S T * wordSum (aa P R) (bb S T) 3 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, zero3, succ4, zero5, mean011010, mean101010, mean110010, mean111000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean111100 :
  (wordSum (aa P R) (bb S T) 3 1) (1, 1, 1, 1, 0, 0) = (12 : H) * (P * R) + (12 : H) * (R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 1 + bb S T * wordSum (aa P R) (bb S T) 3 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, zero4, zero5, mean011100, mean101100, mean110100, mean111000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean200011 :
  (wordSum (aa P R) (bb S T) 2 2) (2, 0, 0, 0, 1, 1) = (6 : H) * (S * T) + (6 : H) * (T * S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 2 + bb S T * wordSum (aa P R) (bb S T) 2 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, zero3, succ4, succ5, mean100011, mean200001, mean200010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean200101 :
  (wordSum (aa P R) (bb S T) 2 2) (2, 0, 0, 1, 0, 1) = (12 : H) * (T) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 2 + bb S T * wordSum (aa P R) (bb S T) 2 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, zero4, succ5, mean100101, mean200001, mean200100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean200110 :
  (wordSum (aa P R) (bb S T) 2 2) (2, 0, 0, 1, 1, 0) = (12 : H) * (S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 2 + bb S T * wordSum (aa P R) (bb S T) 2 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, succ4, zero5, mean100110, mean200010, mean200100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean200200 :
  (wordSum (aa P R) (bb S T) 2 2) (2, 0, 0, 2, 0, 0) = (6 : H) * 1 := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 2 + bb S T * wordSum (aa P R) (bb S T) 2 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, zero4, zero5, mean100200, mean200100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean201001 :
  (wordSum (aa P R) (bb S T) 3 1) (2, 0, 1, 0, 0, 1) = (6 : H) * (R * T) + (6 : H) * (T * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 1 + bb S T * wordSum (aa P R) (bb S T) 3 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, zero3, zero4, succ5, mean101001, mean200001, mean201000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean201010 :
  (wordSum (aa P R) (bb S T) 3 1) (2, 0, 1, 0, 1, 0) = (6 : H) * (R * S) + (6 : H) * (S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 1 + bb S T * wordSum (aa P R) (bb S T) 3 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, zero3, succ4, zero5, mean101010, mean200010, mean201000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean201100 :
  (wordSum (aa P R) (bb S T) 3 1) (2, 0, 1, 1, 0, 0) = (12 : H) * (R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 1 + bb S T * wordSum (aa P R) (bb S T) 3 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, zero4, zero5, mean101100, mean200100, mean201000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean210001 :
  (wordSum (aa P R) (bb S T) 3 1) (2, 1, 0, 0, 0, 1) = (6 : H) * (P * T) + (6 : H) * (T * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 1 + bb S T * wordSum (aa P R) (bb S T) 3 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, zero3, zero4, succ5, mean110001, mean200001, mean210000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean210010 :
  (wordSum (aa P R) (bb S T) 3 1) (2, 1, 0, 0, 1, 0) = (6 : H) * (P * S) + (6 : H) * (S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 1 + bb S T * wordSum (aa P R) (bb S T) 3 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, zero3, succ4, zero5, mean110010, mean200010, mean210000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean210100 :
  (wordSum (aa P R) (bb S T) 3 1) (2, 1, 0, 1, 0, 0) = (12 : H) * (P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 1 + bb S T * wordSum (aa P R) (bb S T) 3 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, zero4, zero5, mean110100, mean200100, mean210000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean211000 :
  (wordSum (aa P R) (bb S T) 4 0) (2, 1, 1, 0, 0, 0) = (6 : H) * (P * R) + (6 : H) * (R * P) := by
  rw [wleft]
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, mean111000, mean201000, mean210000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean300001 :
  (wordSum (aa P R) (bb S T) 3 1) (3, 0, 0, 0, 0, 1) = (4 : H) * (T) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 1 + bb S T * wordSum (aa P R) (bb S T) 3 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, zero3, zero4, succ5, mean200001, mean300000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean300010 :
  (wordSum (aa P R) (bb S T) 3 1) (3, 0, 0, 0, 1, 0) = (4 : H) * (S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 1 + bb S T * wordSum (aa P R) (bb S T) 3 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, zero3, succ4, zero5, mean200010, mean300000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean300100 :
  (wordSum (aa P R) (bb S T) 3 1) (3, 0, 0, 1, 0, 0) = (4 : H) * 1 := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 1 + bb S T * wordSum (aa P R) (bb S T) 3 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, zero4, zero5, mean200100, mean300000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean301000 :
  (wordSum (aa P R) (bb S T) 4 0) (3, 0, 1, 0, 0, 0) = (4 : H) * (R) := by
  rw [wleft]
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, mean201000, mean300000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean310000 :
  (wordSum (aa P R) (bb S T) 4 0) (3, 1, 0, 0, 0, 0) = (4 : H) * (P) := by
  rw [wleft]
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, mean210000, mean300000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean000311 :
  (wordSum (aa P R) (bb S T) 0 5) (0, 0, 0, 3, 1, 1) = (10 : H) * (S * T) + (10 : H) * (T * S) := by
  rw [wright]
  simp only [spreadA, spreadB, apply_add, succ3, succ4, succ5, mean000211, mean000301, mean000310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean001211 :
  (wordSum (aa P R) (bb S T) 1 4) (0, 0, 1, 2, 1, 1) = (10 : H) * (R * S * T) + (10 : H) * (R * T * S) + (10 : H) * (S * R * T) + (10 : H) * (S * T * R) + (10 : H) * (T * R * S) + (10 : H) * (T * S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 4 + bb S T * wordSum (aa P R) (bb S T) 1 3) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, succ3, succ4, succ5, mean000211, mean001111, mean001201, mean001210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean001301 :
  (wordSum (aa P R) (bb S T) 1 4) (0, 0, 1, 3, 0, 1) = (10 : H) * (R * T) + (10 : H) * (T * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 4 + bb S T * wordSum (aa P R) (bb S T) 1 3) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, succ3, zero4, succ5, mean000301, mean001201, mean001300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean001310 :
  (wordSum (aa P R) (bb S T) 1 4) (0, 0, 1, 3, 1, 0) = (10 : H) * (R * S) + (10 : H) * (S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 4 + bb S T * wordSum (aa P R) (bb S T) 1 3) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, succ3, succ4, zero5, mean000310, mean001210, mean001300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean010211 :
  (wordSum (aa P R) (bb S T) 1 4) (0, 1, 0, 2, 1, 1) = (10 : H) * (P * S * T) + (10 : H) * (P * T * S) + (10 : H) * (S * P * T) + (10 : H) * (S * T * P) + (10 : H) * (T * P * S) + (10 : H) * (T * S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 4 + bb S T * wordSum (aa P R) (bb S T) 1 3) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, succ3, succ4, succ5, mean000211, mean010111, mean010201, mean010210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean010301 :
  (wordSum (aa P R) (bb S T) 1 4) (0, 1, 0, 3, 0, 1) = (10 : H) * (P * T) + (10 : H) * (T * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 4 + bb S T * wordSum (aa P R) (bb S T) 1 3) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, succ3, zero4, succ5, mean000301, mean010201, mean010300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean010310 :
  (wordSum (aa P R) (bb S T) 1 4) (0, 1, 0, 3, 1, 0) = (10 : H) * (P * S) + (10 : H) * (S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 4 + bb S T * wordSum (aa P R) (bb S T) 1 3) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, succ3, succ4, zero5, mean000310, mean010210, mean010300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean011111 :
  (wordSum (aa P R) (bb S T) 2 3) (0, 1, 1, 1, 1, 1) = (5 : H) * (P * R * S * T) + (5 : H) * (P * R * T * S) + (5 : H) * (P * S * R * T) + (5 : H) * (P * S * T * R) + (5 : H) * (P * T * R * S) + (5 : H) * (P * T * S * R) + (5 : H) * (R * P * S * T) + (5 : H) * (R * P * T * S) + (5 : H) * (R * S * P * T) + (5 : H) * (R * S * T * P) + (5 : H) * (R * T * P * S) + (5 : H) * (R * T * S * P) + (5 : H) * (S * P * R * T) + (5 : H) * (S * P * T * R) + (5 : H) * (S * R * P * T) + (5 : H) * (S * R * T * P) + (5 : H) * (S * T * P * R) + (5 : H) * (S * T * R * P) + (5 : H) * (T * P * R * S) + (5 : H) * (T * P * S * R) + (5 : H) * (T * R * P * S) + (5 : H) * (T * R * S * P) + (5 : H) * (T * S * P * R) + (5 : H) * (T * S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 3 + bb S T * wordSum (aa P R) (bb S T) 2 2) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, succ3, succ4, succ5, mean001111, mean010111, mean011011, mean011101, mean011110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean011201 :
  (wordSum (aa P R) (bb S T) 2 3) (0, 1, 1, 2, 0, 1) = (10 : H) * (P * R * T) + (10 : H) * (P * T * R) + (10 : H) * (R * P * T) + (10 : H) * (R * T * P) + (10 : H) * (T * P * R) + (10 : H) * (T * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 3 + bb S T * wordSum (aa P R) (bb S T) 2 2) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, succ3, zero4, succ5, mean001201, mean010201, mean011101, mean011200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean011210 :
  (wordSum (aa P R) (bb S T) 2 3) (0, 1, 1, 2, 1, 0) = (10 : H) * (P * R * S) + (10 : H) * (P * S * R) + (10 : H) * (R * P * S) + (10 : H) * (R * S * P) + (10 : H) * (S * P * R) + (10 : H) * (S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 3 + bb S T * wordSum (aa P R) (bb S T) 2 2) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, succ3, succ4, zero5, mean001210, mean010210, mean011110, mean011200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean011300 :
  (wordSum (aa P R) (bb S T) 2 3) (0, 1, 1, 3, 0, 0) = (10 : H) * (P * R) + (10 : H) * (R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 3 + bb S T * wordSum (aa P R) (bb S T) 2 2) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, succ3, zero4, zero5, mean001300, mean010300, mean011200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean100211 :
  (wordSum (aa P R) (bb S T) 1 4) (1, 0, 0, 2, 1, 1) = (30 : H) * (S * T) + (30 : H) * (T * S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 4 + bb S T * wordSum (aa P R) (bb S T) 1 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, succ4, succ5, mean000211, mean100111, mean100201, mean100210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean100301 :
  (wordSum (aa P R) (bb S T) 1 4) (1, 0, 0, 3, 0, 1) = (20 : H) * (T) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 4 + bb S T * wordSum (aa P R) (bb S T) 1 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, zero4, succ5, mean000301, mean100201, mean100300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean100310 :
  (wordSum (aa P R) (bb S T) 1 4) (1, 0, 0, 3, 1, 0) = (20 : H) * (S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 4 + bb S T * wordSum (aa P R) (bb S T) 1 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, succ4, zero5, mean000310, mean100210, mean100300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean101111 :
  (wordSum (aa P R) (bb S T) 2 3) (1, 0, 1, 1, 1, 1) = (20 : H) * (R * S * T) + (20 : H) * (R * T * S) + (20 : H) * (S * R * T) + (20 : H) * (S * T * R) + (20 : H) * (T * R * S) + (20 : H) * (T * S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 3 + bb S T * wordSum (aa P R) (bb S T) 2 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, succ4, succ5, mean001111, mean100111, mean101011, mean101101, mean101110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean101201 :
  (wordSum (aa P R) (bb S T) 2 3) (1, 0, 1, 2, 0, 1) = (30 : H) * (R * T) + (30 : H) * (T * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 3 + bb S T * wordSum (aa P R) (bb S T) 2 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, zero4, succ5, mean001201, mean100201, mean101101, mean101200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean101210 :
  (wordSum (aa P R) (bb S T) 2 3) (1, 0, 1, 2, 1, 0) = (30 : H) * (R * S) + (30 : H) * (S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 3 + bb S T * wordSum (aa P R) (bb S T) 2 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, succ4, zero5, mean001210, mean100210, mean101110, mean101200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean101300 :
  (wordSum (aa P R) (bb S T) 2 3) (1, 0, 1, 3, 0, 0) = (20 : H) * (R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 3 + bb S T * wordSum (aa P R) (bb S T) 2 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, zero4, zero5, mean001300, mean100300, mean101200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean110111 :
  (wordSum (aa P R) (bb S T) 2 3) (1, 1, 0, 1, 1, 1) = (20 : H) * (P * S * T) + (20 : H) * (P * T * S) + (20 : H) * (S * P * T) + (20 : H) * (S * T * P) + (20 : H) * (T * P * S) + (20 : H) * (T * S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 3 + bb S T * wordSum (aa P R) (bb S T) 2 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, succ4, succ5, mean010111, mean100111, mean110011, mean110101, mean110110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean110201 :
  (wordSum (aa P R) (bb S T) 2 3) (1, 1, 0, 2, 0, 1) = (30 : H) * (P * T) + (30 : H) * (T * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 3 + bb S T * wordSum (aa P R) (bb S T) 2 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, zero4, succ5, mean010201, mean100201, mean110101, mean110200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean110210 :
  (wordSum (aa P R) (bb S T) 2 3) (1, 1, 0, 2, 1, 0) = (30 : H) * (P * S) + (30 : H) * (S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 3 + bb S T * wordSum (aa P R) (bb S T) 2 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, succ4, zero5, mean010210, mean100210, mean110110, mean110200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean110300 :
  (wordSum (aa P R) (bb S T) 2 3) (1, 1, 0, 3, 0, 0) = (20 : H) * (P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 3 + bb S T * wordSum (aa P R) (bb S T) 2 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, zero4, zero5, mean010300, mean100300, mean110200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean111011 :
  (wordSum (aa P R) (bb S T) 3 2) (1, 1, 1, 0, 1, 1) = (5 : H) * (P * R * S * T) + (5 : H) * (P * R * T * S) + (5 : H) * (P * S * R * T) + (5 : H) * (P * S * T * R) + (5 : H) * (P * T * R * S) + (5 : H) * (P * T * S * R) + (5 : H) * (R * P * S * T) + (5 : H) * (R * P * T * S) + (5 : H) * (R * S * P * T) + (5 : H) * (R * S * T * P) + (5 : H) * (R * T * P * S) + (5 : H) * (R * T * S * P) + (5 : H) * (S * P * R * T) + (5 : H) * (S * P * T * R) + (5 : H) * (S * R * P * T) + (5 : H) * (S * R * T * P) + (5 : H) * (S * T * P * R) + (5 : H) * (S * T * R * P) + (5 : H) * (T * P * R * S) + (5 : H) * (T * P * S * R) + (5 : H) * (T * R * P * S) + (5 : H) * (T * R * S * P) + (5 : H) * (T * S * P * R) + (5 : H) * (T * S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 2 + bb S T * wordSum (aa P R) (bb S T) 3 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, zero3, succ4, succ5, mean011011, mean101011, mean110011, mean111001, mean111010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean111101 :
  (wordSum (aa P R) (bb S T) 3 2) (1, 1, 1, 1, 0, 1) = (20 : H) * (P * R * T) + (20 : H) * (P * T * R) + (20 : H) * (R * P * T) + (20 : H) * (R * T * P) + (20 : H) * (T * P * R) + (20 : H) * (T * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 2 + bb S T * wordSum (aa P R) (bb S T) 3 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, zero4, succ5, mean011101, mean101101, mean110101, mean111001, mean111100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean111110 :
  (wordSum (aa P R) (bb S T) 3 2) (1, 1, 1, 1, 1, 0) = (20 : H) * (P * R * S) + (20 : H) * (P * S * R) + (20 : H) * (R * P * S) + (20 : H) * (R * S * P) + (20 : H) * (S * P * R) + (20 : H) * (S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 2 + bb S T * wordSum (aa P R) (bb S T) 3 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, succ4, zero5, mean011110, mean101110, mean110110, mean111010, mean111100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean111200 :
  (wordSum (aa P R) (bb S T) 3 2) (1, 1, 1, 2, 0, 0) = (30 : H) * (P * R) + (30 : H) * (R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 2 + bb S T * wordSum (aa P R) (bb S T) 3 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, zero4, zero5, mean011200, mean101200, mean110200, mean111100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean200111 :
  (wordSum (aa P R) (bb S T) 2 3) (2, 0, 0, 1, 1, 1) = (30 : H) * (S * T) + (30 : H) * (T * S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 3 + bb S T * wordSum (aa P R) (bb S T) 2 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, succ4, succ5, mean100111, mean200011, mean200101, mean200110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean200201 :
  (wordSum (aa P R) (bb S T) 2 3) (2, 0, 0, 2, 0, 1) = (30 : H) * (T) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 3 + bb S T * wordSum (aa P R) (bb S T) 2 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, zero4, succ5, mean100201, mean200101, mean200200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean200210 :
  (wordSum (aa P R) (bb S T) 2 3) (2, 0, 0, 2, 1, 0) = (30 : H) * (S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 3 + bb S T * wordSum (aa P R) (bb S T) 2 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, succ4, zero5, mean100210, mean200110, mean200200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean200300 :
  (wordSum (aa P R) (bb S T) 2 3) (2, 0, 0, 3, 0, 0) = (10 : H) * 1 := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 3 + bb S T * wordSum (aa P R) (bb S T) 2 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, zero4, zero5, mean100300, mean200200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean201011 :
  (wordSum (aa P R) (bb S T) 3 2) (2, 0, 1, 0, 1, 1) = (10 : H) * (R * S * T) + (10 : H) * (R * T * S) + (10 : H) * (S * R * T) + (10 : H) * (S * T * R) + (10 : H) * (T * R * S) + (10 : H) * (T * S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 2 + bb S T * wordSum (aa P R) (bb S T) 3 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, zero3, succ4, succ5, mean101011, mean200011, mean201001, mean201010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean201101 :
  (wordSum (aa P R) (bb S T) 3 2) (2, 0, 1, 1, 0, 1) = (30 : H) * (R * T) + (30 : H) * (T * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 2 + bb S T * wordSum (aa P R) (bb S T) 3 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, zero4, succ5, mean101101, mean200101, mean201001, mean201100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean201110 :
  (wordSum (aa P R) (bb S T) 3 2) (2, 0, 1, 1, 1, 0) = (30 : H) * (R * S) + (30 : H) * (S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 2 + bb S T * wordSum (aa P R) (bb S T) 3 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, succ4, zero5, mean101110, mean200110, mean201010, mean201100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean201200 :
  (wordSum (aa P R) (bb S T) 3 2) (2, 0, 1, 2, 0, 0) = (30 : H) * (R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 2 + bb S T * wordSum (aa P R) (bb S T) 3 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, zero4, zero5, mean101200, mean200200, mean201100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean210011 :
  (wordSum (aa P R) (bb S T) 3 2) (2, 1, 0, 0, 1, 1) = (10 : H) * (P * S * T) + (10 : H) * (P * T * S) + (10 : H) * (S * P * T) + (10 : H) * (S * T * P) + (10 : H) * (T * P * S) + (10 : H) * (T * S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 2 + bb S T * wordSum (aa P R) (bb S T) 3 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, zero3, succ4, succ5, mean110011, mean200011, mean210001, mean210010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean210101 :
  (wordSum (aa P R) (bb S T) 3 2) (2, 1, 0, 1, 0, 1) = (30 : H) * (P * T) + (30 : H) * (T * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 2 + bb S T * wordSum (aa P R) (bb S T) 3 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, zero4, succ5, mean110101, mean200101, mean210001, mean210100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean210110 :
  (wordSum (aa P R) (bb S T) 3 2) (2, 1, 0, 1, 1, 0) = (30 : H) * (P * S) + (30 : H) * (S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 2 + bb S T * wordSum (aa P R) (bb S T) 3 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, succ4, zero5, mean110110, mean200110, mean210010, mean210100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean210200 :
  (wordSum (aa P R) (bb S T) 3 2) (2, 1, 0, 2, 0, 0) = (30 : H) * (P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 2 + bb S T * wordSum (aa P R) (bb S T) 3 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, zero4, zero5, mean110200, mean200200, mean210100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean211001 :
  (wordSum (aa P R) (bb S T) 4 1) (2, 1, 1, 0, 0, 1) = (10 : H) * (P * R * T) + (10 : H) * (P * T * R) + (10 : H) * (R * P * T) + (10 : H) * (R * T * P) + (10 : H) * (T * P * R) + (10 : H) * (T * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 1 + bb S T * wordSum (aa P R) (bb S T) 4 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, zero3, zero4, succ5, mean111001, mean201001, mean210001, mean211000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean211010 :
  (wordSum (aa P R) (bb S T) 4 1) (2, 1, 1, 0, 1, 0) = (10 : H) * (P * R * S) + (10 : H) * (P * S * R) + (10 : H) * (R * P * S) + (10 : H) * (R * S * P) + (10 : H) * (S * P * R) + (10 : H) * (S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 1 + bb S T * wordSum (aa P R) (bb S T) 4 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, zero3, succ4, zero5, mean111010, mean201010, mean210010, mean211000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean211100 :
  (wordSum (aa P R) (bb S T) 4 1) (2, 1, 1, 1, 0, 0) = (30 : H) * (P * R) + (30 : H) * (R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 1 + bb S T * wordSum (aa P R) (bb S T) 4 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, zero4, zero5, mean111100, mean201100, mean210100, mean211000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean300011 :
  (wordSum (aa P R) (bb S T) 3 2) (3, 0, 0, 0, 1, 1) = (10 : H) * (S * T) + (10 : H) * (T * S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 2 + bb S T * wordSum (aa P R) (bb S T) 3 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, zero3, succ4, succ5, mean200011, mean300001, mean300010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean300101 :
  (wordSum (aa P R) (bb S T) 3 2) (3, 0, 0, 1, 0, 1) = (20 : H) * (T) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 2 + bb S T * wordSum (aa P R) (bb S T) 3 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, zero4, succ5, mean200101, mean300001, mean300100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean300110 :
  (wordSum (aa P R) (bb S T) 3 2) (3, 0, 0, 1, 1, 0) = (20 : H) * (S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 2 + bb S T * wordSum (aa P R) (bb S T) 3 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, succ4, zero5, mean200110, mean300010, mean300100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean300200 :
  (wordSum (aa P R) (bb S T) 3 2) (3, 0, 0, 2, 0, 0) = (10 : H) * 1 := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 2 + bb S T * wordSum (aa P R) (bb S T) 3 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, zero4, zero5, mean200200, mean300100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean301001 :
  (wordSum (aa P R) (bb S T) 4 1) (3, 0, 1, 0, 0, 1) = (10 : H) * (R * T) + (10 : H) * (T * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 1 + bb S T * wordSum (aa P R) (bb S T) 4 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, zero3, zero4, succ5, mean201001, mean300001, mean301000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean301010 :
  (wordSum (aa P R) (bb S T) 4 1) (3, 0, 1, 0, 1, 0) = (10 : H) * (R * S) + (10 : H) * (S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 1 + bb S T * wordSum (aa P R) (bb S T) 4 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, zero3, succ4, zero5, mean201010, mean300010, mean301000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean301100 :
  (wordSum (aa P R) (bb S T) 4 1) (3, 0, 1, 1, 0, 0) = (20 : H) * (R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 1 + bb S T * wordSum (aa P R) (bb S T) 4 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, zero4, zero5, mean201100, mean300100, mean301000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean310001 :
  (wordSum (aa P R) (bb S T) 4 1) (3, 1, 0, 0, 0, 1) = (10 : H) * (P * T) + (10 : H) * (T * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 1 + bb S T * wordSum (aa P R) (bb S T) 4 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, zero3, zero4, succ5, mean210001, mean300001, mean310000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean310010 :
  (wordSum (aa P R) (bb S T) 4 1) (3, 1, 0, 0, 1, 0) = (10 : H) * (P * S) + (10 : H) * (S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 1 + bb S T * wordSum (aa P R) (bb S T) 4 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, zero3, succ4, zero5, mean210010, mean300010, mean310000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean310100 :
  (wordSum (aa P R) (bb S T) 4 1) (3, 1, 0, 1, 0, 0) = (20 : H) * (P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 1 + bb S T * wordSum (aa P R) (bb S T) 4 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, zero4, zero5, mean210100, mean300100, mean310000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean311000 :
  (wordSum (aa P R) (bb S T) 5 0) (3, 1, 1, 0, 0, 0) = (10 : H) * (P * R) + (10 : H) * (R * P) := by
  rw [wleft]
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, mean211000, mean301000, mean310000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean001311 :
  (wordSum (aa P R) (bb S T) 1 5) (0, 0, 1, 3, 1, 1) = (20 : H) * (R * S * T) + (20 : H) * (R * T * S) + (20 : H) * (S * R * T) + (20 : H) * (S * T * R) + (20 : H) * (T * R * S) + (20 : H) * (T * S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 5 + bb S T * wordSum (aa P R) (bb S T) 1 4) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, succ3, succ4, succ5, mean000311, mean001211, mean001301, mean001310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean010311 :
  (wordSum (aa P R) (bb S T) 1 5) (0, 1, 0, 3, 1, 1) = (20 : H) * (P * S * T) + (20 : H) * (P * T * S) + (20 : H) * (S * P * T) + (20 : H) * (S * T * P) + (20 : H) * (T * P * S) + (20 : H) * (T * S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 5 + bb S T * wordSum (aa P R) (bb S T) 1 4) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, succ3, succ4, succ5, mean000311, mean010211, mean010301, mean010310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean011211 :
  (wordSum (aa P R) (bb S T) 2 4) (0, 1, 1, 2, 1, 1) = (15 : H) * (P * R * S * T) + (15 : H) * (P * R * T * S) + (15 : H) * (P * S * R * T) + (15 : H) * (P * S * T * R) + (15 : H) * (P * T * R * S) + (15 : H) * (P * T * S * R) + (15 : H) * (R * P * S * T) + (15 : H) * (R * P * T * S) + (15 : H) * (R * S * P * T) + (15 : H) * (R * S * T * P) + (15 : H) * (R * T * P * S) + (15 : H) * (R * T * S * P) + (15 : H) * (S * P * R * T) + (15 : H) * (S * P * T * R) + (15 : H) * (S * R * P * T) + (15 : H) * (S * R * T * P) + (15 : H) * (S * T * P * R) + (15 : H) * (S * T * R * P) + (15 : H) * (T * P * R * S) + (15 : H) * (T * P * S * R) + (15 : H) * (T * R * P * S) + (15 : H) * (T * R * S * P) + (15 : H) * (T * S * P * R) + (15 : H) * (T * S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 4 + bb S T * wordSum (aa P R) (bb S T) 2 3) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, succ3, succ4, succ5, mean001211, mean010211, mean011111, mean011201, mean011210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean011301 :
  (wordSum (aa P R) (bb S T) 2 4) (0, 1, 1, 3, 0, 1) = (20 : H) * (P * R * T) + (20 : H) * (P * T * R) + (20 : H) * (R * P * T) + (20 : H) * (R * T * P) + (20 : H) * (T * P * R) + (20 : H) * (T * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 4 + bb S T * wordSum (aa P R) (bb S T) 2 3) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, succ3, zero4, succ5, mean001301, mean010301, mean011201, mean011300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean011310 :
  (wordSum (aa P R) (bb S T) 2 4) (0, 1, 1, 3, 1, 0) = (20 : H) * (P * R * S) + (20 : H) * (P * S * R) + (20 : H) * (R * P * S) + (20 : H) * (R * S * P) + (20 : H) * (S * P * R) + (20 : H) * (S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 4 + bb S T * wordSum (aa P R) (bb S T) 2 3) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, succ3, succ4, zero5, mean001310, mean010310, mean011210, mean011300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean100311 :
  (wordSum (aa P R) (bb S T) 1 5) (1, 0, 0, 3, 1, 1) = (60 : H) * (S * T) + (60 : H) * (T * S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 0 5 + bb S T * wordSum (aa P R) (bb S T) 1 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, succ4, succ5, mean000311, mean100211, mean100301, mean100310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean101211 :
  (wordSum (aa P R) (bb S T) 2 4) (1, 0, 1, 2, 1, 1) = (60 : H) * (R * S * T) + (60 : H) * (R * T * S) + (60 : H) * (S * R * T) + (60 : H) * (S * T * R) + (60 : H) * (T * R * S) + (60 : H) * (T * S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 4 + bb S T * wordSum (aa P R) (bb S T) 2 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, succ4, succ5, mean001211, mean100211, mean101111, mean101201, mean101210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean101301 :
  (wordSum (aa P R) (bb S T) 2 4) (1, 0, 1, 3, 0, 1) = (60 : H) * (R * T) + (60 : H) * (T * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 4 + bb S T * wordSum (aa P R) (bb S T) 2 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, zero4, succ5, mean001301, mean100301, mean101201, mean101300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean101310 :
  (wordSum (aa P R) (bb S T) 2 4) (1, 0, 1, 3, 1, 0) = (60 : H) * (R * S) + (60 : H) * (S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 4 + bb S T * wordSum (aa P R) (bb S T) 2 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, succ4, zero5, mean001310, mean100310, mean101210, mean101300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean110211 :
  (wordSum (aa P R) (bb S T) 2 4) (1, 1, 0, 2, 1, 1) = (60 : H) * (P * S * T) + (60 : H) * (P * T * S) + (60 : H) * (S * P * T) + (60 : H) * (S * T * P) + (60 : H) * (T * P * S) + (60 : H) * (T * S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 4 + bb S T * wordSum (aa P R) (bb S T) 2 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, succ4, succ5, mean010211, mean100211, mean110111, mean110201, mean110210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean110301 :
  (wordSum (aa P R) (bb S T) 2 4) (1, 1, 0, 3, 0, 1) = (60 : H) * (P * T) + (60 : H) * (T * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 4 + bb S T * wordSum (aa P R) (bb S T) 2 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, zero4, succ5, mean010301, mean100301, mean110201, mean110300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean110310 :
  (wordSum (aa P R) (bb S T) 2 4) (1, 1, 0, 3, 1, 0) = (60 : H) * (P * S) + (60 : H) * (S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 4 + bb S T * wordSum (aa P R) (bb S T) 2 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, succ4, zero5, mean010310, mean100310, mean110210, mean110300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean111111 :
  (wordSum (aa P R) (bb S T) 3 3) (1, 1, 1, 1, 1, 1) = (30 : H) * (P * R * S * T) + (30 : H) * (P * R * T * S) + (30 : H) * (P * S * R * T) + (30 : H) * (P * S * T * R) + (30 : H) * (P * T * R * S) + (30 : H) * (P * T * S * R) + (30 : H) * (R * P * S * T) + (30 : H) * (R * P * T * S) + (30 : H) * (R * S * P * T) + (30 : H) * (R * S * T * P) + (30 : H) * (R * T * P * S) + (30 : H) * (R * T * S * P) + (30 : H) * (S * P * R * T) + (30 : H) * (S * P * T * R) + (30 : H) * (S * R * P * T) + (30 : H) * (S * R * T * P) + (30 : H) * (S * T * P * R) + (30 : H) * (S * T * R * P) + (30 : H) * (T * P * R * S) + (30 : H) * (T * P * S * R) + (30 : H) * (T * R * P * S) + (30 : H) * (T * R * S * P) + (30 : H) * (T * S * P * R) + (30 : H) * (T * S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 3 + bb S T * wordSum (aa P R) (bb S T) 3 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, succ4, succ5, mean011111, mean101111, mean110111, mean111011, mean111101, mean111110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean111201 :
  (wordSum (aa P R) (bb S T) 3 3) (1, 1, 1, 2, 0, 1) = (60 : H) * (P * R * T) + (60 : H) * (P * T * R) + (60 : H) * (R * P * T) + (60 : H) * (R * T * P) + (60 : H) * (T * P * R) + (60 : H) * (T * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 3 + bb S T * wordSum (aa P R) (bb S T) 3 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, zero4, succ5, mean011201, mean101201, mean110201, mean111101, mean111200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean111210 :
  (wordSum (aa P R) (bb S T) 3 3) (1, 1, 1, 2, 1, 0) = (60 : H) * (P * R * S) + (60 : H) * (P * S * R) + (60 : H) * (R * P * S) + (60 : H) * (R * S * P) + (60 : H) * (S * P * R) + (60 : H) * (S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 3 + bb S T * wordSum (aa P R) (bb S T) 3 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, succ4, zero5, mean011210, mean101210, mean110210, mean111110, mean111200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean111300 :
  (wordSum (aa P R) (bb S T) 3 3) (1, 1, 1, 3, 0, 0) = (60 : H) * (P * R) + (60 : H) * (R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 3 + bb S T * wordSum (aa P R) (bb S T) 3 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, zero4, zero5, mean011300, mean101300, mean110300, mean111200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean200211 :
  (wordSum (aa P R) (bb S T) 2 4) (2, 0, 0, 2, 1, 1) = (90 : H) * (S * T) + (90 : H) * (T * S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 4 + bb S T * wordSum (aa P R) (bb S T) 2 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, succ4, succ5, mean100211, mean200111, mean200201, mean200210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean200301 :
  (wordSum (aa P R) (bb S T) 2 4) (2, 0, 0, 3, 0, 1) = (60 : H) * (T) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 4 + bb S T * wordSum (aa P R) (bb S T) 2 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, zero4, succ5, mean100301, mean200201, mean200300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean200310 :
  (wordSum (aa P R) (bb S T) 2 4) (2, 0, 0, 3, 1, 0) = (60 : H) * (S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 4 + bb S T * wordSum (aa P R) (bb S T) 2 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, succ4, zero5, mean100310, mean200210, mean200300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean201111 :
  (wordSum (aa P R) (bb S T) 3 3) (2, 0, 1, 1, 1, 1) = (60 : H) * (R * S * T) + (60 : H) * (R * T * S) + (60 : H) * (S * R * T) + (60 : H) * (S * T * R) + (60 : H) * (T * R * S) + (60 : H) * (T * S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 3 + bb S T * wordSum (aa P R) (bb S T) 3 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, succ4, succ5, mean101111, mean200111, mean201011, mean201101, mean201110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean201201 :
  (wordSum (aa P R) (bb S T) 3 3) (2, 0, 1, 2, 0, 1) = (90 : H) * (R * T) + (90 : H) * (T * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 3 + bb S T * wordSum (aa P R) (bb S T) 3 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, zero4, succ5, mean101201, mean200201, mean201101, mean201200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean201210 :
  (wordSum (aa P R) (bb S T) 3 3) (2, 0, 1, 2, 1, 0) = (90 : H) * (R * S) + (90 : H) * (S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 3 + bb S T * wordSum (aa P R) (bb S T) 3 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, succ4, zero5, mean101210, mean200210, mean201110, mean201200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean201300 :
  (wordSum (aa P R) (bb S T) 3 3) (2, 0, 1, 3, 0, 0) = (60 : H) * (R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 3 + bb S T * wordSum (aa P R) (bb S T) 3 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, zero4, zero5, mean101300, mean200300, mean201200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean210111 :
  (wordSum (aa P R) (bb S T) 3 3) (2, 1, 0, 1, 1, 1) = (60 : H) * (P * S * T) + (60 : H) * (P * T * S) + (60 : H) * (S * P * T) + (60 : H) * (S * T * P) + (60 : H) * (T * P * S) + (60 : H) * (T * S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 3 + bb S T * wordSum (aa P R) (bb S T) 3 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, succ4, succ5, mean110111, mean200111, mean210011, mean210101, mean210110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean210201 :
  (wordSum (aa P R) (bb S T) 3 3) (2, 1, 0, 2, 0, 1) = (90 : H) * (P * T) + (90 : H) * (T * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 3 + bb S T * wordSum (aa P R) (bb S T) 3 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, zero4, succ5, mean110201, mean200201, mean210101, mean210200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean210210 :
  (wordSum (aa P R) (bb S T) 3 3) (2, 1, 0, 2, 1, 0) = (90 : H) * (P * S) + (90 : H) * (S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 3 + bb S T * wordSum (aa P R) (bb S T) 3 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, succ4, zero5, mean110210, mean200210, mean210110, mean210200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean210300 :
  (wordSum (aa P R) (bb S T) 3 3) (2, 1, 0, 3, 0, 0) = (60 : H) * (P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 3 + bb S T * wordSum (aa P R) (bb S T) 3 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, zero4, zero5, mean110300, mean200300, mean210200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean211011 :
  (wordSum (aa P R) (bb S T) 4 2) (2, 1, 1, 0, 1, 1) = (15 : H) * (P * R * S * T) + (15 : H) * (P * R * T * S) + (15 : H) * (P * S * R * T) + (15 : H) * (P * S * T * R) + (15 : H) * (P * T * R * S) + (15 : H) * (P * T * S * R) + (15 : H) * (R * P * S * T) + (15 : H) * (R * P * T * S) + (15 : H) * (R * S * P * T) + (15 : H) * (R * S * T * P) + (15 : H) * (R * T * P * S) + (15 : H) * (R * T * S * P) + (15 : H) * (S * P * R * T) + (15 : H) * (S * P * T * R) + (15 : H) * (S * R * P * T) + (15 : H) * (S * R * T * P) + (15 : H) * (S * T * P * R) + (15 : H) * (S * T * R * P) + (15 : H) * (T * P * R * S) + (15 : H) * (T * P * S * R) + (15 : H) * (T * R * P * S) + (15 : H) * (T * R * S * P) + (15 : H) * (T * S * P * R) + (15 : H) * (T * S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 2 + bb S T * wordSum (aa P R) (bb S T) 4 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, zero3, succ4, succ5, mean111011, mean201011, mean210011, mean211001, mean211010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean211101 :
  (wordSum (aa P R) (bb S T) 4 2) (2, 1, 1, 1, 0, 1) = (60 : H) * (P * R * T) + (60 : H) * (P * T * R) + (60 : H) * (R * P * T) + (60 : H) * (R * T * P) + (60 : H) * (T * P * R) + (60 : H) * (T * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 2 + bb S T * wordSum (aa P R) (bb S T) 4 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, zero4, succ5, mean111101, mean201101, mean210101, mean211001, mean211100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean211110 :
  (wordSum (aa P R) (bb S T) 4 2) (2, 1, 1, 1, 1, 0) = (60 : H) * (P * R * S) + (60 : H) * (P * S * R) + (60 : H) * (R * P * S) + (60 : H) * (R * S * P) + (60 : H) * (S * P * R) + (60 : H) * (S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 2 + bb S T * wordSum (aa P R) (bb S T) 4 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, succ4, zero5, mean111110, mean201110, mean210110, mean211010, mean211100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean211200 :
  (wordSum (aa P R) (bb S T) 4 2) (2, 1, 1, 2, 0, 0) = (90 : H) * (P * R) + (90 : H) * (R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 2 + bb S T * wordSum (aa P R) (bb S T) 4 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, zero4, zero5, mean111200, mean201200, mean210200, mean211100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean300111 :
  (wordSum (aa P R) (bb S T) 3 3) (3, 0, 0, 1, 1, 1) = (60 : H) * (S * T) + (60 : H) * (T * S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 3 + bb S T * wordSum (aa P R) (bb S T) 3 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, succ4, succ5, mean200111, mean300011, mean300101, mean300110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean300201 :
  (wordSum (aa P R) (bb S T) 3 3) (3, 0, 0, 2, 0, 1) = (60 : H) * (T) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 3 + bb S T * wordSum (aa P R) (bb S T) 3 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, zero4, succ5, mean200201, mean300101, mean300200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean300210 :
  (wordSum (aa P R) (bb S T) 3 3) (3, 0, 0, 2, 1, 0) = (60 : H) * (S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 3 + bb S T * wordSum (aa P R) (bb S T) 3 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, succ4, zero5, mean200210, mean300110, mean300200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean300300 :
  (wordSum (aa P R) (bb S T) 3 3) (3, 0, 0, 3, 0, 0) = (20 : H) * 1 := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 3 + bb S T * wordSum (aa P R) (bb S T) 3 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, zero4, zero5, mean200300, mean300200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean301011 :
  (wordSum (aa P R) (bb S T) 4 2) (3, 0, 1, 0, 1, 1) = (20 : H) * (R * S * T) + (20 : H) * (R * T * S) + (20 : H) * (S * R * T) + (20 : H) * (S * T * R) + (20 : H) * (T * R * S) + (20 : H) * (T * S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 2 + bb S T * wordSum (aa P R) (bb S T) 4 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, zero3, succ4, succ5, mean201011, mean300011, mean301001, mean301010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean301101 :
  (wordSum (aa P R) (bb S T) 4 2) (3, 0, 1, 1, 0, 1) = (60 : H) * (R * T) + (60 : H) * (T * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 2 + bb S T * wordSum (aa P R) (bb S T) 4 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, zero4, succ5, mean201101, mean300101, mean301001, mean301100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean301110 :
  (wordSum (aa P R) (bb S T) 4 2) (3, 0, 1, 1, 1, 0) = (60 : H) * (R * S) + (60 : H) * (S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 2 + bb S T * wordSum (aa P R) (bb S T) 4 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, succ4, zero5, mean201110, mean300110, mean301010, mean301100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean301200 :
  (wordSum (aa P R) (bb S T) 4 2) (3, 0, 1, 2, 0, 0) = (60 : H) * (R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 2 + bb S T * wordSum (aa P R) (bb S T) 4 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, zero4, zero5, mean201200, mean300200, mean301100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean310011 :
  (wordSum (aa P R) (bb S T) 4 2) (3, 1, 0, 0, 1, 1) = (20 : H) * (P * S * T) + (20 : H) * (P * T * S) + (20 : H) * (S * P * T) + (20 : H) * (S * T * P) + (20 : H) * (T * P * S) + (20 : H) * (T * S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 2 + bb S T * wordSum (aa P R) (bb S T) 4 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, zero3, succ4, succ5, mean210011, mean300011, mean310001, mean310010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean310101 :
  (wordSum (aa P R) (bb S T) 4 2) (3, 1, 0, 1, 0, 1) = (60 : H) * (P * T) + (60 : H) * (T * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 2 + bb S T * wordSum (aa P R) (bb S T) 4 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, zero4, succ5, mean210101, mean300101, mean310001, mean310100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean310110 :
  (wordSum (aa P R) (bb S T) 4 2) (3, 1, 0, 1, 1, 0) = (60 : H) * (P * S) + (60 : H) * (S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 2 + bb S T * wordSum (aa P R) (bb S T) 4 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, succ4, zero5, mean210110, mean300110, mean310010, mean310100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean310200 :
  (wordSum (aa P R) (bb S T) 4 2) (3, 1, 0, 2, 0, 0) = (60 : H) * (P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 2 + bb S T * wordSum (aa P R) (bb S T) 4 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, zero4, zero5, mean210200, mean300200, mean310100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean311001 :
  (wordSum (aa P R) (bb S T) 5 1) (3, 1, 1, 0, 0, 1) = (20 : H) * (P * R * T) + (20 : H) * (P * T * R) + (20 : H) * (R * P * T) + (20 : H) * (R * T * P) + (20 : H) * (T * P * R) + (20 : H) * (T * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 4 1 + bb S T * wordSum (aa P R) (bb S T) 5 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, zero3, zero4, succ5, mean211001, mean301001, mean310001, mean311000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean311010 :
  (wordSum (aa P R) (bb S T) 5 1) (3, 1, 1, 0, 1, 0) = (20 : H) * (P * R * S) + (20 : H) * (P * S * R) + (20 : H) * (R * P * S) + (20 : H) * (R * S * P) + (20 : H) * (S * P * R) + (20 : H) * (S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 4 1 + bb S T * wordSum (aa P R) (bb S T) 5 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, zero3, succ4, zero5, mean211010, mean301010, mean310010, mean311000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean311100 :
  (wordSum (aa P R) (bb S T) 5 1) (3, 1, 1, 1, 0, 0) = (60 : H) * (P * R) + (60 : H) * (R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 4 1 + bb S T * wordSum (aa P R) (bb S T) 5 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, zero4, zero5, mean211100, mean301100, mean310100, mean311000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean011311 :
  (wordSum (aa P R) (bb S T) 2 5) (0, 1, 1, 3, 1, 1) = (35 : H) * (P * R * S * T) + (35 : H) * (P * R * T * S) + (35 : H) * (P * S * R * T) + (35 : H) * (P * S * T * R) + (35 : H) * (P * T * R * S) + (35 : H) * (P * T * S * R) + (35 : H) * (R * P * S * T) + (35 : H) * (R * P * T * S) + (35 : H) * (R * S * P * T) + (35 : H) * (R * S * T * P) + (35 : H) * (R * T * P * S) + (35 : H) * (R * T * S * P) + (35 : H) * (S * P * R * T) + (35 : H) * (S * P * T * R) + (35 : H) * (S * R * P * T) + (35 : H) * (S * R * T * P) + (35 : H) * (S * T * P * R) + (35 : H) * (S * T * R * P) + (35 : H) * (T * P * R * S) + (35 : H) * (T * P * S * R) + (35 : H) * (T * R * P * S) + (35 : H) * (T * R * S * P) + (35 : H) * (T * S * P * R) + (35 : H) * (T * S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 5 + bb S T * wordSum (aa P R) (bb S T) 2 4) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, succ3, succ4, succ5, mean001311, mean010311, mean011211, mean011301, mean011310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean101311 :
  (wordSum (aa P R) (bb S T) 2 5) (1, 0, 1, 3, 1, 1) = (140 : H) * (R * S * T) + (140 : H) * (R * T * S) + (140 : H) * (S * R * T) + (140 : H) * (S * T * R) + (140 : H) * (T * R * S) + (140 : H) * (T * S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 5 + bb S T * wordSum (aa P R) (bb S T) 2 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, succ4, succ5, mean001311, mean100311, mean101211, mean101301, mean101310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean110311 :
  (wordSum (aa P R) (bb S T) 2 5) (1, 1, 0, 3, 1, 1) = (140 : H) * (P * S * T) + (140 : H) * (P * T * S) + (140 : H) * (S * P * T) + (140 : H) * (S * T * P) + (140 : H) * (T * P * S) + (140 : H) * (T * S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 5 + bb S T * wordSum (aa P R) (bb S T) 2 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, succ4, succ5, mean010311, mean100311, mean110211, mean110301, mean110310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean111211 :
  (wordSum (aa P R) (bb S T) 3 4) (1, 1, 1, 2, 1, 1) = (105 : H) * (P * R * S * T) + (105 : H) * (P * R * T * S) + (105 : H) * (P * S * R * T) + (105 : H) * (P * S * T * R) + (105 : H) * (P * T * R * S) + (105 : H) * (P * T * S * R) + (105 : H) * (R * P * S * T) + (105 : H) * (R * P * T * S) + (105 : H) * (R * S * P * T) + (105 : H) * (R * S * T * P) + (105 : H) * (R * T * P * S) + (105 : H) * (R * T * S * P) + (105 : H) * (S * P * R * T) + (105 : H) * (S * P * T * R) + (105 : H) * (S * R * P * T) + (105 : H) * (S * R * T * P) + (105 : H) * (S * T * P * R) + (105 : H) * (S * T * R * P) + (105 : H) * (T * P * R * S) + (105 : H) * (T * P * S * R) + (105 : H) * (T * R * P * S) + (105 : H) * (T * R * S * P) + (105 : H) * (T * S * P * R) + (105 : H) * (T * S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 4 + bb S T * wordSum (aa P R) (bb S T) 3 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, succ4, succ5, mean011211, mean101211, mean110211, mean111111, mean111201, mean111210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean111301 :
  (wordSum (aa P R) (bb S T) 3 4) (1, 1, 1, 3, 0, 1) = (140 : H) * (P * R * T) + (140 : H) * (P * T * R) + (140 : H) * (R * P * T) + (140 : H) * (R * T * P) + (140 : H) * (T * P * R) + (140 : H) * (T * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 4 + bb S T * wordSum (aa P R) (bb S T) 3 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, zero4, succ5, mean011301, mean101301, mean110301, mean111201, mean111300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean111310 :
  (wordSum (aa P R) (bb S T) 3 4) (1, 1, 1, 3, 1, 0) = (140 : H) * (P * R * S) + (140 : H) * (P * S * R) + (140 : H) * (R * P * S) + (140 : H) * (R * S * P) + (140 : H) * (S * P * R) + (140 : H) * (S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 4 + bb S T * wordSum (aa P R) (bb S T) 3 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, succ4, zero5, mean011310, mean101310, mean110310, mean111210, mean111300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean200311 :
  (wordSum (aa P R) (bb S T) 2 5) (2, 0, 0, 3, 1, 1) = (210 : H) * (S * T) + (210 : H) * (T * S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 1 5 + bb S T * wordSum (aa P R) (bb S T) 2 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, succ4, succ5, mean100311, mean200211, mean200301, mean200310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean201211 :
  (wordSum (aa P R) (bb S T) 3 4) (2, 0, 1, 2, 1, 1) = (210 : H) * (R * S * T) + (210 : H) * (R * T * S) + (210 : H) * (S * R * T) + (210 : H) * (S * T * R) + (210 : H) * (T * R * S) + (210 : H) * (T * S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 4 + bb S T * wordSum (aa P R) (bb S T) 3 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, succ4, succ5, mean101211, mean200211, mean201111, mean201201, mean201210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean201301 :
  (wordSum (aa P R) (bb S T) 3 4) (2, 0, 1, 3, 0, 1) = (210 : H) * (R * T) + (210 : H) * (T * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 4 + bb S T * wordSum (aa P R) (bb S T) 3 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, zero4, succ5, mean101301, mean200301, mean201201, mean201300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean201310 :
  (wordSum (aa P R) (bb S T) 3 4) (2, 0, 1, 3, 1, 0) = (210 : H) * (R * S) + (210 : H) * (S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 4 + bb S T * wordSum (aa P R) (bb S T) 3 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, succ4, zero5, mean101310, mean200310, mean201210, mean201300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean210211 :
  (wordSum (aa P R) (bb S T) 3 4) (2, 1, 0, 2, 1, 1) = (210 : H) * (P * S * T) + (210 : H) * (P * T * S) + (210 : H) * (S * P * T) + (210 : H) * (S * T * P) + (210 : H) * (T * P * S) + (210 : H) * (T * S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 4 + bb S T * wordSum (aa P R) (bb S T) 3 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, succ4, succ5, mean110211, mean200211, mean210111, mean210201, mean210210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean210301 :
  (wordSum (aa P R) (bb S T) 3 4) (2, 1, 0, 3, 0, 1) = (210 : H) * (P * T) + (210 : H) * (T * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 4 + bb S T * wordSum (aa P R) (bb S T) 3 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, zero4, succ5, mean110301, mean200301, mean210201, mean210300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean210310 :
  (wordSum (aa P R) (bb S T) 3 4) (2, 1, 0, 3, 1, 0) = (210 : H) * (P * S) + (210 : H) * (S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 4 + bb S T * wordSum (aa P R) (bb S T) 3 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, succ4, zero5, mean110310, mean200310, mean210210, mean210300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean211111 :
  (wordSum (aa P R) (bb S T) 4 3) (2, 1, 1, 1, 1, 1) = (105 : H) * (P * R * S * T) + (105 : H) * (P * R * T * S) + (105 : H) * (P * S * R * T) + (105 : H) * (P * S * T * R) + (105 : H) * (P * T * R * S) + (105 : H) * (P * T * S * R) + (105 : H) * (R * P * S * T) + (105 : H) * (R * P * T * S) + (105 : H) * (R * S * P * T) + (105 : H) * (R * S * T * P) + (105 : H) * (R * T * P * S) + (105 : H) * (R * T * S * P) + (105 : H) * (S * P * R * T) + (105 : H) * (S * P * T * R) + (105 : H) * (S * R * P * T) + (105 : H) * (S * R * T * P) + (105 : H) * (S * T * P * R) + (105 : H) * (S * T * R * P) + (105 : H) * (T * P * R * S) + (105 : H) * (T * P * S * R) + (105 : H) * (T * R * P * S) + (105 : H) * (T * R * S * P) + (105 : H) * (T * S * P * R) + (105 : H) * (T * S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 3 + bb S T * wordSum (aa P R) (bb S T) 4 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, succ4, succ5, mean111111, mean201111, mean210111, mean211011, mean211101, mean211110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean211201 :
  (wordSum (aa P R) (bb S T) 4 3) (2, 1, 1, 2, 0, 1) = (210 : H) * (P * R * T) + (210 : H) * (P * T * R) + (210 : H) * (R * P * T) + (210 : H) * (R * T * P) + (210 : H) * (T * P * R) + (210 : H) * (T * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 3 + bb S T * wordSum (aa P R) (bb S T) 4 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, zero4, succ5, mean111201, mean201201, mean210201, mean211101, mean211200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean211210 :
  (wordSum (aa P R) (bb S T) 4 3) (2, 1, 1, 2, 1, 0) = (210 : H) * (P * R * S) + (210 : H) * (P * S * R) + (210 : H) * (R * P * S) + (210 : H) * (R * S * P) + (210 : H) * (S * P * R) + (210 : H) * (S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 3 + bb S T * wordSum (aa P R) (bb S T) 4 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, succ4, zero5, mean111210, mean201210, mean210210, mean211110, mean211200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean211300 :
  (wordSum (aa P R) (bb S T) 4 3) (2, 1, 1, 3, 0, 0) = (210 : H) * (P * R) + (210 : H) * (R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 3 + bb S T * wordSum (aa P R) (bb S T) 4 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, zero4, zero5, mean111300, mean201300, mean210300, mean211200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean300211 :
  (wordSum (aa P R) (bb S T) 3 4) (3, 0, 0, 2, 1, 1) = (210 : H) * (S * T) + (210 : H) * (T * S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 4 + bb S T * wordSum (aa P R) (bb S T) 3 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, succ4, succ5, mean200211, mean300111, mean300201, mean300210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean300301 :
  (wordSum (aa P R) (bb S T) 3 4) (3, 0, 0, 3, 0, 1) = (140 : H) * (T) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 4 + bb S T * wordSum (aa P R) (bb S T) 3 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, zero4, succ5, mean200301, mean300201, mean300300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean300310 :
  (wordSum (aa P R) (bb S T) 3 4) (3, 0, 0, 3, 1, 0) = (140 : H) * (S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 4 + bb S T * wordSum (aa P R) (bb S T) 3 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, succ4, zero5, mean200310, mean300210, mean300300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean301111 :
  (wordSum (aa P R) (bb S T) 4 3) (3, 0, 1, 1, 1, 1) = (140 : H) * (R * S * T) + (140 : H) * (R * T * S) + (140 : H) * (S * R * T) + (140 : H) * (S * T * R) + (140 : H) * (T * R * S) + (140 : H) * (T * S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 3 + bb S T * wordSum (aa P R) (bb S T) 4 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, succ4, succ5, mean201111, mean300111, mean301011, mean301101, mean301110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean301201 :
  (wordSum (aa P R) (bb S T) 4 3) (3, 0, 1, 2, 0, 1) = (210 : H) * (R * T) + (210 : H) * (T * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 3 + bb S T * wordSum (aa P R) (bb S T) 4 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, zero4, succ5, mean201201, mean300201, mean301101, mean301200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean301210 :
  (wordSum (aa P R) (bb S T) 4 3) (3, 0, 1, 2, 1, 0) = (210 : H) * (R * S) + (210 : H) * (S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 3 + bb S T * wordSum (aa P R) (bb S T) 4 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, succ4, zero5, mean201210, mean300210, mean301110, mean301200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean301300 :
  (wordSum (aa P R) (bb S T) 4 3) (3, 0, 1, 3, 0, 0) = (140 : H) * (R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 3 + bb S T * wordSum (aa P R) (bb S T) 4 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, zero4, zero5, mean201300, mean300300, mean301200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean310111 :
  (wordSum (aa P R) (bb S T) 4 3) (3, 1, 0, 1, 1, 1) = (140 : H) * (P * S * T) + (140 : H) * (P * T * S) + (140 : H) * (S * P * T) + (140 : H) * (S * T * P) + (140 : H) * (T * P * S) + (140 : H) * (T * S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 3 + bb S T * wordSum (aa P R) (bb S T) 4 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, succ4, succ5, mean210111, mean300111, mean310011, mean310101, mean310110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean310201 :
  (wordSum (aa P R) (bb S T) 4 3) (3, 1, 0, 2, 0, 1) = (210 : H) * (P * T) + (210 : H) * (T * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 3 + bb S T * wordSum (aa P R) (bb S T) 4 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, zero4, succ5, mean210201, mean300201, mean310101, mean310200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean310210 :
  (wordSum (aa P R) (bb S T) 4 3) (3, 1, 0, 2, 1, 0) = (210 : H) * (P * S) + (210 : H) * (S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 3 + bb S T * wordSum (aa P R) (bb S T) 4 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, succ4, zero5, mean210210, mean300210, mean310110, mean310200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean310300 :
  (wordSum (aa P R) (bb S T) 4 3) (3, 1, 0, 3, 0, 0) = (140 : H) * (P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 3 + bb S T * wordSum (aa P R) (bb S T) 4 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, zero4, zero5, mean210300, mean300300, mean310200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean311011 :
  (wordSum (aa P R) (bb S T) 5 2) (3, 1, 1, 0, 1, 1) = (35 : H) * (P * R * S * T) + (35 : H) * (P * R * T * S) + (35 : H) * (P * S * R * T) + (35 : H) * (P * S * T * R) + (35 : H) * (P * T * R * S) + (35 : H) * (P * T * S * R) + (35 : H) * (R * P * S * T) + (35 : H) * (R * P * T * S) + (35 : H) * (R * S * P * T) + (35 : H) * (R * S * T * P) + (35 : H) * (R * T * P * S) + (35 : H) * (R * T * S * P) + (35 : H) * (S * P * R * T) + (35 : H) * (S * P * T * R) + (35 : H) * (S * R * P * T) + (35 : H) * (S * R * T * P) + (35 : H) * (S * T * P * R) + (35 : H) * (S * T * R * P) + (35 : H) * (T * P * R * S) + (35 : H) * (T * P * S * R) + (35 : H) * (T * R * P * S) + (35 : H) * (T * R * S * P) + (35 : H) * (T * S * P * R) + (35 : H) * (T * S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 4 2 + bb S T * wordSum (aa P R) (bb S T) 5 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, zero3, succ4, succ5, mean211011, mean301011, mean310011, mean311001, mean311010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean311101 :
  (wordSum (aa P R) (bb S T) 5 2) (3, 1, 1, 1, 0, 1) = (140 : H) * (P * R * T) + (140 : H) * (P * T * R) + (140 : H) * (R * P * T) + (140 : H) * (R * T * P) + (140 : H) * (T * P * R) + (140 : H) * (T * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 4 2 + bb S T * wordSum (aa P R) (bb S T) 5 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, zero4, succ5, mean211101, mean301101, mean310101, mean311001, mean311100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean311110 :
  (wordSum (aa P R) (bb S T) 5 2) (3, 1, 1, 1, 1, 0) = (140 : H) * (P * R * S) + (140 : H) * (P * S * R) + (140 : H) * (R * P * S) + (140 : H) * (R * S * P) + (140 : H) * (S * P * R) + (140 : H) * (S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 4 2 + bb S T * wordSum (aa P R) (bb S T) 5 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, succ4, zero5, mean211110, mean301110, mean310110, mean311010, mean311100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean311200 :
  (wordSum (aa P R) (bb S T) 5 2) (3, 1, 1, 2, 0, 0) = (210 : H) * (P * R) + (210 : H) * (R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 4 2 + bb S T * wordSum (aa P R) (bb S T) 5 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, zero4, zero5, mean211200, mean301200, mean310200, mean311100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean111311 :
  (wordSum (aa P R) (bb S T) 3 5) (1, 1, 1, 3, 1, 1) = (280 : H) * (P * R * S * T) + (280 : H) * (P * R * T * S) + (280 : H) * (P * S * R * T) + (280 : H) * (P * S * T * R) + (280 : H) * (P * T * R * S) + (280 : H) * (P * T * S * R) + (280 : H) * (R * P * S * T) + (280 : H) * (R * P * T * S) + (280 : H) * (R * S * P * T) + (280 : H) * (R * S * T * P) + (280 : H) * (R * T * P * S) + (280 : H) * (R * T * S * P) + (280 : H) * (S * P * R * T) + (280 : H) * (S * P * T * R) + (280 : H) * (S * R * P * T) + (280 : H) * (S * R * T * P) + (280 : H) * (S * T * P * R) + (280 : H) * (S * T * R * P) + (280 : H) * (T * P * R * S) + (280 : H) * (T * P * S * R) + (280 : H) * (T * R * P * S) + (280 : H) * (T * R * S * P) + (280 : H) * (T * S * P * R) + (280 : H) * (T * S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 5 + bb S T * wordSum (aa P R) (bb S T) 3 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, succ4, succ5, mean011311, mean101311, mean110311, mean111211, mean111301, mean111310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean201311 :
  (wordSum (aa P R) (bb S T) 3 5) (2, 0, 1, 3, 1, 1) = (560 : H) * (R * S * T) + (560 : H) * (R * T * S) + (560 : H) * (S * R * T) + (560 : H) * (S * T * R) + (560 : H) * (T * R * S) + (560 : H) * (T * S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 5 + bb S T * wordSum (aa P R) (bb S T) 3 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, succ4, succ5, mean101311, mean200311, mean201211, mean201301, mean201310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean210311 :
  (wordSum (aa P R) (bb S T) 3 5) (2, 1, 0, 3, 1, 1) = (560 : H) * (P * S * T) + (560 : H) * (P * T * S) + (560 : H) * (S * P * T) + (560 : H) * (S * T * P) + (560 : H) * (T * P * S) + (560 : H) * (T * S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 5 + bb S T * wordSum (aa P R) (bb S T) 3 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, succ4, succ5, mean110311, mean200311, mean210211, mean210301, mean210310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean211211 :
  (wordSum (aa P R) (bb S T) 4 4) (2, 1, 1, 2, 1, 1) = (420 : H) * (P * R * S * T) + (420 : H) * (P * R * T * S) + (420 : H) * (P * S * R * T) + (420 : H) * (P * S * T * R) + (420 : H) * (P * T * R * S) + (420 : H) * (P * T * S * R) + (420 : H) * (R * P * S * T) + (420 : H) * (R * P * T * S) + (420 : H) * (R * S * P * T) + (420 : H) * (R * S * T * P) + (420 : H) * (R * T * P * S) + (420 : H) * (R * T * S * P) + (420 : H) * (S * P * R * T) + (420 : H) * (S * P * T * R) + (420 : H) * (S * R * P * T) + (420 : H) * (S * R * T * P) + (420 : H) * (S * T * P * R) + (420 : H) * (S * T * R * P) + (420 : H) * (T * P * R * S) + (420 : H) * (T * P * S * R) + (420 : H) * (T * R * P * S) + (420 : H) * (T * R * S * P) + (420 : H) * (T * S * P * R) + (420 : H) * (T * S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 4 + bb S T * wordSum (aa P R) (bb S T) 4 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, succ4, succ5, mean111211, mean201211, mean210211, mean211111, mean211201, mean211210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean211301 :
  (wordSum (aa P R) (bb S T) 4 4) (2, 1, 1, 3, 0, 1) = (560 : H) * (P * R * T) + (560 : H) * (P * T * R) + (560 : H) * (R * P * T) + (560 : H) * (R * T * P) + (560 : H) * (T * P * R) + (560 : H) * (T * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 4 + bb S T * wordSum (aa P R) (bb S T) 4 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, zero4, succ5, mean111301, mean201301, mean210301, mean211201, mean211300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean211310 :
  (wordSum (aa P R) (bb S T) 4 4) (2, 1, 1, 3, 1, 0) = (560 : H) * (P * R * S) + (560 : H) * (P * S * R) + (560 : H) * (R * P * S) + (560 : H) * (R * S * P) + (560 : H) * (S * P * R) + (560 : H) * (S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 4 + bb S T * wordSum (aa P R) (bb S T) 4 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, succ4, zero5, mean111310, mean201310, mean210310, mean211210, mean211300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean300311 :
  (wordSum (aa P R) (bb S T) 3 5) (3, 0, 0, 3, 1, 1) = (560 : H) * (S * T) + (560 : H) * (T * S) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 2 5 + bb S T * wordSum (aa P R) (bb S T) 3 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, succ3, succ4, succ5, mean200311, mean300211, mean300301, mean300310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean301211 :
  (wordSum (aa P R) (bb S T) 4 4) (3, 0, 1, 2, 1, 1) = (560 : H) * (R * S * T) + (560 : H) * (R * T * S) + (560 : H) * (S * R * T) + (560 : H) * (S * T * R) + (560 : H) * (T * R * S) + (560 : H) * (T * S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 4 + bb S T * wordSum (aa P R) (bb S T) 4 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, succ4, succ5, mean201211, mean300211, mean301111, mean301201, mean301210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean301301 :
  (wordSum (aa P R) (bb S T) 4 4) (3, 0, 1, 3, 0, 1) = (560 : H) * (R * T) + (560 : H) * (T * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 4 + bb S T * wordSum (aa P R) (bb S T) 4 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, zero4, succ5, mean201301, mean300301, mean301201, mean301300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean301310 :
  (wordSum (aa P R) (bb S T) 4 4) (3, 0, 1, 3, 1, 0) = (560 : H) * (R * S) + (560 : H) * (S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 4 + bb S T * wordSum (aa P R) (bb S T) 4 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, succ4, zero5, mean201310, mean300310, mean301210, mean301300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean310211 :
  (wordSum (aa P R) (bb S T) 4 4) (3, 1, 0, 2, 1, 1) = (560 : H) * (P * S * T) + (560 : H) * (P * T * S) + (560 : H) * (S * P * T) + (560 : H) * (S * T * P) + (560 : H) * (T * P * S) + (560 : H) * (T * S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 4 + bb S T * wordSum (aa P R) (bb S T) 4 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, succ4, succ5, mean210211, mean300211, mean310111, mean310201, mean310210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean310301 :
  (wordSum (aa P R) (bb S T) 4 4) (3, 1, 0, 3, 0, 1) = (560 : H) * (P * T) + (560 : H) * (T * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 4 + bb S T * wordSum (aa P R) (bb S T) 4 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, zero4, succ5, mean210301, mean300301, mean310201, mean310300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean310310 :
  (wordSum (aa P R) (bb S T) 4 4) (3, 1, 0, 3, 1, 0) = (560 : H) * (P * S) + (560 : H) * (S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 4 + bb S T * wordSum (aa P R) (bb S T) 4 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, succ4, zero5, mean210310, mean300310, mean310210, mean310300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean311111 :
  (wordSum (aa P R) (bb S T) 5 3) (3, 1, 1, 1, 1, 1) = (280 : H) * (P * R * S * T) + (280 : H) * (P * R * T * S) + (280 : H) * (P * S * R * T) + (280 : H) * (P * S * T * R) + (280 : H) * (P * T * R * S) + (280 : H) * (P * T * S * R) + (280 : H) * (R * P * S * T) + (280 : H) * (R * P * T * S) + (280 : H) * (R * S * P * T) + (280 : H) * (R * S * T * P) + (280 : H) * (R * T * P * S) + (280 : H) * (R * T * S * P) + (280 : H) * (S * P * R * T) + (280 : H) * (S * P * T * R) + (280 : H) * (S * R * P * T) + (280 : H) * (S * R * T * P) + (280 : H) * (S * T * P * R) + (280 : H) * (S * T * R * P) + (280 : H) * (T * P * R * S) + (280 : H) * (T * P * S * R) + (280 : H) * (T * R * P * S) + (280 : H) * (T * R * S * P) + (280 : H) * (T * S * P * R) + (280 : H) * (T * S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 4 3 + bb S T * wordSum (aa P R) (bb S T) 5 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, succ4, succ5, mean211111, mean301111, mean310111, mean311011, mean311101, mean311110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean311201 :
  (wordSum (aa P R) (bb S T) 5 3) (3, 1, 1, 2, 0, 1) = (560 : H) * (P * R * T) + (560 : H) * (P * T * R) + (560 : H) * (R * P * T) + (560 : H) * (R * T * P) + (560 : H) * (T * P * R) + (560 : H) * (T * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 4 3 + bb S T * wordSum (aa P R) (bb S T) 5 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, zero4, succ5, mean211201, mean301201, mean310201, mean311101, mean311200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean311210 :
  (wordSum (aa P R) (bb S T) 5 3) (3, 1, 1, 2, 1, 0) = (560 : H) * (P * R * S) + (560 : H) * (P * S * R) + (560 : H) * (R * P * S) + (560 : H) * (R * S * P) + (560 : H) * (S * P * R) + (560 : H) * (S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 4 3 + bb S T * wordSum (aa P R) (bb S T) 5 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, succ4, zero5, mean211210, mean301210, mean310210, mean311110, mean311200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean311300 :
  (wordSum (aa P R) (bb S T) 5 3) (3, 1, 1, 3, 0, 0) = (560 : H) * (P * R) + (560 : H) * (R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 4 3 + bb S T * wordSum (aa P R) (bb S T) 5 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, zero4, zero5, mean211300, mean301300, mean310300, mean311200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean211311 :
  (wordSum (aa P R) (bb S T) 4 5) (2, 1, 1, 3, 1, 1) = (1260 : H) * (P * R * S * T) + (1260 : H) * (P * R * T * S) + (1260 : H) * (P * S * R * T) + (1260 : H) * (P * S * T * R) + (1260 : H) * (P * T * R * S) + (1260 : H) * (P * T * S * R) + (1260 : H) * (R * P * S * T) + (1260 : H) * (R * P * T * S) + (1260 : H) * (R * S * P * T) + (1260 : H) * (R * S * T * P) + (1260 : H) * (R * T * P * S) + (1260 : H) * (R * T * S * P) + (1260 : H) * (S * P * R * T) + (1260 : H) * (S * P * T * R) + (1260 : H) * (S * R * P * T) + (1260 : H) * (S * R * T * P) + (1260 : H) * (S * T * P * R) + (1260 : H) * (S * T * R * P) + (1260 : H) * (T * P * R * S) + (1260 : H) * (T * P * S * R) + (1260 : H) * (T * R * P * S) + (1260 : H) * (T * R * S * P) + (1260 : H) * (T * S * P * R) + (1260 : H) * (T * S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 5 + bb S T * wordSum (aa P R) (bb S T) 4 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, succ4, succ5, mean111311, mean201311, mean210311, mean211211, mean211301, mean211310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean301311 :
  (wordSum (aa P R) (bb S T) 4 5) (3, 0, 1, 3, 1, 1) = (1680 : H) * (R * S * T) + (1680 : H) * (R * T * S) + (1680 : H) * (S * R * T) + (1680 : H) * (S * T * R) + (1680 : H) * (T * R * S) + (1680 : H) * (T * S * R) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 5 + bb S T * wordSum (aa P R) (bb S T) 4 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, succ3, succ4, succ5, mean201311, mean300311, mean301211, mean301301, mean301310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean310311 :
  (wordSum (aa P R) (bb S T) 4 5) (3, 1, 0, 3, 1, 1) = (1680 : H) * (P * S * T) + (1680 : H) * (P * T * S) + (1680 : H) * (S * P * T) + (1680 : H) * (S * T * P) + (1680 : H) * (T * P * S) + (1680 : H) * (T * S * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 3 5 + bb S T * wordSum (aa P R) (bb S T) 4 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, succ3, succ4, succ5, mean210311, mean300311, mean310211, mean310301, mean310310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean311211 :
  (wordSum (aa P R) (bb S T) 5 4) (3, 1, 1, 2, 1, 1) = (1260 : H) * (P * R * S * T) + (1260 : H) * (P * R * T * S) + (1260 : H) * (P * S * R * T) + (1260 : H) * (P * S * T * R) + (1260 : H) * (P * T * R * S) + (1260 : H) * (P * T * S * R) + (1260 : H) * (R * P * S * T) + (1260 : H) * (R * P * T * S) + (1260 : H) * (R * S * P * T) + (1260 : H) * (R * S * T * P) + (1260 : H) * (R * T * P * S) + (1260 : H) * (R * T * S * P) + (1260 : H) * (S * P * R * T) + (1260 : H) * (S * P * T * R) + (1260 : H) * (S * R * P * T) + (1260 : H) * (S * R * T * P) + (1260 : H) * (S * T * P * R) + (1260 : H) * (S * T * R * P) + (1260 : H) * (T * P * R * S) + (1260 : H) * (T * P * S * R) + (1260 : H) * (T * R * P * S) + (1260 : H) * (T * R * S * P) + (1260 : H) * (T * S * P * R) + (1260 : H) * (T * S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 4 4 + bb S T * wordSum (aa P R) (bb S T) 5 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, succ4, succ5, mean211211, mean301211, mean310211, mean311111, mean311201, mean311210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean311301 :
  (wordSum (aa P R) (bb S T) 5 4) (3, 1, 1, 3, 0, 1) = (1680 : H) * (P * R * T) + (1680 : H) * (P * T * R) + (1680 : H) * (R * P * T) + (1680 : H) * (R * T * P) + (1680 : H) * (T * P * R) + (1680 : H) * (T * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 4 4 + bb S T * wordSum (aa P R) (bb S T) 5 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, zero4, succ5, mean211301, mean301301, mean310301, mean311201, mean311300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma mean311310 :
  (wordSum (aa P R) (bb S T) 5 4) (3, 1, 1, 3, 1, 0) = (1680 : H) * (P * R * S) + (1680 : H) * (P * S * R) + (1680 : H) * (R * P * S) + (1680 : H) * (R * S * P) + (1680 : H) * (S * P * R) + (1680 : H) * (S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 4 4 + bb S T * wordSum (aa P R) (bb S T) 5 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, succ4, zero5, mean211310, mean301310, mean310310, mean311210, mean311300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
theorem mean311311 :
  (wordSum (aa P R) (bb S T) 5 5) (3, 1, 1, 3, 1, 1) = (4200 : H) * (P * R * S * T) + (4200 : H) * (P * R * T * S) + (4200 : H) * (P * S * R * T) + (4200 : H) * (P * S * T * R) + (4200 : H) * (P * T * R * S) + (4200 : H) * (P * T * S * R) + (4200 : H) * (R * P * S * T) + (4200 : H) * (R * P * T * S) + (4200 : H) * (R * S * P * T) + (4200 : H) * (R * S * T * P) + (4200 : H) * (R * T * P * S) + (4200 : H) * (R * T * S * P) + (4200 : H) * (S * P * R * T) + (4200 : H) * (S * P * T * R) + (4200 : H) * (S * R * P * T) + (4200 : H) * (S * R * T * P) + (4200 : H) * (S * T * P * R) + (4200 : H) * (S * T * R * P) + (4200 : H) * (T * P * R * S) + (4200 : H) * (T * P * S * R) + (4200 : H) * (T * R * P * S) + (4200 : H) * (T * R * S * P) + (4200 : H) * (T * S * P * R) + (4200 : H) * (T * S * R * P) := by
  rw [wordSum]
  change (aa P R * wordSum (aa P R) (bb S T) 4 5 + bb S T * wordSum (aa P R) (bb S T) 5 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, succ3, succ4, succ5, mean211311, mean301311, mean310311, mean311211, mean311301, mean311310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
end
end BMV55.Mixed

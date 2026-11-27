import ZYWThresholdSeries
namespace BMV55.Mixed
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000
variable {H : Type*} [Ring H] (P R S T : H)
private lemma alt000000 :
  (alt (aa P R) (bb S T) 0) (0, 0, 0, 0, 0, 0) = 1 := by
  simp only [alt,wordSum,pow_zero]
  change (AddMonoidAlgebra.single (0 : E) (1 : H)) (0 : E) = 1
  simp [AddMonoidAlgebra.single]
private lemma alt000001 :
  (alt (aa P R) (bb S T) 1) (0, 0, 0, 0, 0, 1) = (T) := by
  change (bb S T * alt (aa P R) (bb S T) 0) _ = _
  simp only [spreadA, spreadB, apply_add, zero3, zero4, succ5, alt000000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt000010 :
  (alt (aa P R) (bb S T) 1) (0, 0, 0, 0, 1, 0) = (S) := by
  change (bb S T * alt (aa P R) (bb S T) 0) _ = _
  simp only [spreadA, spreadB, apply_add, zero3, succ4, zero5, alt000000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt000100 :
  (alt (aa P R) (bb S T) 1) (0, 0, 0, 1, 0, 0) = 1 := by
  change (bb S T * alt (aa P R) (bb S T) 0) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, zero5, alt000000, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt001001 :
  (alt (aa P R) (bb S T) 2) (0, 0, 1, 0, 0, 1) = (R * T) := by
  change (aa P R * alt (aa P R) (bb S T) 1) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, alt000001, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt001010 :
  (alt (aa P R) (bb S T) 2) (0, 0, 1, 0, 1, 0) = (R * S) := by
  change (aa P R * alt (aa P R) (bb S T) 1) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, alt000010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt001100 :
  (alt (aa P R) (bb S T) 2) (0, 0, 1, 1, 0, 0) = (R) := by
  change (aa P R * alt (aa P R) (bb S T) 1) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, zero1, succ2, alt000100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt010001 :
  (alt (aa P R) (bb S T) 2) (0, 1, 0, 0, 0, 1) = (P * T) := by
  change (aa P R * alt (aa P R) (bb S T) 1) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, alt000001, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt010010 :
  (alt (aa P R) (bb S T) 2) (0, 1, 0, 0, 1, 0) = (P * S) := by
  change (aa P R * alt (aa P R) (bb S T) 1) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, alt000010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt010100 :
  (alt (aa P R) (bb S T) 2) (0, 1, 0, 1, 0, 0) = (P) := by
  change (aa P R * alt (aa P R) (bb S T) 1) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, zero2, alt000100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt100001 :
  (alt (aa P R) (bb S T) 2) (1, 0, 0, 0, 0, 1) = (T) := by
  change (aa P R * alt (aa P R) (bb S T) 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, alt000001, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt100010 :
  (alt (aa P R) (bb S T) 2) (1, 0, 0, 0, 1, 0) = (S) := by
  change (aa P R * alt (aa P R) (bb S T) 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, alt000010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt100100 :
  (alt (aa P R) (bb S T) 2) (1, 0, 0, 1, 0, 0) = 1 := by
  change (aa P R * alt (aa P R) (bb S T) 1) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, alt000100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt001011 :
  (alt (aa P R) (bb S T) 3) (0, 0, 1, 0, 1, 1) = (S * R * T) + (T * R * S) := by
  change (bb S T * alt (aa P R) (bb S T) 2) _ = _
  simp only [spreadA, spreadB, apply_add, zero3, succ4, succ5, alt001001, alt001010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt001101 :
  (alt (aa P R) (bb S T) 3) (0, 0, 1, 1, 0, 1) = (R * T) + (T * R) := by
  change (bb S T * alt (aa P R) (bb S T) 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, succ5, alt001001, alt001100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt001110 :
  (alt (aa P R) (bb S T) 3) (0, 0, 1, 1, 1, 0) = (R * S) + (S * R) := by
  change (bb S T * alt (aa P R) (bb S T) 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, zero5, alt001010, alt001100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt001200 :
  (alt (aa P R) (bb S T) 3) (0, 0, 1, 2, 0, 0) = (R) := by
  change (bb S T * alt (aa P R) (bb S T) 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, zero5, alt001100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt010011 :
  (alt (aa P R) (bb S T) 3) (0, 1, 0, 0, 1, 1) = (S * P * T) + (T * P * S) := by
  change (bb S T * alt (aa P R) (bb S T) 2) _ = _
  simp only [spreadA, spreadB, apply_add, zero3, succ4, succ5, alt010001, alt010010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt010101 :
  (alt (aa P R) (bb S T) 3) (0, 1, 0, 1, 0, 1) = (P * T) + (T * P) := by
  change (bb S T * alt (aa P R) (bb S T) 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, succ5, alt010001, alt010100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt010110 :
  (alt (aa P R) (bb S T) 3) (0, 1, 0, 1, 1, 0) = (P * S) + (S * P) := by
  change (bb S T * alt (aa P R) (bb S T) 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, zero5, alt010010, alt010100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt010200 :
  (alt (aa P R) (bb S T) 3) (0, 1, 0, 2, 0, 0) = (P) := by
  change (bb S T * alt (aa P R) (bb S T) 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, zero5, alt010100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt100011 :
  (alt (aa P R) (bb S T) 3) (1, 0, 0, 0, 1, 1) = (S * T) + (T * S) := by
  change (bb S T * alt (aa P R) (bb S T) 2) _ = _
  simp only [spreadA, spreadB, apply_add, zero3, succ4, succ5, alt100001, alt100010, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt100101 :
  (alt (aa P R) (bb S T) 3) (1, 0, 0, 1, 0, 1) = (2 : H) * (T) := by
  change (bb S T * alt (aa P R) (bb S T) 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, succ5, alt100001, alt100100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt100110 :
  (alt (aa P R) (bb S T) 3) (1, 0, 0, 1, 1, 0) = (2 : H) * (S) := by
  change (bb S T * alt (aa P R) (bb S T) 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, zero5, alt100010, alt100100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt100200 :
  (alt (aa P R) (bb S T) 3) (1, 0, 0, 2, 0, 0) = 1 := by
  change (bb S T * alt (aa P R) (bb S T) 2) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, zero5, alt100100, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt011011 :
  (alt (aa P R) (bb S T) 4) (0, 1, 1, 0, 1, 1) = (P * S * R * T) + (P * T * R * S) + (R * S * P * T) + (R * T * P * S) := by
  change (aa P R * alt (aa P R) (bb S T) 3) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, alt001011, alt010011, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt011101 :
  (alt (aa P R) (bb S T) 4) (0, 1, 1, 1, 0, 1) = (P * R * T) + (P * T * R) + (R * P * T) + (R * T * P) := by
  change (aa P R * alt (aa P R) (bb S T) 3) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, alt001101, alt010101, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt011110 :
  (alt (aa P R) (bb S T) 4) (0, 1, 1, 1, 1, 0) = (P * R * S) + (P * S * R) + (R * P * S) + (R * S * P) := by
  change (aa P R * alt (aa P R) (bb S T) 3) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, alt001110, alt010110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt011200 :
  (alt (aa P R) (bb S T) 4) (0, 1, 1, 2, 0, 0) = (P * R) + (R * P) := by
  change (aa P R * alt (aa P R) (bb S T) 3) _ = _
  simp only [spreadA, spreadB, apply_add, zero0, succ1, succ2, alt001200, alt010200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt101011 :
  (alt (aa P R) (bb S T) 4) (1, 0, 1, 0, 1, 1) = (R * S * T) + (R * T * S) + (S * R * T) + (T * R * S) := by
  change (aa P R * alt (aa P R) (bb S T) 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, alt001011, alt100011, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt101101 :
  (alt (aa P R) (bb S T) 4) (1, 0, 1, 1, 0, 1) = (3 : H) * (R * T) + (T * R) := by
  change (aa P R * alt (aa P R) (bb S T) 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, alt001101, alt100101, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt101110 :
  (alt (aa P R) (bb S T) 4) (1, 0, 1, 1, 1, 0) = (3 : H) * (R * S) + (S * R) := by
  change (aa P R * alt (aa P R) (bb S T) 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, alt001110, alt100110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt101200 :
  (alt (aa P R) (bb S T) 4) (1, 0, 1, 2, 0, 0) = (2 : H) * (R) := by
  change (aa P R * alt (aa P R) (bb S T) 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, alt001200, alt100200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt110011 :
  (alt (aa P R) (bb S T) 4) (1, 1, 0, 0, 1, 1) = (P * S * T) + (P * T * S) + (S * P * T) + (T * P * S) := by
  change (aa P R * alt (aa P R) (bb S T) 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, alt010011, alt100011, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt110101 :
  (alt (aa P R) (bb S T) 4) (1, 1, 0, 1, 0, 1) = (3 : H) * (P * T) + (T * P) := by
  change (aa P R * alt (aa P R) (bb S T) 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, alt010101, alt100101, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt110110 :
  (alt (aa P R) (bb S T) 4) (1, 1, 0, 1, 1, 0) = (3 : H) * (P * S) + (S * P) := by
  change (aa P R * alt (aa P R) (bb S T) 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, alt010110, alt100110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt110200 :
  (alt (aa P R) (bb S T) 4) (1, 1, 0, 2, 0, 0) = (2 : H) * (P) := by
  change (aa P R * alt (aa P R) (bb S T) 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, alt010200, alt100200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt200011 :
  (alt (aa P R) (bb S T) 4) (2, 0, 0, 0, 1, 1) = (S * T) + (T * S) := by
  change (aa P R * alt (aa P R) (bb S T) 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, alt100011, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt200101 :
  (alt (aa P R) (bb S T) 4) (2, 0, 0, 1, 0, 1) = (2 : H) * (T) := by
  change (aa P R * alt (aa P R) (bb S T) 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, alt100101, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt200110 :
  (alt (aa P R) (bb S T) 4) (2, 0, 0, 1, 1, 0) = (2 : H) * (S) := by
  change (aa P R * alt (aa P R) (bb S T) 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, alt100110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt200200 :
  (alt (aa P R) (bb S T) 4) (2, 0, 0, 2, 0, 0) = 1 := by
  change (aa P R * alt (aa P R) (bb S T) 3) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, alt100200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt011111 :
  (alt (aa P R) (bb S T) 5) (0, 1, 1, 1, 1, 1) = (P * S * R * T) + (P * T * R * S) + (R * S * P * T) + (R * T * P * S) + (S * P * R * T) + (S * P * T * R) + (S * R * P * T) + (S * R * T * P) + (T * P * R * S) + (T * P * S * R) + (T * R * P * S) + (T * R * S * P) := by
  change (bb S T * alt (aa P R) (bb S T) 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, succ5, alt011011, alt011101, alt011110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt011201 :
  (alt (aa P R) (bb S T) 5) (0, 1, 1, 2, 0, 1) = (P * R * T) + (P * T * R) + (R * P * T) + (R * T * P) + (T * P * R) + (T * R * P) := by
  change (bb S T * alt (aa P R) (bb S T) 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, succ5, alt011101, alt011200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt011210 :
  (alt (aa P R) (bb S T) 5) (0, 1, 1, 2, 1, 0) = (P * R * S) + (P * S * R) + (R * P * S) + (R * S * P) + (S * P * R) + (S * R * P) := by
  change (bb S T * alt (aa P R) (bb S T) 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, zero5, alt011110, alt011200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt011300 :
  (alt (aa P R) (bb S T) 5) (0, 1, 1, 3, 0, 0) = (P * R) + (R * P) := by
  change (bb S T * alt (aa P R) (bb S T) 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, zero5, alt011200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt101111 :
  (alt (aa P R) (bb S T) 5) (1, 0, 1, 1, 1, 1) = (R * S * T) + (R * T * S) + (4 : H) * (S * R * T) + (S * T * R) + (4 : H) * (T * R * S) + (T * S * R) := by
  change (bb S T * alt (aa P R) (bb S T) 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, succ5, alt101011, alt101101, alt101110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt101201 :
  (alt (aa P R) (bb S T) 5) (1, 0, 1, 2, 0, 1) = (3 : H) * (R * T) + (3 : H) * (T * R) := by
  change (bb S T * alt (aa P R) (bb S T) 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, succ5, alt101101, alt101200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt101210 :
  (alt (aa P R) (bb S T) 5) (1, 0, 1, 2, 1, 0) = (3 : H) * (R * S) + (3 : H) * (S * R) := by
  change (bb S T * alt (aa P R) (bb S T) 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, zero5, alt101110, alt101200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt101300 :
  (alt (aa P R) (bb S T) 5) (1, 0, 1, 3, 0, 0) = (2 : H) * (R) := by
  change (bb S T * alt (aa P R) (bb S T) 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, zero5, alt101200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt110111 :
  (alt (aa P R) (bb S T) 5) (1, 1, 0, 1, 1, 1) = (P * S * T) + (P * T * S) + (4 : H) * (S * P * T) + (S * T * P) + (4 : H) * (T * P * S) + (T * S * P) := by
  change (bb S T * alt (aa P R) (bb S T) 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, succ5, alt110011, alt110101, alt110110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt110201 :
  (alt (aa P R) (bb S T) 5) (1, 1, 0, 2, 0, 1) = (3 : H) * (P * T) + (3 : H) * (T * P) := by
  change (bb S T * alt (aa P R) (bb S T) 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, succ5, alt110101, alt110200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt110210 :
  (alt (aa P R) (bb S T) 5) (1, 1, 0, 2, 1, 0) = (3 : H) * (P * S) + (3 : H) * (S * P) := by
  change (bb S T * alt (aa P R) (bb S T) 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, zero5, alt110110, alt110200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt110300 :
  (alt (aa P R) (bb S T) 5) (1, 1, 0, 3, 0, 0) = (2 : H) * (P) := by
  change (bb S T * alt (aa P R) (bb S T) 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, zero5, alt110200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt200111 :
  (alt (aa P R) (bb S T) 5) (2, 0, 0, 1, 1, 1) = (3 : H) * (S * T) + (3 : H) * (T * S) := by
  change (bb S T * alt (aa P R) (bb S T) 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, succ5, alt200011, alt200101, alt200110, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt200201 :
  (alt (aa P R) (bb S T) 5) (2, 0, 0, 2, 0, 1) = (3 : H) * (T) := by
  change (bb S T * alt (aa P R) (bb S T) 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, succ5, alt200101, alt200200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt200210 :
  (alt (aa P R) (bb S T) 5) (2, 0, 0, 2, 1, 0) = (3 : H) * (S) := by
  change (bb S T * alt (aa P R) (bb S T) 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, zero5, alt200110, alt200200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt200300 :
  (alt (aa P R) (bb S T) 5) (2, 0, 0, 3, 0, 0) = 1 := by
  change (bb S T * alt (aa P R) (bb S T) 4) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, zero5, alt200200, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt111111 :
  (alt (aa P R) (bb S T) 6) (1, 1, 1, 1, 1, 1) = (P * R * S * T) + (P * R * T * S) + (5 : H) * (P * S * R * T) + (P * S * T * R) + (5 : H) * (P * T * R * S) + (P * T * S * R) + (R * P * S * T) + (R * P * T * S) + (5 : H) * (R * S * P * T) + (R * S * T * P) + (5 : H) * (R * T * P * S) + (R * T * S * P) + (S * P * R * T) + (S * P * T * R) + (S * R * P * T) + (S * R * T * P) + (T * P * R * S) + (T * P * S * R) + (T * R * P * S) + (T * R * S * P) := by
  change (aa P R * alt (aa P R) (bb S T) 5) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, alt011111, alt101111, alt110111, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt111201 :
  (alt (aa P R) (bb S T) 6) (1, 1, 1, 2, 0, 1) = (4 : H) * (P * R * T) + (4 : H) * (P * T * R) + (4 : H) * (R * P * T) + (4 : H) * (R * T * P) + (T * P * R) + (T * R * P) := by
  change (aa P R * alt (aa P R) (bb S T) 5) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, alt011201, alt101201, alt110201, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt111210 :
  (alt (aa P R) (bb S T) 6) (1, 1, 1, 2, 1, 0) = (4 : H) * (P * R * S) + (4 : H) * (P * S * R) + (4 : H) * (R * P * S) + (4 : H) * (R * S * P) + (S * P * R) + (S * R * P) := by
  change (aa P R * alt (aa P R) (bb S T) 5) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, alt011210, alt101210, alt110210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt111300 :
  (alt (aa P R) (bb S T) 6) (1, 1, 1, 3, 0, 0) = (3 : H) * (P * R) + (3 : H) * (R * P) := by
  change (aa P R * alt (aa P R) (bb S T) 5) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, alt011300, alt101300, alt110300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt201111 :
  (alt (aa P R) (bb S T) 6) (2, 0, 1, 1, 1, 1) = (4 : H) * (R * S * T) + (4 : H) * (R * T * S) + (4 : H) * (S * R * T) + (S * T * R) + (4 : H) * (T * R * S) + (T * S * R) := by
  change (aa P R * alt (aa P R) (bb S T) 5) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, alt101111, alt200111, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt201201 :
  (alt (aa P R) (bb S T) 6) (2, 0, 1, 2, 0, 1) = (6 : H) * (R * T) + (3 : H) * (T * R) := by
  change (aa P R * alt (aa P R) (bb S T) 5) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, alt101201, alt200201, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt201210 :
  (alt (aa P R) (bb S T) 6) (2, 0, 1, 2, 1, 0) = (6 : H) * (R * S) + (3 : H) * (S * R) := by
  change (aa P R * alt (aa P R) (bb S T) 5) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, alt101210, alt200210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt201300 :
  (alt (aa P R) (bb S T) 6) (2, 0, 1, 3, 0, 0) = (3 : H) * (R) := by
  change (aa P R * alt (aa P R) (bb S T) 5) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, alt101300, alt200300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt210111 :
  (alt (aa P R) (bb S T) 6) (2, 1, 0, 1, 1, 1) = (4 : H) * (P * S * T) + (4 : H) * (P * T * S) + (4 : H) * (S * P * T) + (S * T * P) + (4 : H) * (T * P * S) + (T * S * P) := by
  change (aa P R * alt (aa P R) (bb S T) 5) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, alt110111, alt200111, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt210201 :
  (alt (aa P R) (bb S T) 6) (2, 1, 0, 2, 0, 1) = (6 : H) * (P * T) + (3 : H) * (T * P) := by
  change (aa P R * alt (aa P R) (bb S T) 5) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, alt110201, alt200201, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt210210 :
  (alt (aa P R) (bb S T) 6) (2, 1, 0, 2, 1, 0) = (6 : H) * (P * S) + (3 : H) * (S * P) := by
  change (aa P R * alt (aa P R) (bb S T) 5) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, alt110210, alt200210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt210300 :
  (alt (aa P R) (bb S T) 6) (2, 1, 0, 3, 0, 0) = (3 : H) * (P) := by
  change (aa P R * alt (aa P R) (bb S T) 5) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, alt110300, alt200300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt300111 :
  (alt (aa P R) (bb S T) 6) (3, 0, 0, 1, 1, 1) = (3 : H) * (S * T) + (3 : H) * (T * S) := by
  change (aa P R * alt (aa P R) (bb S T) 5) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, alt200111, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt300201 :
  (alt (aa P R) (bb S T) 6) (3, 0, 0, 2, 0, 1) = (3 : H) * (T) := by
  change (aa P R * alt (aa P R) (bb S T) 5) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, alt200201, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt300210 :
  (alt (aa P R) (bb S T) 6) (3, 0, 0, 2, 1, 0) = (3 : H) * (S) := by
  change (aa P R * alt (aa P R) (bb S T) 5) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, alt200210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt300300 :
  (alt (aa P R) (bb S T) 6) (3, 0, 0, 3, 0, 0) = 1 := by
  change (aa P R * alt (aa P R) (bb S T) 5) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, zero2, alt200300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt111211 :
  (alt (aa P R) (bb S T) 7) (1, 1, 1, 2, 1, 1) = (P * R * S * T) + (P * R * T * S) + (5 : H) * (P * S * R * T) + (P * S * T * R) + (5 : H) * (P * T * R * S) + (P * T * S * R) + (R * P * S * T) + (R * P * T * S) + (5 : H) * (R * S * P * T) + (R * S * T * P) + (5 : H) * (R * T * P * S) + (R * T * S * P) + (5 : H) * (S * P * R * T) + (5 : H) * (S * P * T * R) + (5 : H) * (S * R * P * T) + (5 : H) * (S * R * T * P) + (S * T * P * R) + (S * T * R * P) + (5 : H) * (T * P * R * S) + (5 : H) * (T * P * S * R) + (5 : H) * (T * R * P * S) + (5 : H) * (T * R * S * P) + (T * S * P * R) + (T * S * R * P) := by
  change (bb S T * alt (aa P R) (bb S T) 6) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, succ5, alt111111, alt111201, alt111210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt111301 :
  (alt (aa P R) (bb S T) 7) (1, 1, 1, 3, 0, 1) = (4 : H) * (P * R * T) + (4 : H) * (P * T * R) + (4 : H) * (R * P * T) + (4 : H) * (R * T * P) + (4 : H) * (T * P * R) + (4 : H) * (T * R * P) := by
  change (bb S T * alt (aa P R) (bb S T) 6) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, succ5, alt111201, alt111300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt111310 :
  (alt (aa P R) (bb S T) 7) (1, 1, 1, 3, 1, 0) = (4 : H) * (P * R * S) + (4 : H) * (P * S * R) + (4 : H) * (R * P * S) + (4 : H) * (R * S * P) + (4 : H) * (S * P * R) + (4 : H) * (S * R * P) := by
  change (bb S T * alt (aa P R) (bb S T) 6) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, zero5, alt111210, alt111300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt201211 :
  (alt (aa P R) (bb S T) 7) (2, 0, 1, 2, 1, 1) = (4 : H) * (R * S * T) + (4 : H) * (R * T * S) + (10 : H) * (S * R * T) + (4 : H) * (S * T * R) + (10 : H) * (T * R * S) + (4 : H) * (T * S * R) := by
  change (bb S T * alt (aa P R) (bb S T) 6) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, succ5, alt201111, alt201201, alt201210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt201301 :
  (alt (aa P R) (bb S T) 7) (2, 0, 1, 3, 0, 1) = (6 : H) * (R * T) + (6 : H) * (T * R) := by
  change (bb S T * alt (aa P R) (bb S T) 6) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, succ5, alt201201, alt201300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt201310 :
  (alt (aa P R) (bb S T) 7) (2, 0, 1, 3, 1, 0) = (6 : H) * (R * S) + (6 : H) * (S * R) := by
  change (bb S T * alt (aa P R) (bb S T) 6) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, zero5, alt201210, alt201300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt210211 :
  (alt (aa P R) (bb S T) 7) (2, 1, 0, 2, 1, 1) = (4 : H) * (P * S * T) + (4 : H) * (P * T * S) + (10 : H) * (S * P * T) + (4 : H) * (S * T * P) + (10 : H) * (T * P * S) + (4 : H) * (T * S * P) := by
  change (bb S T * alt (aa P R) (bb S T) 6) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, succ5, alt210111, alt210201, alt210210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt210301 :
  (alt (aa P R) (bb S T) 7) (2, 1, 0, 3, 0, 1) = (6 : H) * (P * T) + (6 : H) * (T * P) := by
  change (bb S T * alt (aa P R) (bb S T) 6) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, succ5, alt210201, alt210300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt210310 :
  (alt (aa P R) (bb S T) 7) (2, 1, 0, 3, 1, 0) = (6 : H) * (P * S) + (6 : H) * (S * P) := by
  change (bb S T * alt (aa P R) (bb S T) 6) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, zero5, alt210210, alt210300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt300211 :
  (alt (aa P R) (bb S T) 7) (3, 0, 0, 2, 1, 1) = (6 : H) * (S * T) + (6 : H) * (T * S) := by
  change (bb S T * alt (aa P R) (bb S T) 6) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, succ5, alt300111, alt300201, alt300210, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt300301 :
  (alt (aa P R) (bb S T) 7) (3, 0, 0, 3, 0, 1) = (4 : H) * (T) := by
  change (bb S T * alt (aa P R) (bb S T) 6) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, zero4, succ5, alt300201, alt300300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt300310 :
  (alt (aa P R) (bb S T) 7) (3, 0, 0, 3, 1, 0) = (4 : H) * (S) := by
  change (bb S T * alt (aa P R) (bb S T) 6) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, zero5, alt300210, alt300300, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt211211 :
  (alt (aa P R) (bb S T) 8) (2, 1, 1, 2, 1, 1) = (5 : H) * (P * R * S * T) + (5 : H) * (P * R * T * S) + (15 : H) * (P * S * R * T) + (5 : H) * (P * S * T * R) + (15 : H) * (P * T * R * S) + (5 : H) * (P * T * S * R) + (5 : H) * (R * P * S * T) + (5 : H) * (R * P * T * S) + (15 : H) * (R * S * P * T) + (5 : H) * (R * S * T * P) + (15 : H) * (R * T * P * S) + (5 : H) * (R * T * S * P) + (5 : H) * (S * P * R * T) + (5 : H) * (S * P * T * R) + (5 : H) * (S * R * P * T) + (5 : H) * (S * R * T * P) + (S * T * P * R) + (S * T * R * P) + (5 : H) * (T * P * R * S) + (5 : H) * (T * P * S * R) + (5 : H) * (T * R * P * S) + (5 : H) * (T * R * S * P) + (T * S * P * R) + (T * S * R * P) := by
  change (aa P R * alt (aa P R) (bb S T) 7) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, alt111211, alt201211, alt210211, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt211301 :
  (alt (aa P R) (bb S T) 8) (2, 1, 1, 3, 0, 1) = (10 : H) * (P * R * T) + (10 : H) * (P * T * R) + (10 : H) * (R * P * T) + (10 : H) * (R * T * P) + (4 : H) * (T * P * R) + (4 : H) * (T * R * P) := by
  change (aa P R * alt (aa P R) (bb S T) 7) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, alt111301, alt201301, alt210301, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt211310 :
  (alt (aa P R) (bb S T) 8) (2, 1, 1, 3, 1, 0) = (10 : H) * (P * R * S) + (10 : H) * (P * S * R) + (10 : H) * (R * P * S) + (10 : H) * (R * S * P) + (4 : H) * (S * P * R) + (4 : H) * (S * R * P) := by
  change (aa P R * alt (aa P R) (bb S T) 7) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, alt111310, alt201310, alt210310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt301211 :
  (alt (aa P R) (bb S T) 8) (3, 0, 1, 2, 1, 1) = (10 : H) * (R * S * T) + (10 : H) * (R * T * S) + (10 : H) * (S * R * T) + (4 : H) * (S * T * R) + (10 : H) * (T * R * S) + (4 : H) * (T * S * R) := by
  change (aa P R * alt (aa P R) (bb S T) 7) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, alt201211, alt300211, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt301301 :
  (alt (aa P R) (bb S T) 8) (3, 0, 1, 3, 0, 1) = (10 : H) * (R * T) + (6 : H) * (T * R) := by
  change (aa P R * alt (aa P R) (bb S T) 7) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, alt201301, alt300301, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt301310 :
  (alt (aa P R) (bb S T) 8) (3, 0, 1, 3, 1, 0) = (10 : H) * (R * S) + (6 : H) * (S * R) := by
  change (aa P R * alt (aa P R) (bb S T) 7) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, zero1, succ2, alt201310, alt300310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt310211 :
  (alt (aa P R) (bb S T) 8) (3, 1, 0, 2, 1, 1) = (10 : H) * (P * S * T) + (10 : H) * (P * T * S) + (10 : H) * (S * P * T) + (4 : H) * (S * T * P) + (10 : H) * (T * P * S) + (4 : H) * (T * S * P) := by
  change (aa P R * alt (aa P R) (bb S T) 7) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, alt210211, alt300211, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt310301 :
  (alt (aa P R) (bb S T) 8) (3, 1, 0, 3, 0, 1) = (10 : H) * (P * T) + (6 : H) * (T * P) := by
  change (aa P R * alt (aa P R) (bb S T) 7) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, alt210301, alt300301, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt310310 :
  (alt (aa P R) (bb S T) 8) (3, 1, 0, 3, 1, 0) = (10 : H) * (P * S) + (6 : H) * (S * P) := by
  change (aa P R * alt (aa P R) (bb S T) 7) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, zero2, alt210310, alt300310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt211311 :
  (alt (aa P R) (bb S T) 9) (2, 1, 1, 3, 1, 1) = (5 : H) * (P * R * S * T) + (5 : H) * (P * R * T * S) + (15 : H) * (P * S * R * T) + (5 : H) * (P * S * T * R) + (15 : H) * (P * T * R * S) + (5 : H) * (P * T * S * R) + (5 : H) * (R * P * S * T) + (5 : H) * (R * P * T * S) + (15 : H) * (R * S * P * T) + (5 : H) * (R * S * T * P) + (15 : H) * (R * T * P * S) + (5 : H) * (R * T * S * P) + (15 : H) * (S * P * R * T) + (15 : H) * (S * P * T * R) + (15 : H) * (S * R * P * T) + (15 : H) * (S * R * T * P) + (5 : H) * (S * T * P * R) + (5 : H) * (S * T * R * P) + (15 : H) * (T * P * R * S) + (15 : H) * (T * P * S * R) + (15 : H) * (T * R * P * S) + (15 : H) * (T * R * S * P) + (5 : H) * (T * S * P * R) + (5 : H) * (T * S * R * P) := by
  change (bb S T * alt (aa P R) (bb S T) 8) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, succ5, alt211211, alt211301, alt211310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt301311 :
  (alt (aa P R) (bb S T) 9) (3, 0, 1, 3, 1, 1) = (10 : H) * (R * S * T) + (10 : H) * (R * T * S) + (20 : H) * (S * R * T) + (10 : H) * (S * T * R) + (20 : H) * (T * R * S) + (10 : H) * (T * S * R) := by
  change (bb S T * alt (aa P R) (bb S T) 8) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, succ5, alt301211, alt301301, alt301310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
private lemma alt310311 :
  (alt (aa P R) (bb S T) 9) (3, 1, 0, 3, 1, 1) = (10 : H) * (P * S * T) + (10 : H) * (P * T * S) + (20 : H) * (S * P * T) + (10 : H) * (S * T * P) + (20 : H) * (T * P * S) + (10 : H) * (T * S * P) := by
  change (bb S T * alt (aa P R) (bb S T) 8) _ = _
  simp only [spreadA, spreadB, apply_add, succ3, succ4, succ5, alt310211, alt310301, alt310310, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
theorem alt311311 :
  (alt (aa P R) (bb S T) 10) (3, 1, 1, 3, 1, 1) = (15 : H) * (P * R * S * T) + (15 : H) * (P * R * T * S) + (35 : H) * (P * S * R * T) + (15 : H) * (P * S * T * R) + (35 : H) * (P * T * R * S) + (15 : H) * (P * T * S * R) + (15 : H) * (R * P * S * T) + (15 : H) * (R * P * T * S) + (35 : H) * (R * S * P * T) + (15 : H) * (R * S * T * P) + (35 : H) * (R * T * P * S) + (15 : H) * (R * T * S * P) + (15 : H) * (S * P * R * T) + (15 : H) * (S * P * T * R) + (15 : H) * (S * R * P * T) + (15 : H) * (S * R * T * P) + (5 : H) * (S * T * P * R) + (5 : H) * (S * T * R * P) + (15 : H) * (T * P * R * S) + (15 : H) * (T * P * S * R) + (15 : H) * (T * R * P * S) + (15 : H) * (T * R * S * P) + (5 : H) * (T * S * P * R) + (5 : H) * (T * S * R * P) := by
  change (aa P R * alt (aa P R) (bb S T) 9) _ = _
  simp only [spreadA, spreadB, apply_add, succ0, succ1, succ2, alt211311, alt301311, alt310311, one_mul, mul_zero, add_zero, zero_add]
  all_goals noncomm_ring
end
end BMV55.Mixed

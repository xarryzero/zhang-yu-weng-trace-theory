import ZYWAlgebraDegree
import ZYWPackedMatrix
import ZYWWordsCertificate
namespace BMV55.PackedMatrix
open Radix ZYWAlgebra
set_option linter.unnecessarySeqFocus false

theorem widths_agree : Radix.width 10 5 5 = widths := by
  funext i
  simp only [Radix.width,widths]
  split_ifs <;> rfl

theorem identity_from_integer_check (i : Fin 26) (hcheck : igap i = (Archive55.fast i : Int)) :
    ∀ v, ev 7 v (defect i) = ev 7 v (Archive55.certificate i) := by
  have hf:= (good_defect i).1
  rw [widths_agree] at hf
  apply kronecker_equal base ((6*3^5*675^5)+1073741824) 7 (by decide) (by decide) widths
  · exact fits_add _ _ _ _ hf (fits_scale _ _ _ _ (Archive55.certFits i))
  · exact bound_add _ _ _ _ _ (good_defect i).2 (bound_scale 7 1073741824 (-1) _ (Archive55.certBounded i))
  · change p (defect i) = _
    rw [packed_defect,hcheck]
    exact (Archive55.packed_certificate i).symm

end BMV55.PackedMatrix

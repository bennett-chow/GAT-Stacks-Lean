import RicciFlow.Analysis.Manifold.RiemannianVolumeHomothetyImageProof
import RicciFlow.Bamler.Structure.Thm1569SurvivorVolumeLocalProof

/-! Axiom check for job J572: (L-2) `RiemannianVolumeHomothetyImageStatement`, generic proof.
The `example` checks that the generic theorem has the frozen statement's type. -/

universe u

example : RicciFlow.Bamler.Structure.RiemannianVolumeHomothetyImageStatement.{u} :=
  RicciFlow.Analysis.Manifold.riemannianVolumeHomothetyImage.{u}

open RicciFlow.Analysis.Manifold

#print axioms abs_det_mul_sqrt_det_of_transpose_mul_mul_sq
#print axioms abs_det_mul_sqrt_det_of_transpose_mul_mul_smul
#print axioms measurableSet_extChartAt_symm_image_of_subset
#print axioms chartVolume_image_eq
#print axioms chartBasisVecFiber_eq_mfderiv_extChartAt_symm_of_mem_source
#print axioms mfderiv_extChartAt_symm_apply_mfderiv_extChartAt_of_mem_source
#print axioms homothetyChartGram
#print axioms homothetyChartJacobian
#print axioms riemannianVolume_homothety_image_local
#print axioms riemannianVolume_homothety_image_measurableSet
#print axioms riemannianVolumeHomothetyImage

import Continuation.KirbySiebenmannE8CoreMatrix.Orientation
import Continuation.KirbySiebenmannE8Intersection.Diagonal
import Continuation.KirbySiebenmannE8Intersection.Cartan

/-! The common-orientation integer matrix of the actual embedded curves and their Thom classes. -/
noncomputable section
open TauCeti
namespace Smoothability.EightPlumbing
open Smoothability.Kummer

/-- Every entry is a pullback on the original embedded projective line, in the same fixed
positive global singular cohomology generator for all vertices and all incident edges. -/
theorem coreClass_pullback_eq_intersectionMatrix (i j : Fin 8) :
    singularModuleCohomologyMap ℤ 2 (core j) (coreClass i) =
      e8Plumbing.intersectionMatrix i j • projectiveLineCohomologyGenerator := by
  by_cases he : i = j
  · subst j
    simpa only [PlumbingGraph.intersectionMatrix_diag, e8Plumbing_weight] using
      coreClass_pullback_self i
  · by_cases ha : e8Plumbing.toSimpleGraph.Adj i j
    · rw [coreClass_pullback_adjacent ha, positivePort_absolute,
        e8Plumbing.intersectionMatrix_of_adj ha, one_zsmul]
    · rw [coreClass_pullback_nonedge he ha,
        e8Plumbing.intersectionMatrix_of_not_adj he ha, zero_zsmul]

/-- The actual restriction matrix of the global supported classes is integrally unimodular. -/
theorem coreRestrictionMatrix_det :
    (Matrix.of (fun i j : Fin 8 => projectiveLineCohomologyEquiv
      (singularModuleCohomologyMap ℤ 2 (core j) (coreClass i)))).det = 1 := by
  have h : Matrix.of (fun i j : Fin 8 => projectiveLineCohomologyEquiv
      (singularModuleCohomologyMap ℤ 2 (core j) (coreClass i))) =
      e8Plumbing.intersectionMatrix := by
    ext i j
    change projectiveLineCohomologyEquiv
      (singularModuleCohomologyMap ℤ 2 (core j) (coreClass i)) = _
    rw [coreClass_pullback_eq_intersectionMatrix, map_zsmul,
      projectiveLineCohomologyEquiv_generator, zsmul_eq_mul, mul_one]
    simp
  rw [h, intersectionMatrix_det]

end Smoothability.EightPlumbing

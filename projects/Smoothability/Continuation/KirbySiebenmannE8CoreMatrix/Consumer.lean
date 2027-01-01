import Continuation.KirbySiebenmannE8CoreMatrix.All

/-! Three rows in one common integral orientation on the very same geometric branch sphere. -/
noncomputable section
open Smoothability Smoothability.Kummer Smoothability.EightPlumbing TauCeti

example :
    singularModuleCohomologyMap ℤ 2 (core 7) (coreClass 2) = projectiveLineCohomologyGenerator ∧
    singularModuleCohomologyMap ℤ 2 (core 7) (coreClass 7) =
      (-2 : ℤ) • projectiveLineCohomologyGenerator ∧
    singularModuleCohomologyMap ℤ 2 (core 7) (coreClass 3) = 0 := by
  have ha : e8Plumbing.toSimpleGraph.Adj 2 7 := (e8Plumbing_adj _ _).mpr (by decide)
  have hb : ¬e8Plumbing.toSimpleGraph.Adj 3 7 := by rw [e8Plumbing_adj]; decide
  refine ⟨?_, coreClass_pullback_self 7, coreClass_pullback_nonedge (by decide) hb⟩
  simpa only [e8Plumbing.intersectionMatrix_of_adj ha, one_zsmul] using
    coreClass_pullback_eq_intersectionMatrix 2 7

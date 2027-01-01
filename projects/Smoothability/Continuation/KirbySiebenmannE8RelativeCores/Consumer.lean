import Continuation.KirbySiebenmannE8RelativeCores.All

/-! Recover every absolute middle class through the actual boundary pair and restrict it. -/
noncomputable section
open Smoothability Smoothability.EightPlumbing
local notation "Rℤ" => ModuleCat.of ℤ ℤ

example (a : singularModuleCohomology ℤ 2 Plumbing) :
    (∃ b : plumbingBoundaryPair.singularCohomology Rℤ ℤ Rℤ 2,
      plumbingBoundaryPair.singularCohomologyπ Rℤ ℤ Rℤ 2 b = a) ∧
      singularModuleCohomologyMap ℤ 2 (ContinuousMap.subtypeVal exposedFaces) a = 0 :=
  ⟨⟨liftRelativeCore a, LinearMap.congr_fun absolute_comp_liftRelativeCore a⟩,
    boundary_middle_restriction_zero a⟩

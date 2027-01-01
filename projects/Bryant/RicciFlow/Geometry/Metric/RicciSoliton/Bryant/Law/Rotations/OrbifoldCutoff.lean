/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ExteriorRegular
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.OpenFieldExtension
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ForcingCutoffs

/-! # Extending the cut-off rotation from the smooth exterior to the regular locus -/

noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open BryantBlueprint BryantLaw
open scoped Manifold ContDiff Topology

namespace BryantOrbifold.SmoothExterior
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]
  (E : SmoothExterior g f N)
local notation "RV" => Cₛ^∞⟮model; V, (TangentSpace model : A.regularOpen → Type _)⟯
local notation "NV" => Cₛ^∞⟮model; V, (TangentSpace model : N → Type _)⟯

set_option backward.isDefEq.respectTransparency false in
/-- A smooth extension of an exterior field after cutting it off below a
fixed potential level. The pushforward relation holds on the whole exterior. -/
theorem exists_regular_cutoff (U : NV) :
    ∃ (T : RV) (Ug : NV),
      (∀ y, mfderiv model model E.toRegular y (Ug y) = T (E.toRegular y)) ∧
      (∀ x : A.regularOpen, f x.val ≤ E.threshold + 1 → T x = 0) ∧
      ∀ y, E.threshold + 2 ≤ E.potential y → Ug y = U y := by
  classical
  let χ := fun y : N => Real.smoothTransition (E.potential y - (E.threshold + 1))
  have hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ :=
    Real.smoothTransition.contDiff.contMDiff.comp (E.potential.contMDiff.sub contMDiff_const)
  let Ug := smoothSmul χ hχ U
  let J (x : A.regularOpen) : TangentSpace model x := if hx : x ∈ range E.toRegular then
      mfderiv model model E.toRegular hx.choose (Ug hx.choose) else 0
  have him (y : N) : J (E.toRegular y) = mfderiv model model E.toRegular y (Ug y) := by
    have hy : E.toRegular y ∈ range E.toRegular := mem_range_self y
    dsimp only [J]
    rw [dite_eq_left hy, E.toRegular_injective hy.choose_spec]
  have hz (x : A.regularOpen) (hx : f x.val ≤ E.threshold + 1) : J x = 0 := by
    by_cases hm : x ∈ range E.toRegular
    · obtain ⟨y, rfl⟩ := hm
      have hy : E.potential y ≤ E.threshold + 1 := E.potential_project y ▸ hx
      have hzero : Ug y = 0 := by
        change Real.smoothTransition (_ - _) • U y = 0
        rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy), zero_smul]
      rw [him, hzero, map_zero]
    · exact dite_eq_right hm
  have hJ : ContMDiff model (model.prod model) ∞
      (fun x : A.regularOpen => TotalSpace.mk' V x (J x)) := by
    intro x
    by_cases hm : x ∈ range E.toRegular
    · obtain ⟨y, rfl⟩ := hm
      exact smoothAt_tangent_image E.toRegular E.toRegular_local Ug J him y
    · have hx : f x.val ≤ E.threshold := le_of_not_gt (fun h => hm ((E.mem_range_toRegular x).2 h))
      have hc := f.continuous.comp (continuous_subtype_val (p := fun y => y ∈ A.regularOpen))
      apply (0 : RV).contMDiff.contMDiffAt.congr_of_eventuallyEq
      filter_upwards [hc.continuousAt.eventually_lt (continuousAt_const (y := E.threshold + 1))
        (show f x.val < E.threshold + 1 by linarith)] with z hz'
      exact congrArg (TotalSpace.mk z) (hz z hz'.le)
  refine ⟨⟨J, hJ⟩, Ug, fun y => (him y).symm, hz, fun y hy => ?_⟩
  change Real.smoothTransition (_ - _) • U y = U y
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]

end BryantOrbifold.SmoothExterior

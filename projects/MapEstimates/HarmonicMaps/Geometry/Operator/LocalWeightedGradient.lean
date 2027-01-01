/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Bundle.SmoothScalarGerm
import DifferentialGeometry.Geometry.Operator.Gradient.Basic

/-!
# Weighted gradients of local scalar potentials

The support condition makes the actual weighted gradient globally smooth.
No regularity of the total scalar representative outside that region is required.
-/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [I.Boundaryless]

/-- A smooth cutoff supported in the smoothness region of a local potential
makes its weighted gradient a globally smooth vector field. -/
theorem contMDiff_smul_gradFun_of_tsupport_subset
    (g : SmoothRiemannianMetric I M) {η f : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ) ∞ η) {U : Set M} (hU : IsOpen U)
    (hηU : tsupport η ⊆ U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) :
    ContMDiff I I.tangent ∞
      (fun x => (⟨x, η x • gradFun g f x⟩ : TangentBundle I M)) := by
  have hg : ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, gradFun g f x⟩ : TangentBundle I M)) U := by
    intro x hx
    obtain ⟨F, hF, heq⟩ := exists_smooth_germ hU hx hf
    have hgeq : (fun y => (⟨y, gradFun g F y⟩ : TangentBundle I M)) =ᶠ[𝓝 x]
        (fun y => (⟨y, gradFun g f y⟩ : TangentBundle I M)) := by
      filter_upwards [heq.eventuallyEq_nhds] with y hy
      simp only [gradFun, hy.mfderiv_eq (I := I) (I' := 𝓘(ℝ))]
      rfl
    exact ((gradFun_contMDiff_total g hF).contMDiffAt.congr_of_eventuallyEq
      hgeq.symm).contMDiffWithinAt
  exact hη.contMDiffOn.smul_section_of_tsupport hU hηU hg

end DifferentialGeometry.Geometry.Operator
end

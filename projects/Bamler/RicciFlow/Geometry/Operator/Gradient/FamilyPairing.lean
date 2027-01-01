/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.Geometry.Metric.Family.EndpointRegularity

/-! # Joint scalar pairing of gradients for a metric family -/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Polarization gives joint smoothness of the actual scalar gradient pairing
on the same arbitrary time set, including any time faces. -/
theorem contMDiffOn_gradient_pairing_family
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hg : LocallySmoothOn g J)
    {u h : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
    (hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry h) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (g p.1).inner p.2 (gradientFun (g p.1) (u p.1) p.2)
        (gradientFun (g p.1) (h p.1) p.2)) (J ×ˢ univ) := by
  have hsum : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun t x => u t x + h t x)) (J ×ˢ univ) := hu.add hh
  have hQs := contMDiffOn_gradient_energy_of_joint_metric_within_normed g hg.contMDiffOn hsum
  have hQu := contMDiffOn_gradient_energy_of_joint_metric_within_normed g hg.contMDiffOn hu
  have hQh := contMDiffOn_gradient_energy_of_joint_metric_within_normed g hg.contMDiffOn hh
  apply (((hQs.sub hQu).sub hQh).div_const (2 : ℝ)).congr
  intro p hp
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u p.1) := hu.comp_contMDiff
    (f := fun x : M => (p.1, x)) (contMDiff_const.prodMk contMDiff_id)
    (fun x => ⟨hp.1, mem_univ x⟩)
  have hhs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (h p.1) := hh.comp_contMDiff
    (f := fun x : M => (p.1, x)) (contMDiff_const.prodMk contMDiff_id)
    (fun x => ⟨hp.1, mem_univ x⟩)
  change (g p.1).inner p.2 (gradientFun (g p.1) (u p.1) p.2)
    (gradientFun (g p.1) (h p.1) p.2) = _
  rw [gradientFun_add (g p.1) (hus.mdifferentiable (by simp) p.2)
    (hhs.mdifferentiable (by simp) p.2)]
  simp only [map_add, add_apply]
  rw [(g p.1).symm p.2 (gradientFun (g p.1) (h p.1) p.2)
    (gradientFun (g p.1) (u p.1) p.2)]
  ring

end RicciFlow.Geometry.Operator

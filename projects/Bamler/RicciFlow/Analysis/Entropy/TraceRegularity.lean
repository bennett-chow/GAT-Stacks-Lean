/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.ActualTraceSource
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import DifferentialGeometry.Topology.Manifold.ContMDiffLogarithm

/-! # Joint smoothness of the actual unscaled trace -/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped ContDiff Manifold
namespace RicciFlow.Analysis.Entropy
open RicciFlow.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A positive smooth time parameter, density and actual metric coefficients
give a smooth actual unscaled trace on the original time set. No equation
or extension of an equation at an endpoint is assumed. -/
theorem contMDiffOn_slicePerelmanTrace_of_time_parameter
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
    (hpos : ∀ t ∈ J, ∀ x, 0 < u t x) {τ : ℝ → ℝ}
    (hτ : ContDiffOn ℝ ∞ τ J) (hτpos : ∀ t ∈ J, 0 < τ t) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => slicePerelmanTrace (g p.1) (u p.1) (τ p.1) p.2) (J ×ˢ univ) := by
  let f := fun t x => -Real.log (u t x) -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (τ t))
  have ht : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => τ p.1) (J ×ˢ univ) :=
    hτ.contMDiffOn.comp contMDiffOn_fst (fun p hp => hp.1)
  have hl := (contMDiffOn_const.mul ht).log (fun p hp =>
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos)
      (hτpos p.1 hp.1)).ne')
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry f) (J ×ˢ univ) :=
    (hu.log (fun p hp => (hpos p.1 hp.1 p.2).ne')).neg.sub (contMDiffOn_const.mul hl)
  have hd := contMDiffOn_laplacian_of_joint_metric_within_normed g hg hf
  have he := contMDiffOn_gradient_energy_of_joint_metric_within_normed g hg hf
  have hr := contMDiffOn_scalar_of_joint_metric_normed g hg
  have hv := ((contMDiffOn_const (c := (2 : ℝ))).mul hd).sub he |>.add hr
  apply hv.congr
  intro p hp
  simp only [slicePerelmanTrace]
  rw [perelmanPotential_eq_neg_log (hτpos p.1 hp.1) (hpos p.1 hp.1)]
  rfl

end RicciFlow.Analysis.Entropy

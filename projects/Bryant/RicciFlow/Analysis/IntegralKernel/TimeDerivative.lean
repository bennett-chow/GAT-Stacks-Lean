/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.ManifoldSmoothing
/-!
# TimeDerivative

Time derivatives through smooth kernel integrals with continuous sample weights.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure

namespace DifferentialGeometry.Integral.Measure
variable {F G X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X]
  [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

theorem hasDerivAt_integral_mul_continuous (μ : Measure X) [IsFiniteMeasure μ]
    {U : Set ℝ} (hU : IsOpen U) (k : ℝ × X → ℝ)
    (hk : ContMDiffOn (𝓘(ℝ).prod J) 𝓘(ℝ) ∞ k (U ×ˢ univ))
    (φ : X → ℝ) (hφ : Continuous φ) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun r => ∫ y, φ y * k (r,y) ∂μ)
      (∫ y, φ y * deriv (fun r => k (r,y)) t ∂μ) t := by
  have hd : ContMDiffOn (𝓘(ℝ).prod J) 𝓘(ℝ,ℝ →L[ℝ] ℝ) ∞
      (fun p : ℝ × X => fderiv ℝ (fun r => k (r,p.2)) p.1) (U ×ˢ univ) := by
    intro p hp
    exact ((hk.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hp)).fderiv_fst
      (m := ∞) (by simp)).contMDiffWithinAt
  have hc : ContinuousOn (fun p : ℝ × X => φ p.2 • fderiv ℝ (fun r => k (r,p.2)) p.1)
      (U ×ˢ univ) := (hφ.comp continuous_snd).continuousOn.smul hd.continuousOn
  have hs : Continuous (fun y => φ y • fderiv ℝ (fun r => k (r,y)) t) :=
    hc.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨ht,mem_univ y⟩)
  have hi := hs.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have h := hasFDerivAt_integral_compactOn μ hU
    (fun r y => φ y • k (r,y)) (fun r y => φ y • fderiv ℝ (fun z => k (z,y)) r)
    ((hφ.comp continuous_snd).continuousOn.smul hk.continuousOn) hc
    (fun r hr y => by
      have hs := (hk.contMDiffAt ((hU.prod isOpen_univ).mem_nhds
        (show (r,y) ∈ U ×ˢ univ from ⟨hr,mem_univ y⟩))).comp r
          (contMDiffAt_id.prodMk contMDiffAt_const)
      exact (hs.contDiffAt.differentiableAt (by simp)).hasFDerivAt.const_smul (φ y)) t ht
  have hh := h.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hi] at hh
  simpa only [smul_apply,smul_eq_mul,fderiv_apply_one_eq_deriv] using hh
end DifferentialGeometry.Integral.Measure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PowerIntegral
import RicciFlow.Analysis.Heat.Evolving.LogSobolev
import RicciFlow.Analysis.Calculus.EntropyInterpolation

/-!
# Positive heat interpolation along the sharp exponent path

The logarithmic power mean is formed from the actual conjugate kernel measure.
The initial time requires only continuity and positivity; all derivatives are
interior. This is supporting infrastructure for the finite-regularity signed
hypercontractivity statement, not a heat-kernel existence theorem.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- The actual logarithmic power mean decreases along the sharp exponent path.
Only continuity and positivity are used at the initial endpoint. -/
theorem conjugateKernel_log_power_antitone
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ))
    (huc : ContinuousOn (Function.uncurry u) (Ico s t ×ˢ univ))
    (hpos : ∀ r ∈ Ico s t, ∀ y, 0 < u r y)
    (hheat : ∀ r ∈ Ioo s t, ∀ y, HasDerivAt (fun q => u q y)
      (laplacian (LeviCivita (g r)) (g r) (u r) y) r)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    {q : ℝ} (hq : 1 < q) (x : M) :
    AntitoneOn (fun r => Real.log
      (∫ y, (u r y) ^ (1 + (q - 1) * (t - s) / (t - r)) ∂conjugateKernelMeasure g K t x r) /
        (1 + (q - 1) * (t - s) / (t - r))) (Ico s t) := by
  let p : ℝ → ℝ := fun r => 1 + (q - 1) * (t - s) / (t - r)
  let Z : ℝ → ℝ := fun r => ∫ y, (u r y) ^ (p r) ∂conjugateKernelMeasure g K t x r
  have hp : ContDiffOn ℝ ∞ p (Ico s t) :=
    contDiffOn_const.add (contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id)
      (fun r hr => (sub_pos.mpr hr.2).ne'))
  have hp1 (r : ℝ) (hr : r ∈ Ico s t) : 1 < p r := by
    dsimp only [p]
    have hh : 0 < (q - 1) * (t - s) / (t - r) :=
      div_pos (mul_pos (sub_pos.mpr hq) (sub_pos.mpr hst)) (sub_pos.mpr hr.2)
    linarith
  have hp0 (r : ℝ) (hr : r ∈ Ico s t) : 0 < p r := zero_lt_one.trans (hp1 r hr)
  have hpowc : ContinuousOn (fun z : ℝ × M => (u z.1 z.2) ^ (p z.1)) (Ico s t ×ˢ univ) :=
    huc.rpow (hp.continuousOn.comp continuousOn_fst (fun z hz => hz.1))
      (fun z hz => Or.inl (hpos z.1 hz.1 z.2).ne')
  have hZc : ContinuousOn Z (Ico s t) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x
      (fun r hr => ⟨has.trans hr.1,hr.2.le⟩) (fun r y => (u r y) ^ (p r)) hpowc
  have hZ (r : ℝ) (hr : r ∈ Ico s t) : 0 < Z r := by
    let := hK.isProbabilityMeasure_conjugate (has.trans hr.1) hr.2.le htb x
    have hc : Continuous (fun y => (u r y) ^ (p r)) :=
      hpowc.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hr,mem_univ y⟩)
    apply (integral_pos_iff_support_of_nonneg
      (fun y => (Real.rpow_pos_of_pos (hpos r hr y) _).le)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
    have hs : Function.support (fun y => (u r y) ^ (p r)) = univ := by
      ext y
      change (u r y) ^ (p r) ≠ 0 ↔ True
      exact iff_true_intro (Real.rpow_pos_of_pos (hpos r hr y) _).ne'
    rw [hs,measure_univ]
    exact zero_lt_one
  have hpd (r : ℝ) (hr : r ∈ Ioo s t) : HasDerivAt p ((p r - 1) / (t - r)) r :=
    Real.exponent_path_hasDerivAt hr.2
  have hZi (r : ℝ) (hr : r ∈ Ioo s t) :=
    conjugateKernel_power_integral_hasDerivAt hK hg has htb hr u hu
      (fun v hv => hpos v ⟨hv.1.le,hv.2⟩) (hheat r hr)
      (hp.mono Ioo_subset_Ico_self) (hpd r hr) (hp0 r ⟨hr.1.le,hr.2⟩).ne' x
  have hlogd (r : ℝ) (hr : r ∈ Ioo s t) :=
    Real.log_power_path_hasDerivAt (hp0 r ⟨hr.1.le,hr.2⟩) (hZ r ⟨hr.1.le,hr.2⟩)
      (hpd r hr) (hZi r hr)
  change AntitoneOn (fun r => Real.log (Z r) / p r) (Ico s t)
  apply antitoneOn_of_deriv_nonpos (convex_Ico s t)
  · exact (hZc.log (fun r hr => (hZ r hr).ne')).div hp.continuousOn
      (fun r hr => (hp0 r hr).ne')
  · intro r hr
    rw [interior_Ico] at hr
    exact (hlogd r hr).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ico] at hr
    rw [(hlogd r hr).deriv]
    have hrco : r ∈ Ico s t := ⟨hr.1.le,hr.2⟩
    have hslice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => (u r y) ^ (p r)) := by
      have hf := contMDiffOn_variable_rpow hu (hp.mono Ioo_subset_Ico_self)
        (fun v hv => hpos v ⟨hv.1.le,hv.2⟩)
      exact contMDiffOn_univ.mp (hf.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun y _ => ⟨hr,mem_univ y⟩))
    apply Real.log_power_path_derivative_nonpos (hp0 r hrco) (hZ r hrco)
      (div_nonneg (sub_nonneg.mpr (hp1 r hrco).le) (sub_pos.mpr hr.2).le)
    · exact integral_nonneg (fun y => div_nonneg (metric_inner_self_nonneg (g r) y _)
        (Real.rpow_pos_of_pos (hpos r hrco y) _).le)
    · exact (kernelEvolution_two_logSobolev hK hg (has.trans hr.1.le) hr.2 htb
        (fun y => (u r y) ^ (p r)) hslice (fun y => Real.rpow_pos_of_pos (hpos r hrco y) _)
        (fun v hv => hSR v ⟨hr.1.trans hv.1,hv.2⟩) x).2
    · exact le_of_eq (div_mul_cancel₀ _ (sub_pos.mpr hr.2).ne')
end RicciFlow.Analysis.Heat.Evolving

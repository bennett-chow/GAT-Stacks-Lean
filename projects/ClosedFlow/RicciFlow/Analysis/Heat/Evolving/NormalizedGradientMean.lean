/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.MeanDriftVariation
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Actual mean of the normalized gradient energy

Normalize by the actual positive conjugate mean at an anchor in the band.
The gradient defect and drift-corrected heat residual control its mean error.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The absolute moving mean of normalized gradient energy is integrable and
controlled by the actual gradient defect, actual heat residual, and signed drift.
The positive denominator is the actual conjugate mean at the supplied anchor. -/
theorem normalized_gradient_mean_integrable_and_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T w c : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hw : w ∈ Icc s d)
    (hmean : 0 < ∫ x, u w x ∂conjugateKernelMeasure g K T p w) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let a₀ := ∫ x, u w x ∂ν w
    let Q := fun t x => normGradSqFun (g t) (u t) x
    let F := fun t => |∫ x, Q t x / (4 * a₀) - 1 ∂ν t|
    let E := ∫ t in s..d, ∫ x, |Q t x - 4 * u t x| ∂ν t
    let B := ∫ t in s..d, ∫ x,
      |derivWithin (fun v => u v x) (Icc s d) t -
        laplacian (LeviCivita (g t)) (g t) (u t) x + c| ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ E / (4 * a₀) +
        (d - s) / a₀ * (|c| * (d - s) + B) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let m := fun t => ∫ x, u t x ∂ν t
  let a₀ := m w
  let Q := fun t x => normGradSqFun (g t) (u t) x
  let D := fun t x => |Q t x - 4 * u t x|
  let F := fun t => |∫ x, Q t x / (4 * a₀) - 1 ∂ν t|
  let E := ∫ t in s..d, ∫ x, D t x ∂ν t
  let B := ∫ t in s..d, ∫ x,
    |derivWithin (fun v => u v x) (Icc s d) t -
      laplacian (LeviCivita (g t)) (g t) (u t) x + c| ∂ν t
  have ha₀ : 0 < a₀ := hmean
  have hsd : s ≤ d := hw.1.trans hw.2
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hQc : ContinuousOn (Function.uncurry Q) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := u) hm hu).continuousOn
  have hDc : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    (hQc.sub (continuousOn_const.mul hu.continuousOn)).abs
  have hZc : ContinuousOn (Function.uncurry (fun t x => Q t x / (4 * a₀) - 1))
      (Icc s d ×ˢ univ) := (hQc.div_const _).sub continuousOn_const
  have hmov (f : ℝ → M → ℝ)
      (hf : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, f t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT))
      hTb p htime f hf
  have hFc : ContinuousOn F (Icc s d) := (hmov _ hZc).abs
  have hDi := (hmov D hDc).intervalIntegrable_of_Icc (μ := volume) hsd
  have hspace (f : ℝ → M → ℝ)
      (hf : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc s d) : Integrable (f t) (ν t) := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    exact (continuousOn_univ.mp (hf.uncurry_left t ht)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hvar (t : ℝ) (ht : t ∈ Icc s d) :
      |m t - a₀| ≤ |c| * (d - s) + B := by
    have hh := abs_conjugate_integral_sub_add_drift_le_heat_residual
      hK hg has hdT hTb p u hu ht hw (c := c)
    change |m t - a₀ + c * (t - w)| ≤ B at hh
    have hdist : |t - w| ≤ d - s := abs_le.mpr ⟨by linarith only [ht.1, hw.2],
      by linarith only [ht.2, hw.1]⟩
    calc
      |m t - a₀| = |(m t - a₀ + c * (t - w)) - c * (t - w)| := by congr 1; ring
      _ ≤ |m t - a₀ + c * (t - w)| + |c * (t - w)| := abs_sub _ _
      _ ≤ B + |c| * (d - s) := add_le_add hh (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hdist (abs_nonneg c))
      _ = |c| * (d - s) + B := add_comm _ _
  have hpoint (t : ℝ) (ht : t ∈ Icc s d) :
      F t ≤ (∫ x, D t x ∂ν t) / (4 * a₀) + (|c| * (d - s) + B) / a₀ := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hQi := hspace Q hQc t ht
    have hui := hspace u hu.continuousOn t ht
    have hz : (∫ x, Q t x / (4 * a₀) - 1 ∂ν t) =
        (∫ x, Q t x ∂ν t) / (4 * a₀) - 1 := by
      rw [integral_sub (hQi.div_const _) (integrable_const _), integral_div,
        integral_const, probReal_univ, one_smul]
    have hd : |(∫ x, Q t x ∂ν t) - 4 * m t| ≤ ∫ x, D t x ∂ν t := by
      have hh := abs_integral_le_integral_abs (f := fun x => Q t x - 4 * u t x) (μ := ν t)
      rw [integral_sub hQi (hui.const_mul 4), integral_const_mul] at hh
      exact hh
    have he : (∫ x, Q t x ∂ν t) / (4 * a₀) - 1 =
        ((∫ x, Q t x ∂ν t) - 4 * m t) / (4 * a₀) + (m t - a₀) / a₀ := by
      field_simp
      ring
    change |∫ x, Q t x / (4 * a₀) - 1 ∂ν t| ≤ _
    rw [hz, he]
    calc
      _ ≤ |((∫ x, Q t x ∂ν t) - 4 * m t) / (4 * a₀)| + |(m t - a₀) / a₀| := abs_add_le _ _
      _ = |(∫ x, Q t x ∂ν t) - 4 * m t| / (4 * a₀) + |m t - a₀| / a₀ := by
        rw [abs_div, abs_div, abs_of_pos ha₀, abs_of_pos (mul_pos (by norm_num) ha₀)]
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hd (by positivity))
        (div_le_div_of_nonneg_right (hvar t ht) ha₀.le)
  refine ⟨hFc.integrableOn_Icc, ?_⟩
  have hconst : IntervalIntegrable (fun _t : ℝ => (|c| * (d - s) + B) / a₀) volume s d :=
    intervalIntegrable_const
  have hh := intervalIntegral.integral_mono_on hsd (hFc.intervalIntegrable_of_Icc hsd)
    ((hDi.div_const (4 * a₀)).add hconst) hpoint
  rw [intervalIntegral.integral_add (hDi.div_const _) hconst, intervalIntegral.integral_div,
    intervalIntegral.integral_const, smul_eq_mul] at hh
  change (∫ t in s..d, F t) ≤ E / (4 * a₀) +
    (d - s) * ((|c| * (d - s) + B) / a₀) at hh
  convert hh using 1; ring

end RicciFlow.Analysis.Heat.Evolving

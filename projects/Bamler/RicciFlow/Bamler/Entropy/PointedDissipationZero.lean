/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedDissipationScale
import RicciFlow.Analysis.Calculus.NonnegativeDerivative

/-!
# The actual zero-scale endpoint of pointed dissipation

The proved Nash limit and finite-scale W estimate give the actual one-sided
limit W → 0. Finite-endpoint FTC then produces integrability from zero and
the exact dissipation identity without assigning a diagonal entropy value.

This supplies the finite-flow integral used in Bamler I,
arXiv:2008.07093v3, Theorem 10.2 proof, lines 2283–2287.
Changing-flow geometric/kernel convergence and passage to the limit remain
separate. The paper's tau-weighted square is half our dissipation function.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
  (hS : IsSolutionOn S) {a b T : ℝ} {K : KernelFunction M}
  (hK : IsEvolvingHeatKernel S.family.metric a b K)
  (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
  (hflow : Ioo a T ⊆ D.regular) (hcarrier : Icc a T ⊆ D.carrier)
include hS hK hg hTb hflow hcarrier

/-- Actual pointed W tends to zero from positive scales, including a pole
at the terminal time. No diagonal value or entropy limit is assumed. -/
theorem tendsto_pointedWEntropy_zero (hTa : a < T) (x : M) :
    Tendsto
      (fun τ => densityWEntropy (S.family.metric (T - τ)) τ
        (fun y => K x T y (T - τ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hgap : 0 < T - a := sub_pos.mpr hTa
  have hN : Tendsto
      (fun τ => pointedNashEntropy S.family.metric K (T - τ) T x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [nhdsWithin_Ioc_eq_nhdsGT hgap] using
      tendsto_pointedNashEntropy_zero hK hg ⟨hTa, hTb⟩ x
  have hdouble : Tendsto (fun τ : ℝ => 2 * τ) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [mul_zero, id_eq] using!
        ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun τ : ℝ => τ)
          (𝓝[>] (0 : ℝ)) (𝓝 0)).const_mul (2 : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      change 0 < (2 : ℝ) * τ
      exact mul_pos (by norm_num) hτ
  have hbound : Tendsto
      (fun τ => -2 * pointedNashEntropy S.family.metric K (T - 2 * τ) T x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (hN.comp hdouble).const_mul (-2)
  apply squeeze_zero_norm' _ hbound
  filter_upwards [Ioo_mem_nhdsGT (half_pos hgap)] with τ hτ
  simpa only [Real.norm_eq_abs] using
    abs_pointedWEntropy_le_neg_two_mul_pointedNashEntropy S hS hK hg hTb hflow hcarrier
      hτ.1 (show 2 * τ ≤ T - a by linarith [hτ.2]) x

/-- Actual one-sided entropy limits produce integrability on the full
window from zero and its exact integral, including the oldest source face. -/
theorem pointedDissipation_integrable_and_integral_from_zero
    {L : ℝ} (hLpos : 0 < L) (hL : L ≤ T - a) (x : M) :
    IntervalIntegrable (pointedDissipation S.family.metric K T x) volume 0 L ∧
      (∫ τ in 0..L, pointedDissipation S.family.metric K T x τ) =
        -densityWEntropy (S.family.metric (T - L)) L (fun y => K x T y (T - L)) := by
  have hd (τ : ℝ) (hτ : τ ∈ Ioo 0 L) :
      HasDerivAt
        (fun r => -densityWEntropy (S.family.metric (T - r)) r
          (fun y => K x T y (T - r)))
        (pointedDissipation S.family.metric K T x τ) τ :=
    (neg_pointedWEntropy_hasDerivWithinAt_scale S hS hK hg hTb hflow hcarrier
      ⟨hτ.1, hτ.2.le.trans hL⟩ x).hasDerivAt (Ioc_mem_nhds hτ.1 (hτ.2.trans_le hL))
  have hl : Tendsto
      (fun r => -densityWEntropy (S.family.metric (T - r)) r
        (fun y => K x T y (T - r))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [neg_zero] using
      (tendsto_pointedWEntropy_zero S hS hK hg hTb hflow hcarrier
        (by linarith) x).neg
  have hr : Tendsto
      (fun r => -densityWEntropy (S.family.metric (T - r)) r
        (fun y => K x T y (T - r))) (𝓝[<] L)
      (𝓝 (-densityWEntropy (S.family.metric (T - L)) L
        (fun y => K x T y (T - L)))) := by
    have hc := ((neg_pointedWEntropy_hasDerivWithinAt_scale
      S hS hK hg hTb hflow hcarrier ⟨hLpos, hL⟩ x).mono
        (Ioc_subset_Ioc_right hL)).continuousWithinAt
    rw [ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsLE hLpos] at hc
    exact hc.mono_left (nhdsWithin_mono L Iio_subset_Iic_self)
  have h := intervalIntegral.integrable_and_integral_eq_sub_of_nonneg_hasDerivAt_of_tendsto
    hLpos hd (fun τ hτ => pointedDissipation_nonneg hK hTb ⟨hτ.1, hτ.2.le.trans hL⟩ x)
    hl hr
  simpa only [sub_zero] using h

/-- Nash entropy at the original doubled scale controls the entire
dissipation integral from zero; the estimate is uniform in its size. -/
theorem integral_pointedDissipation_from_zero_le_of_nash_lower_bound
    {L ε : ℝ} (hLpos : 0 < L) (h2L : 2 * L ≤ T - a) (x : M)
    (hN : -ε ≤ pointedNashEntropy S.family.metric K (T - 2 * L) T x) :
    0 ≤ (∫ τ in 0..L, pointedDissipation S.family.metric K T x τ) ∧
      (∫ τ in 0..L, pointedDissipation S.family.metric K T x τ) ≤ 2 * ε := by
  have hL : L ≤ T - a := by linarith
  rw [(pointedDissipation_integrable_and_integral_from_zero
    S hS hK hg hTb hflow hcarrier hLpos hL x).2]
  have hW := pointedWEntropy_nonpos S hS hK hg hTb hflow hcarrier ⟨hLpos, hL⟩ x
  have hbound := abs_pointedWEntropy_le_of_nash_lower_bound
    S hS hK hg hTb hflow hcarrier hLpos h2L x hN
  rw [abs_of_nonpos hW] at hbound
  exact ⟨neg_nonneg.mpr hW, hbound⟩

end RicciFlow.Bamler.Entropy

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGradientEnergy
import RicciFlow.Analysis.Heat.Evolving.HeatSquareEnergy
import RicciFlow.Analysis.Heat.Evolving.MomentApproximation
import RicciFlow.Analysis.Heat.Evolving.Poincare

/-! # Second moments of actual strong splitting coordinates

Bamler III, arXiv:2009.03243v2, `eq_yi_2m_bound` at m=1.
The radius-squared factor is retained in the explicit error. This is the
literal unit-radius statement and its explicitly normalized scale variant.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Dissipation and nonnegativity give the lower second-moment bound;
conjugate Poincare and the earlier-band gradient bound give the upper.
The mean-zero normalization is the original strong-map condition. -/
theorem IsStrongSplittingMap.second_moment_bounds
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ r t : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (ht : t ∈ Ioo (splittingStart T δ r) (splittingEnd T δ r)) (i : Fin k) :
    let F := ∫ x, y i t x ^ 2 ∂conjugateKernelMeasure S.base.metric K T z t
    2 * (T - t) - 4 * δ * r ^ 2 ≤ F ∧
      F ≤ 2 * (T - t) * (1 + δ * r ^ 2 / (t - splittingStart T δ r)) := by
  let g := S.base.metric
  let s := splittingStart T δ r
  let d := splittingEnd T δ r
  let ν := fun v => conjugateKernelMeasure g K T z v
  let G := fun v x => normGradSqFun (g v) (y i v) x
  let A := fun v => ∫ x, |G v x - 1| ∂ν v
  let F := fun v => ∫ x, y i v x ^ 2 ∂ν v
  have horder := splitting_time_order (T := T) hδ.1 hδ.2 hr
  have htime : Icc s d ⊆ Icc a T := fun v hv => ⟨ha.trans hv.1, hv.2.trans horder.2.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hG : ContinuousOn (Function.uncurry G) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric (hy.smooth i)).continuousOn
  have hAc : ContinuousOn A (Icc s d) := hK.continuousOn_conjugate_moving_integral hg
    (ha.trans_lt (horder.1.trans horder.2)) hTb z htime _ (hG.sub continuousOn_const).abs
  have hAi := hAc.intervalIntegrable_of_Icc (μ := volume) horder.1.le
  have hgram := (hy.isWeakSplittingMap hδ.1 hδ.2 hr).gram_integral_le
    hK hg ha hTb hδ.1 hδ.2 hr i i
  have hA : (∫ v in s..d, A v) ≤ δ * r ^ 2 := by
    have hv (v : ℝ) (x : M) : gradientFun (S.base.metric v) (y i v) x =
        gradFun (S.base.metric v) (y i v) x := rfl
    simpa only [ite_true, A, G, ν, s, d, g, normGradSqFun, hv] using hgram
  have hsub : Icc t d ⊆ Icc s d := Icc_subset_Icc ht.1.le le_rfl
  have hApart := (intervalIntegral.integral_mono_interval ht.1.le ht.2.le le_rfl
    (Filter.Eventually.of_forall (fun v => show 0 ≤ A v from
      integral_nonneg (fun _ => abs_nonneg _))) hAi).trans hA
  have happrox := abs_moving_integral_sub_const_mul_length_le hK hg (ha.trans ht.1.le)
    ht.2.le horder.2 hTb z G (hG.mono (prod_mono hsub Subset.rfl)) 1
  simp only [one_mul] at happrox
  have herror : |(∫ v in t..d, ∫ x, G v x ∂ν v) - (d - t)| ≤ δ * r ^ 2 :=
    happrox.trans hApart
  have hid := conjugate_heat_square_energy hK hg (ha.trans ht.1.le) ht.2.le horder.2 hTb z
    (y i) ((hy.smooth i).mono (prod_mono hsub Subset.rfl)) (fun v hv x =>
      (hy.heat i v (hsub (Ioo_subset_Icc_self hv)) x).hasDerivAt
        (Icc_mem_nhds (ht.1.trans hv.1) hv.2))
  have hFnonneg : 0 ≤ F d := integral_nonneg (fun x => sq_nonneg _)
  change 2 * (T - t) - 4 * δ * r ^ 2 ≤ F t ∧
    F t ≤ 2 * (T - t) * (1 + δ * r ^ 2 / (t - s))
  constructor
  · change F d + 2 * (∫ v in t..d, ∫ x, G v x ∂ν v) = F t at hid
    have hlo := (abs_le.mp herror).1
    have hd : d = T - δ * r ^ 2 := rfl
    linarith only [hid, hlo, hFnonneg, hd]
  · have htT := ht.2.trans horder.2
    let := hK.isProbabilityMeasure_conjugate (ha.trans ht.1.le) htT.le hTb z
    have hus : ContMDiff I 𝓘(ℝ) ∞ (y i t) := contMDiffOn_univ.mp
      ((hy.smooth i).comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun x _ => ⟨Ioo_subset_Icc_self ht, mem_univ x⟩))
    have hSR (v : ℝ) (hv : v ∈ Ioo t T) (x : M) (V : TangentSpace I x) :
        -2 * ricciTensor (g v) x V V ≤ deriv (fun q => (g q).inner x V V) v := by
      have hm := metricDerivAt S hS ⟨v, hflow ⟨ht.1.trans hv.1, hv.2⟩⟩ x V V
      change HasDerivAt _ (-2 * metricRicciAt (g v) x (vec2 V V)) v at hm
      simpa only [SolutionOn.family_metric, metricRicciAt_apply_eq_ricciTensor] using hm.deriv.ge
    have hp := (kernelEvolution_two_poincare hK hg (ha.trans ht.1.le) htT hTb
      (y i t) hus hSR z).2
    have hi : MemLp (y i t) 2 (ν t) :=
      hus.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [ProbabilityTheory.variance_eq_sub hi, hy.mean i t (Ioo_subset_Icc_self ht)] at hp
    simp only [zero_pow two_ne_zero, sub_zero] at hp
    change F t ≤ 2 * (T - t) * ∫ x, G t x ∂ν t at hp
    have hb := (hy.gradient_energy_bounds hS hK hg ha hTb
      ((Ioo_subset_Ioo le_rfl horder.2.le).trans hflow) hcarrier hδ hr ht i).2
    exact hp.trans (mul_le_mul_of_nonneg_left hb (by positivity))

/-- On the epsilon band the actual second moment differs from its
Gaussian value by at most `4 * δ * r²`. This preserves the radius factor;
no arbitrary-radius version of the source's unscaled error is asserted. -/
theorem IsStrongSplittingMap.second_moment_error_le_on_epsilon_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r t : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ ≤ ε / 2) (hr : 0 < r)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (i : Fin k) :
    |(∫ x, y i t x ^ 2 ∂conjugateKernelMeasure S.base.metric K T z t) - 2 * (T - t)| ≤
      4 * δ * r ^ 2 := by
  have hεpos : 0 < ε := hε.1
  have hδ1 : δ < 1 := by linarith only [hδε, hε.2]
  have hδεlt : δ < ε := by linarith only [hδε, hε.1]
  have h2inv : 2 * ε⁻¹ ≤ δ⁻¹ := by
    rw [inv_eq_one_div δ]
    apply (le_div_iff₀ hδ).mpr
    have hh := mul_le_mul_of_nonneg_right (show 2 * δ ≤ ε by linarith only [hδε])
      (inv_pos.mpr hε.1).le
    rw [mul_inv_cancel₀ hε.1.ne'] at hh
    nlinarith only [hh]
  have htT := ht.2.trans_lt (splitting_time_order hε.1 hε.2 hr).2
  have htime : T - t ≤ ε⁻¹ * r ^ 2 := by
    dsimp only [splittingStart] at ht
    linarith only [ht.1]
  have hmargin : T - t ≤ t - splittingStart T δ r := by
    have hh := mul_le_mul_of_nonneg_right h2inv (sq_nonneg r)
    dsimp only [splittingStart]
    nlinarith only [hh, htime]
  have hleft : splittingStart T δ r < t := by
    linarith only [hmargin, htT]
  have hright : t < splittingEnd T δ r := by
    have hh := mul_lt_mul_of_pos_right hδεlt (sq_pos_of_pos hr)
    dsimp only [splittingEnd] at ht ⊢
    linarith only [hh, ht.2]
  have hb := hy.second_moment_bounds hS hK hg ha hTb hflow hcarrier
    ⟨hδ, hδ1⟩ hr ⟨hleft, hright⟩ i
  have hdiv : 2 * (T - t) * (δ * r ^ 2 / (t - splittingStart T δ r)) ≤
      2 * δ * r ^ 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (sub_pos.mpr hleft)).mpr
    have hh := mul_le_mul_of_nonneg_left hmargin
      (show 0 ≤ 2 * δ * r ^ 2 by positivity)
    nlinarith only [hh]
  apply abs_le.mpr
  constructor
  · linarith only [hb.1]
  · have hδr : 0 ≤ δ * r ^ 2 := mul_nonneg hδ.le (sq_nonneg r)
    nlinarith only [hb.2, hdiv, hδr]

/-- Choosing `δ ≤ ε / 4` gives the normalized second-moment estimate.
At radius one this is the literal m=1 clause of `eq_yi_2m_bound`. -/
theorem IsStrongSplittingMap.second_moment_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r t : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 4) (hr : 0 < r)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (i : Fin k) :
    |(∫ x, y i t x ^ 2 ∂conjugateKernelMeasure S.base.metric K T z t) - 2 * (T - t)| ≤
      ε * r ^ 2 := by
  have hb := hy.second_moment_error_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
    hδ hε (by linarith only [hsmall, hε.1]) hr ht i
  exact hb.trans (mul_le_mul_of_nonneg_right
    (show 4 * δ ≤ ε by linarith only [hsmall]) (sq_nonneg r))

end RicciFlow.Bamler.Structure

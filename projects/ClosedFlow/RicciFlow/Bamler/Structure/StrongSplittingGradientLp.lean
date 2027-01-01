/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGradientEnergy
import RicciFlow.Analysis.Heat.Evolving.GradientHypercontractivity
import RicciFlow.MeasureTheory.Integral.L2Stability

/-! # Uniform gradient Lp bounds for actual strong splitting coordinates

Bamler III, arXiv:2009.03243v2, `Prop_properties_splitting_map`,
`eq_nab_y_i_L_p_bound`. The same original coordinates and conjugate
measures are used. No pointwise gradient estimate or entropy is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Earlier gradient energy controls the squared later Lp norm whenever
there is enough backward time for hypercontractivity. Exponents below two
are included using the actual probability measure. -/
theorem IsStrongSplittingMap.gradient_lp_sq_le_of_time_ratio
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ r c t p : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hc : c ∈ Ioo (splittingStart T δ r) (splittingEnd T δ r))
    (ht : t ∈ Icc (splittingStart T δ r) (splittingEnd T δ r)) (hct : c < t)
    (hratio : max 2 p - 1 ≤ (T - c) / (T - t)) (i : Fin k) :
    (lpNorm (fun x => Real.sqrt (normGradSqFun (S.base.metric t) (y i t) x))
      (ENNReal.ofReal p) (conjugateKernelMeasure S.base.metric K T z t)) ^ 2 ≤
      1 + δ * r ^ 2 / (c - splittingStart T δ r) := by
  let g := S.base.metric
  let ν := fun v => conjugateKernelMeasure g K T z v
  let v := fun q x => Real.sqrt (normGradSqFun (g q) (y i q) x)
  have horder := splitting_time_order (T := T) hδ.1 hδ.2 hr
  have htT : t < T := ht.2.trans_lt horder.2
  have hsub : Icc c t ⊆ Icc (splittingStart T δ r) (splittingEnd T δ r) :=
    Icc_subset_Icc hc.1.le ht.2
  have hsubo : Ioo c t ⊆ Ioo (splittingStart T δ r) (splittingEnd T δ r) :=
    fun q hq => ⟨hc.1.trans hq.1, hq.2.trans_le ht.2⟩
  have hSR (q : ℝ) (hq : q ∈ Ioo c T) (x : M) (V : TangentSpace I x) :
      -2 * ricciTensor (g q) x V V ≤ deriv (fun v => (g v).inner x V V) q := by
    have hm := metricDerivAt S hS ⟨q, hflow ⟨hc.1.trans hq.1, hq.2⟩⟩ x V V
    change HasDerivAt _ (-2 * metricRicciAt (g q) x (vec2 V V)) q at hm
    simpa only [SolutionOn.family_metric, metricRicciAt_apply_eq_ricciTensor] using hm.deriv.ge
  have hhyper := heat_gradient_hypercontractivity hK hg (ha.trans hc.1.le) hct htT hTb
    (y i) ((hy.smooth i).mono (prod_mono hsub Subset.rfl))
    (fun q hq x => (hy.heat i q (hsub (Ioo_subset_Icc_self hq)) x).hasDerivAt
      (Icc_mem_nhds (hsubo hq).1 (hsubo hq).2)) hSR
    (q := 2) (p := max 2 p) (by norm_num) (le_max_left _ _)
    (by simpa only [show (2 : ℝ) - 1 = 1 from by norm_num, div_one] using hratio) z
  have hvs (q : ℝ) (hq : q ∈ Icc (splittingStart T δ r) (splittingEnd T δ r)) :
      Continuous (v q) := by
    have huq : ContMDiff I 𝓘(ℝ) ∞ (y i q) := contMDiffOn_univ.mp
      ((hy.smooth i).comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun x _ => ⟨hq, mem_univ x⟩))
    exact (normGradSqFun_contMDiff (g q) huq).continuous.sqrt
  let := hK.isProbabilityMeasure_conjugate (ha.trans ht.1) htT.le hTb z
  have hmono := lpNorm_mono_exponent_of_memLp
    ((hvs t ht).memLp_of_hasCompactSupport (μ := ν t) (p := ENNReal.ofReal (max 2 p))
      (HasCompactSupport.of_compactSpace _)) (ENNReal.ofReal_le_ofReal (le_max_right 2 p))
  have hnorm : lpNorm (v t) (ENNReal.ofReal p) (ν t) ≤ lpNorm (v c) 2 (ν c) := by
    simpa only [ENNReal.ofReal_ofNat] using hmono.trans hhyper
  have hl2 : (lpNorm (v c) 2 (ν c)) ^ 2 =
      ∫ x, normGradSqFun (g c) (y i c) x ∂ν c := by
    rw [lpNorm_two_sq_eq_integral_sq (hvs c (Ioo_subset_Icc_self hc)).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with x
    exact Real.sq_sqrt (normGradSqFun_nonneg (g c) (y i c) x)
  have hbound := (hy.gradient_energy_bounds hS hK hg ha hTb
    ((Ioo_subset_Ioo le_rfl horder.2.le).trans hflow) hcarrier hδ hr hc i).2
  calc
    _ ≤ (lpNorm (v c) 2 (ν c)) ^ 2 :=
      (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mpr hnorm
    _ = _ := hl2
    _ ≤ _ := hbound

/-- Every coordinate has squared gradient Lp norm at most `1 + δ` on
its epsilon band, for all `1 ≤ p ≤ ε⁻¹`, provided `δ ≤ ε² / 2`.
The tolerance is independent of the dimension, coordinate count, radius
and entropy. This is the source's unweighted gradient Lp estimate. -/
theorem IsStrongSplittingMap.gradient_lp_sq_le_on_epsilon_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r t p : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε ^ 2 / 2) (hr : 0 < r)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (hp : p ∈ Icc (1 : ℝ) ε⁻¹) (i : Fin k) :
    (lpNorm (fun x => Real.sqrt (normGradSqFun (S.base.metric t) (y i t) x))
      (ENNReal.ofReal p) (conjugateKernelMeasure S.base.metric K T z t)) ^ 2 ≤ 1 + δ := by
  have hεpos : 0 < ε := hε.1
  have hεsq : ε ^ 2 ≤ ε := by
    nlinarith only [mul_nonneg hε.1.le (sub_nonneg.mpr hε.2.le)]
  have hδ1 : δ < 1 := by linarith only [hsmall, hεsq, hε.2]
  have hδε : δ ≤ ε := by linarith only [hsmall, hεsq, hε.1]
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : splittingEnd T ε r ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have htδ := (Icc_subset_Icc hstart hend) ht
  have hεinv : 1 < ε⁻¹ := (one_lt_inv₀ hε.1).mpr hε.2
  have hinv : 2 / ε ^ 2 ≤ δ⁻¹ := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ (sq_pos_of_pos hε.1) hδ).mpr
    linarith only [hsmall]
  have hinvsq : 2 / ε ^ 2 = 2 * (ε⁻¹) ^ 2 := by ring
  rw [hinvsq] at hinv
  have hgap : ε⁻¹ < δ⁻¹ - 1 := by nlinarith only [hinv, hεinv]
  have hmargin : (ε⁻¹) ^ 2 ≤ δ⁻¹ - 1 := by nlinarith only [hinv, hεinv]
  let c := splittingStart T δ r + r ^ 2
  have hcstart : splittingStart T δ r < c := lt_add_of_pos_right _ (sq_pos_of_pos hr)
  have hct : c < t := by
    have hh := mul_lt_mul_of_pos_right hgap (sq_pos_of_pos hr)
    dsimp only [c, splittingStart] at ht ⊢
    nlinarith only [hh, ht.1]
  have hc : c ∈ Ioo (splittingStart T δ r) (splittingEnd T δ r) :=
    ⟨hcstart, hct.trans_le htδ.2⟩
  have htT : t < T := ht.2.trans_lt (splitting_time_order hε.1 hε.2 hr).2
  have htime : T - t ≤ ε⁻¹ * r ^ 2 := by
    dsimp only [splittingStart] at ht
    linarith only [ht.1]
  have hP : max 2 p - 1 ≤ ε⁻¹ := by
    apply sub_le_iff_le_add.mpr
    exact max_le (by linarith only [hεinv]) (by linarith only [hp.2])
  have hratio : max 2 p - 1 ≤ (T - c) / (T - t) := by
    apply (le_div_iff₀ (sub_pos.mpr htT)).mpr
    calc
      (max 2 p - 1) * (T - t) ≤ ε⁻¹ * (ε⁻¹ * r ^ 2) :=
        mul_le_mul hP htime (sub_pos.mpr htT).le (inv_pos.mpr hε.1).le
      _ ≤ (δ⁻¹ - 1) * r ^ 2 := by
        have hh := mul_le_mul_of_nonneg_right hmargin (sq_nonneg r)
        nlinarith only [hh]
      _ = T - c := by dsimp only [c, splittingStart]; ring
  have hb := hy.gradient_lp_sq_le_of_time_ratio hS hK hg ha hTb hflow hcarrier
    ⟨hδ, hδ1⟩ hr hc htδ hct hratio i
  have heq : δ * r ^ 2 / (c - splittingStart T δ r) = δ := by
    dsimp only [c]
    rw [add_sub_cancel_left]
    exact mul_div_cancel_right₀ _ (sq_pos_of_pos hr).ne'
  rwa [heq] at hb

end RicciFlow.Bamler.Structure

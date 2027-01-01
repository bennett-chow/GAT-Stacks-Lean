/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.GramForm
import RicciFlow.Bamler.Score.UnweightedProduction
import RicciFlow.Analysis.Heat.Evolving.L1Poincare
import RicciFlow.Geometry.Operator.Gradient.InnerHessian
import RicciFlow.LinearAlgebra.BilinearForm.EntrywiseBound
import RicciFlow.Analysis.Inequalities.FiniteSqrtProducts
import RicciFlow.MeasureTheory.Integral.SqrtProducts
import RicciFlow.MeasureTheory.Integral.CenteredTriangle
/-! # Canonical score Gram control

EntropyRevision iteration136, prop:canonical-score-gram. The exact same-kernel
mean/fluctuation argument proves 3 k delta + 2 sqrt(pi) k sqrt(k H), with actual
unweighted Hessian integral H. The plane need not be invariant under the Fisher
operator, and no pointwise gradient bound on the slab is assumed.
-/
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
  (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
  (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
namespace RicciFlow.Bamler.Score
include hK hg has hst htb
/-- Actual Hessian norms remain smooth on every physical spatial slice. -/
theorem canonicalHeatScoreHessianNormSq_slice_contMDiff (x : M) (v : TangentSpace I x)
    {r : ℝ} (hr : r ∈ Icc s t) :
    ContMDiff I 𝓘(ℝ) ∞ (canonicalHeatScoreHessianNormSq g K s t x v r) := by
  have hmap : ContMDiffOn I (𝓘(ℝ).prod I) ∞ (fun y : M => (r, y)) univ :=
    contMDiffOn_const.prodMk contMDiffOn_id
  have hcomp : ContMDiffOn I 𝓘(ℝ) ∞
      (Function.uncurry (canonicalHeatScoreHessianNormSq g K s t x v) ∘
        (fun y : M => (r, y))) univ :=
    (canonicalHeatScoreHessianNormSq_contMDiffOn hK hg has hst htb x v).comp hmap
      (fun _ _ => ⟨hr, mem_univ _⟩)
  exact contMDiffOn_univ.mp hcomp
end RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Score
include hK hg has hst htb hSR
/-- The normalized error of the mean Gram matrix is at most three times the trace budget. -/
theorem canonicalHeatScoreGram_mean_error_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (e : ι → TangentSpace I x)
    (hON : ∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0)
    {δ : ℝ} (hδ : (∑ i, (1 - kernelFisherForm hK has hst htb x (e i) (e i))) ≤ δ) :
    (1/(t-s)) * (∫ r in s..t, ∑ i, ∑ j,
      |(∫ y, canonicalHeatScoreGram g K s t x (e i) (e j) r y
        ∂conjugateKernelMeasure g K t x r) - if i = j then 1 else 0|) ≤
      3 * (Fintype.card ι : ℝ) * δ := by
  let A := kernelFisherEndomorphism hK has hst htb x
  let D : LinearMap.BilinForm ℝ (TangentSpace I x) := (metricFlatEquiv (g t) x).toLinearMap
  let C : LinearMap.BilinForm ℝ (TangentSpace I x) := D.compl₁₂ A A
  let m (r : ℝ) (i j : ι) := ∫ y, canonicalHeatScoreGram g K s t x (e i) (e j) r y
    ∂conjugateKernelMeasure g K t x r
  have hmc (i j : ι) : ContinuousOn (fun r => m r i j) (Icc s t) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x
      (fun r hr => ⟨has.trans hr.1, hr.2⟩) _
      (canonicalHeatScoreGram_continuousOn hK hg has hst htb x (e i) (e j))
  have hmi (i j : ι) : IntervalIntegrable (fun r => m r i j) volume s t :=
    canonicalHeatScoreGram_intervalIntegrable hK hg has hst htb x (e i) (e j)
  have hDC (v : TangentSpace I x) : C v v ≤ D v v :=
    (kernelFisherEndomorphism_bounds hK has hst htb hg hSR x v).2.1.trans
      (kernelFisherEndomorphism_bounds hK has hst htb hg hSR x v).2.2
  have hCs : C.IsSymm := ⟨fun v w => (g t).symm x _ _⟩
  have hDs : D.IsSymm := ⟨fun v w => (g t).symm x _ _⟩
  have hp (r : ℝ) (hr : r ∈ Icc s t) :
      (∑ i, ∑ j, |m r i j - if i = j then 1 else 0|) ≤
        (Fintype.card ι : ℝ) * ∑ i, (m r i i + 1 - 2*C (e i) (e i)) := by
    have hh := LinearMap.BilinForm.sum_abs_sub_le_of_common_lower
      (canonicalHeatScoreGramForm hK hg has hst htb x hr) D C
      ((canonicalHeatScoreGramForm_symm hK hg has hst htb x hr).sub hCs)
      (hDs.sub hCs)
      (fun v => canonicalHeatScoreGramForm_terminal_le hK hg has hst htb hSR x hr v)
      hDC e
    simpa only [canonicalHeatScoreGramForm_apply, D, LinearEquiv.coe_toLinearMap,
      metricFlatEquiv_apply, hON, ite_true] using hh
  have hci (i : ι) : IntervalIntegrable (fun r => m r i i + 1 - 2*C (e i) (e i))
      volume s t := ((hmi i i).add intervalIntegrable_const).sub intervalIntegrable_const
  have hleft : IntervalIntegrable (fun r => ∑ i, ∑ j,
      |m r i j - if i = j then 1 else 0|) volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst.le]
    exact continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _
      (fun j _ => ((hmc i j).sub continuousOn_const).abs))
  have hright : IntervalIntegrable (fun r => (Fintype.card ι : ℝ) *
      ∑ i, (m r i i + 1 - 2*C (e i) (e i))) volume s t :=
    by
      simpa only [Finset.sum_apply] using
        (IntervalIntegrable.sum Finset.univ (fun i _ => hci i)).const_mul (Fintype.card ι : ℝ)
  have hm := mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on hst.le hleft hright hp) (by positivity : 0 ≤ 1/(t-s))
  have he (i : ι) : (1/(t-s)) * (∫ r in s..t, m r i i + 1 - 2*C (e i) (e i)) =
      kernelFisherForm hK has hst htb x (e i) (e i) + 1 - 2*C (e i) (e i) := by
    rw [intervalIntegral.integral_sub ((hmi i i).add intervalIntegrable_const)
      intervalIntegrable_const, intervalIntegral.integral_add (hmi i i) intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    have ha := canonicalHeatScoreGram_average hK hg has hst htb x (e i) (e i)
    change (1/(t-s)) * (∫ r in s..t, m r i i) = _ at ha
    have ht : (1/(t-s))*(t-s) = 1 := by field_simp [(sub_pos.mpr hst).ne']
    calc
      _ = (1/(t-s)) * (∫ r in s..t, m r i i) +
          ((1/(t-s))*(t-s))*(1-2*C (e i) (e i)) := by ring
      _ = _ := by rw [ha, ht]; ring
  have hav : (1/(t-s)) * (∫ r in s..t, (Fintype.card ι : ℝ) *
      ∑ i, (m r i i + 1 - 2*C (e i) (e i))) =
      (Fintype.card ι : ℝ) * ∑ i,
        (kernelFisherForm hK has hst htb x (e i) (e i) + 1 - 2*C (e i) (e i)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun i _ => hci i)]
    rw [mul_left_comm, Finset.mul_sum]
    simp_rw [he]
  have ht (i : ι) :
      kernelFisherForm hK has hst htb x (e i) (e i) + 1 - 2*C (e i) (e i) ≤
        3 * (1 - kernelFisherForm hK has hst htb x (e i) (e i)) := by
    have hn := metric_inner_self_nonneg (g t) x (e i - A (e i))
    have hpair : (g t).inner x (e i) (A (e i)) =
        kernelFisherForm hK has hst htb x (e i) (e i) :=
      kernelFisherEndomorphism_pairing hK has hst htb x (e i) (e i)
    simp only [map_sub, sub_apply, (g t).symm x (A (e i)) (e i),
      hON i i, ite_true, hpair] at hn
    change _ ≤ 3*(1-_)
    change 0 ≤ 1 - _ - (_ - C (e i) (e i)) at hn
    linarith
  change (1/(t-s)) * (∫ r in s..t, ∑ i, ∑ j, |m r i j - if i = j then 1 else 0|) ≤ _
  rw [hav] at hm
  calc
    _ ≤ _ := hm
    _ ≤ (Fintype.card ι : ℝ) * ∑ i, 3*(1 - kernelFisherForm hK has hst htb x (e i) (e i)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ht i)) (Nat.cast_nonneg _)
    _ = 3 * (Fintype.card ι : ℝ) * ∑ i, (1 - kernelFisherForm hK has hst htb x (e i) (e i)) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hδ (by positivity)
end RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Score
include hK hg has hst htb hSR
/-- Sharp L1 Poincare controls spatial Gram fluctuation using actual Hessian and energy means. -/
theorem canonicalHeatScoreGram_fluctuation_le {ι : Type*} [Fintype ι]
    (x : M) (e : ι → TangentSpace I x) {r : ℝ} (hr : r ∈ Ico s t) :
    (∫ y, ∑ i, ∑ j, |canonicalHeatScoreGram g K s t x (e i) (e j) r y -
      ∫ z, canonicalHeatScoreGram g K s t x (e i) (e j) r z
        ∂conjugateKernelMeasure g K t x r| ∂conjugateKernelMeasure g K t x r) ≤
      2 * Real.sqrt Real.pi * (Fintype.card ι : ℝ) * Real.sqrt (t-r) *
        Real.sqrt (∫ y, ∑ i, canonicalHeatScoreHessianNormSq g K s t x (e i) r y
          ∂conjugateKernelMeasure g K t x r) *
        Real.sqrt (∫ y, ∑ i, canonicalHeatScoreGram g K s t x (e i) (e i) r y
          ∂conjugateKernelMeasure g K t x r) := by
  let μ := conjugateKernelMeasure g K t x r
  let := hK.isProbabilityMeasure_conjugate (has.trans hr.1) hr.2.le htb x
  let F (i j : ι) := canonicalHeatScoreGram g K s t x (e i) (e j) r
  let N (i j : ι) (y : M) := Real.sqrt ((g r).inner y
    (gradientFun (g r) (F i j) y) (gradientFun (g r) (F i j) y))
  let H (i : ι) := canonicalHeatScoreHessianNormSq g K s t x (e i) r
  let G (i : ι) := canonicalHeatScoreGram g K s t x (e i) (e i) r
  have hf (i j : ι) : ContMDiff I 𝓘(ℝ) ∞ (F i j) :=
    gradient_inner_contMDiff (g r)
      (canonicalHeatScore_slice_contMDiff hK has hst htb x (e i) ⟨hr.1, hr.2.le⟩)
      (canonicalHeatScore_slice_contMDiff hK has hst htb x (e j) ⟨hr.1, hr.2.le⟩)
  have hi {u : M → ℝ} (hu : Continuous u) : Integrable u μ :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn (i j : ι) : Continuous (N i j) := (normGradSqFun_contMDiff (g r) (hf i j)).continuous.sqrt
  have hh (i : ι) : Continuous (H i) :=
    (canonicalHeatScoreHessianNormSq_slice_contMDiff hK hg has hst htb x
      (e i) ⟨hr.1, hr.2.le⟩).continuous
  have hg' (i : ι) : Continuous (G i) := (hf i i).continuous
  have hH0 (i : ι) (y : M) : 0 ≤ H i y := canonicalHeatScoreHessianNormSq_nonneg _ _ _ _ _ _ _ _
  have hG0 (i : ι) (y : M) : 0 ≤ G i y := metric_inner_self_nonneg (g r) y _
  have hN (y : M) : (∑ i, ∑ j, N i j y) ≤
      2 * (Fintype.card ι : ℝ) * Real.sqrt (∑ i, H i y) * Real.sqrt (∑ i, G i y) := by
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
        gradient_inner_norm_le (g r)
          (canonicalHeatScore_slice_contMDiff hK has hst htb x (e i) ⟨hr.1, hr.2.le⟩)
          (canonicalHeatScore_slice_contMDiff hK has hst htb x (e j) ⟨hr.1, hr.2.le⟩) y))
    apply hb.trans
    simpa only [H, G, canonicalHeatScoreHessianNormSq, canonicalHeatScoreGram, mul_comm] using
      Real.sum_sum_sqrt_mul_add_le (fun i => H i y) (fun i => G i y)
        (fun i => hH0 i y) (fun i => hG0 i y)
  have hL (i j : ι) : (∫ y, |F i j y - ∫ z, F i j z ∂μ| ∂μ) ≤
      Real.sqrt (Real.pi * (t-r)) * ∫ y, N i j y ∂μ :=
    integral_abs_sub_integral_conjugateKernel_le_gradient_of_smooth hK hg
      (has.trans hr.1) hr.2 htb (hf i j)
      (fun q hq => hSR q ⟨hr.1.trans_lt hq.1, hq.2⟩) x
  have habs (i j : ι) : Integrable (fun y => |F i j y - ∫ z, F i j z ∂μ|) μ :=
    hi (((hf i j).continuous.sub continuous_const).abs)
  have hsumL : (∫ y, ∑ i, ∑ j, |F i j y - ∫ z, F i j z ∂μ| ∂μ) ≤
      Real.sqrt (Real.pi * (t-r)) * ∫ y, ∑ i, ∑ j, N i j y ∂μ := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => habs i j))]
    simp_rw [integral_finsetSum _ (fun j _ => habs _ j)]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi (hn i j)))]
    simp_rw [integral_finsetSum _ (fun j _ => hi (hn _ j))]
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hL i j))
  have hcontH : Continuous (fun y => ∑ i, H i y) := continuous_finsetSum _ (fun i _ => hh i)
  have hcontG : Continuous (fun y => ∑ i, G i y) := continuous_finsetSum _ (fun i _ => hg' i)
  have hsumN : (∫ y, ∑ i, ∑ j, N i j y ∂μ) ≤
      2*(Fintype.card ι : ℝ) *
        (Real.sqrt (∫ y, ∑ i, H i y ∂μ) * Real.sqrt (∫ y, ∑ i, G i y ∂μ)) := by
    calc
      _ ≤ ∫ y, 2*(Fintype.card ι : ℝ)*Real.sqrt (∑ i, H i y)*Real.sqrt (∑ i, G i y) ∂μ :=
        integral_mono (hi (continuous_finsetSum _ (fun i _ =>
          continuous_finsetSum _ (fun j _ => hn i j))))
          (hi ((continuous_const.mul hcontH.sqrt).mul hcontG.sqrt)) hN
      _ = 2*(Fintype.card ι : ℝ) * ∫ y, Real.sqrt (∑ i, H i y)*Real.sqrt (∑ i, G i y) ∂μ := by
        simp only [mul_assoc, integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (integral_sqrt_mul_sqrt_le (hi hcontH) (hi hcontG)
          (fun y => Finset.sum_nonneg (fun i _ => hH0 i y))
          (fun y => Finset.sum_nonneg (fun i _ => hG0 i y))) (by positivity)
  change (∫ y, ∑ i, ∑ j, |F i j y - ∫ z, F i j z ∂μ| ∂μ) ≤ _
  calc
    _ ≤ _ := hsumL
    _ ≤ _ := mul_le_mul_of_nonneg_left hsumN (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul Real.pi_pos.le]
      ring
end RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Score
include hK hg has hst htb
/-- Exact total canonical gradient energy is the scale times the Fisher trace. -/
theorem canonicalHeatScoreGram_trace_integral {ι : Type*} [Fintype ι]
    (x : M) (e : ι → TangentSpace I x) :
    (∫ r in s..t, ∫ y, ∑ i, canonicalHeatScoreGram g K s t x (e i) (e i) r y
      ∂conjugateKernelMeasure g K t x r) =
      (t-s) * ∑ i, kernelFisherForm hK has hst htb x (e i) (e i) := by
  have he (i : ι) :
      (∫ r in s..t, ∫ y, canonicalHeatScoreGram g K s t x (e i) (e i) r y
        ∂conjugateKernelMeasure g K t x r) =
        (t-s) * kernelFisherForm hK has hst htb x (e i) (e i) := by
    have hτ : (t-s)*(1/(t-s)) = 1 := by field_simp [(sub_pos.mpr hst).ne']
    calc
      _ = (t-s)*((1/(t-s)) * (∫ r in s..t, ∫ y,
          canonicalHeatScoreGram g K s t x (e i) (e i) r y
            ∂conjugateKernelMeasure g K t x r)) := by rw [← mul_assoc, hτ, one_mul]
      _ = _ := by rw [canonicalHeatScoreGram_average hK hg has hst htb]
  calc
    _ = ∫ r in s..t, ∑ i, ∫ y, canonicalHeatScoreGram g K s t x (e i) (e i) r y
        ∂conjugateKernelMeasure g K t x r := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hst.le] at hr
      exact integral_finsetSum _ (fun i _ =>
        integrable_canonicalHeatScoreGram hK hg has hst htb x (e i) (e i) hr)
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (fun i _ =>
        canonicalHeatScoreGram_intervalIntegrable hK hg has hst htb x (e i) (e i))]
      simp_rw [he, ← Finset.mul_sum]
end RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Score
include hK hg has hst htb hSR
/-- Full canonical Gram control, including empty families and zero Hessian integral. -/
theorem canonicalHeatScoreGram_control {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (e : ι → TangentSpace I x)
    (hON : ∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0)
    {δ : ℝ} (hδ : (∑ i, (1 - kernelFisherForm hK has hst htb x (e i) (e i))) ≤ δ) :
    (1/(t-s)) * (∫ r in s..t, ∫ y, ∑ i, ∑ j,
      |canonicalHeatScoreGram g K s t x (e i) (e j) r y - if i = j then 1 else 0|
        ∂conjugateKernelMeasure g K t x r) ≤
      3 * (Fintype.card ι : ℝ) * δ + 2 * Real.sqrt Real.pi * (Fintype.card ι : ℝ) *
        Real.sqrt ((Fintype.card ι : ℝ) *
          ∫ r in s..t, ∫ y, ∑ i, canonicalHeatScoreHessianNormSq g K s t x (e i) r y
            ∂conjugateKernelMeasure g K t x r) := by
  let ν (r : ℝ) := conjugateKernelMeasure g K t x r
  let m (r : ℝ) (i j : ι) := ∫ y, canonicalHeatScoreGram g K s t x (e i) (e j) r y ∂ν r
  let L (r : ℝ) := ∑ i, ∑ j, |m r i j - if i = j then 1 else 0|
  let A (r : ℝ) := ∫ y, ∑ i, canonicalHeatScoreHessianNormSq g K s t x (e i) r y ∂ν r
  let B (r : ℝ) := ∫ y, ∑ i, canonicalHeatScoreGram g K s t x (e i) (e i) r y ∂ν r
  let W (r : ℝ) := Real.sqrt (t-r)*Real.sqrt (A r)*Real.sqrt (B r)
  let c := 2*Real.sqrt Real.pi*(Fintype.card ι : ℝ)
  have hc : 0 ≤ c := by positivity
  have hτ := sub_pos.mpr hst
  have hAc : ContinuousOn A (Icc s t) := by
    apply hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x
      (fun r hr => ⟨has.trans hr.1, hr.2⟩)
    exact continuousOn_finsetSum _ (fun i _ =>
      (canonicalHeatScoreHessianNormSq_contMDiffOn hK hg has hst htb x (e i)).continuousOn)
  have hBc : ContinuousOn B (Icc s t) := by
    apply hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x
      (fun r hr => ⟨has.trans hr.1, hr.2⟩)
    exact continuousOn_finsetSum _ (fun i _ =>
      canonicalHeatScoreGram_continuousOn hK hg has hst htb x (e i) (e i))
  have hLc : ContinuousOn L (Icc s t) := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    apply ContinuousOn.abs
    apply ContinuousOn.sub _ continuousOn_const
    exact hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x
      (fun r hr => ⟨has.trans hr.1, hr.2⟩) _
      (canonicalHeatScoreGram_continuousOn hK hg has hst htb x (e i) (e j))
  have hA0 (r : ℝ) : 0 ≤ A r := integral_nonneg (fun y =>
    Finset.sum_nonneg (fun i _ => canonicalHeatScoreHessianNormSq_nonneg _ _ _ _ _ _ _ _))
  have hB0 (r : ℝ) : 0 ≤ B r := integral_nonneg (fun y =>
    Finset.sum_nonneg (fun i _ => metric_inner_self_nonneg (g r) y _))
  have henergy : (∫ r in s..t, B r) ≤ (Fintype.card ι : ℝ)*(t-s) := by
    change (∫ r in s..t, ∫ y, ∑ i, canonicalHeatScoreGram g K s t x (e i) (e i) r y ∂ν r) ≤ _
    rw [canonicalHeatScoreGram_trace_integral hK hg has hst htb]
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      kernelFisherForm_le_metric hK hg has hst htb hSR x (e i))
    simp only [hON, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hb
    exact (mul_le_mul_of_nonneg_left hb hτ.le).trans_eq (mul_comm _ _)
  have hWc : ContinuousOn W (Icc s t) :=
    ((continuousOn_const.sub continuousOn_id).sqrt.mul hAc.sqrt).mul hBc.sqrt
  have hWi : IntervalIntegrable W volume s t := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hst.le] using hWc
  have hLi : IntervalIntegrable L volume s t := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hst.le] using hLc
  have htime : (1/(t-s)) * (∫ r in s..t, W r) ≤
      Real.sqrt ((Fintype.card ι : ℝ) * ∫ r in s..t, A r) :=
    intervalIntegral.normalized_integral_sqrt_time_mul_le hst (Nat.cast_nonneg _)
      hAc hBc hA0 hB0 henergy
  have hmean : (1/(t-s)) * (∫ r in s..t, L r) ≤ 3*(Fintype.card ι : ℝ)*δ :=
    canonicalHeatScoreGram_mean_error_le hK hg has hst htb hSR x e hON hδ
  have hpoint (r : ℝ) (hr : r ∈ Ioo s t) :
      (∫ y, ∑ i, ∑ j,
        |canonicalHeatScoreGram g K s t x (e i) (e j) r y - if i = j then 1 else 0| ∂ν r) ≤
        L r + c*W r := by
    let := hK.isProbabilityMeasure_conjugate (has.trans hr.1.le) hr.2.le htb x
    have ht := finset_integral_abs_sub_le_centered_add (μ := ν r)
      (Finset.univ : Finset (ι × ι))
      (fun p => canonicalHeatScoreGram g K s t x (e p.1) (e p.2) r)
      (fun p => if p.1 = p.2 then 1 else 0)
      (fun p _ => integrable_canonicalHeatScoreGram hK hg has hst htb x
        (e p.1) (e p.2) ⟨hr.1.le, hr.2.le⟩)
    simp only [Fintype.sum_prod_type] at ht
    have hf := canonicalHeatScoreGram_fluctuation_le hK hg has hst htb hSR x e
      ⟨hr.1.le, hr.2⟩
    calc
      _ ≤ _ := ht
      _ ≤ _ := add_le_add_left hf (L r)
      _ = _ := by dsimp only [c, W, A, B, ν]; ring
  have hi := intervalIntegral.integral_mono_ae_restrict hst.le
    (canonicalHeatScoreGram_matrix_error_intervalIntegrable hK hg has hst htb x e
      (fun i j => if i = j then 1 else 0))
    (hLi.add (hWi.const_mul c))
    (by
      rw [← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hpoint r hr)
  have hnorm := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1/(t-s))
  calc
    _ ≤ (1/(t-s)) * (∫ r in s..t, L r) + c*((1/(t-s)) * (∫ r in s..t, W r)) := by
      convert hnorm using 1
      rw [intervalIntegral.integral_add hLi (hWi.const_mul c), intervalIntegral.integral_const_mul]
      ring
    _ ≤ 3*(Fintype.card ι : ℝ)*δ + c*Real.sqrt ((Fintype.card ι : ℝ) * ∫ r in s..t, A r) :=
      add_le_add hmean (mul_le_mul_of_nonneg_left htime hc)
    _ = _ := rfl
end RicciFlow.Bamler.Score

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingDimensionBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import RicciFlow.Analysis.Heat.Evolving.GradientHypercontractivity
import RicciFlow.MeasureTheory.Integral.L2Stability
import RicciFlow.MeasureTheory.Integral.PowerHolder
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import RicciFlow.Bamler.Structure.StrongSplittingGradientLp
import RicciFlow.Bamler.Structure.SplittingGramProbability
import RicciFlow.Analysis.InnerProductSpace.SimpleExteriorProductBound
import RicciFlow.Geometry.Operator.DifferentialCotangentGradient
import DifferentialGeometry.Geometry.Metric.MetricFiberData.Topology
import RicciFlow.MeasureTheory.Integral.SqrtProducts
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import RicciFlow.Analysis.Matrix.GramMomentInterpolation

import RicciFlow.Analysis.Heat.Evolving.KernelEvolutionLinear
import RicciFlow.Analysis.Heat.Evolving.KernelL1Contraction
import RicciFlow.Analysis.Heat.Evolving.HeatTestVariance
import RicciFlow.Analysis.Integration.Integral.SqrtProduct
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Real

import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Heat.Evolving.AbsoluteResidualIntegral
import RicciFlow.Analysis.Parabolic.WithinHeatResidual
import RicciFlow.Analysis.Parabolic.HeatResidualDifference

import RicciFlow.Geometry.Flow.RicciFlow.MixedHeatGradientResidual
import RicciFlow.Geometry.Flow.RicciFlow.ConjugateHeatGradientEnergy
import RicciFlow.Bamler.Structure.StrongSplittingHessianEnergy
import RicciFlow.Geometry.Operator.Gradient.PairingRegularity
/-! # Private original-data transformation estimates

The first stage supplies only the last-gradient target moment used in
Bamler III, arXiv:2009.03243v2, `Lem_transformation_estimates`,
`eq_hyp_cont_nab_yi`. The coordinates are used only on their original
closed heat band; the metric and kernel continue to the pole.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

private theorem transformation_last_gradient_target_moment :
  ∀ n : ℕ, ∀ η : ℝ, η ∈ Ioo (0 : ℝ) (1 / 10) →
    ∃ C b0 : ℝ, 0 < C ∧ 0 < b0 ∧
      ∀ γ : ℝ, γ ∈ Ioc (0 : ℝ) (1 / 10) →
      ∀ b : ℝ, 0 < b → b ≤ min b0 η →
      ∀ (E H M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [CompactSpace M] [I.Boundaryless],
      Module.finrank ℝ E = n →
      ∀ {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J),
      IsSolutionOn S → ∀ K : KernelFunction M,
      IsEvolvingHeatKernel S.base.metric (-(b⁻¹)) 0 K →
      MetricFamilyLocallySmoothOn S.base.metric (-(b⁻¹)) 0 →
      Ioo (-(b⁻¹)) 0 ⊆ J.regular → Icc (-(b⁻¹)) 0 ⊆ J.carrier →
      ∀ (p : M) (u : ℝ → M → ℝ),
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)
        (Icc (-(b⁻¹)) (-b) ×ˢ univ) →
      (∀ t ∈ Icc (-(b⁻¹)) (-b), ∀ x,
        HasDerivWithinAt (fun r => u r x) (sliceLaplacian S.base.metric t (u t) x)
          (Icc (-(b⁻¹)) (-b)) t) →
      (∀ t ∈ Icc (-(b⁻¹)) (-1),
        (∫ x, normGradSqFun (S.base.metric t) (u t) x
          ∂conjugateKernelMeasure S.base.metric K 0 p t) ≤ 10 * |t| ^ γ) →
      ∀ t ∈ Icc (-(η⁻¹)) (-η),
        (∫ x, Real.sqrt (normGradSqFun (S.base.metric t) (u t) x) ^
          (4 * (n + 1))
          ∂conjugateKernelMeasure S.base.metric K 0 p t) ≤ C := by
  intro n η hη
  let R : ℝ := 4 * ((n : ℝ) + 1) / η
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hRpos : 0 < R := div_pos (by positivity) hη.1
  have hR1 : 1 < R := by
    apply (lt_div_iff₀ hη.1).mpr
    linarith only [hη.2, hN]
  have hRinv : η⁻¹ < R := by
    simpa only [one_div, R] using
      (div_lt_div_iff_of_pos_right hη.1).mpr (show (1 : ℝ) < 4 * ((n : ℝ) + 1) by
        linarith only [hN])
  refine ⟨(10 * R) ^ (2 * (n + 1)), (2 * R)⁻¹, by positivity, by positivity, ?_⟩
  intro γ hγ b hb hsmall E H M _ _ _ _ I _ _ _ _ _ _ _hn J S hS K hK hg hflow _hcarrier
    p u hu hheat henergy t ht
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let g := S.base.metric
  let ν := fun r => conjugateKernelMeasure g K 0 p r
  let v := fun r x => Real.sqrt (normGradSqFun (g r) (u r) x)
  have hbη : b ≤ η := hsmall.trans (min_le_right _ _)
  have hbR : 2 * R ≤ b⁻¹ := by
    have hh := inv_anti₀ hb (hsmall.trans (min_le_left _ _))
    simpa only [inv_inv] using hh
  have has : -(b⁻¹) < -R := by linarith only [hbR, hRpos]
  have hst : -R < t := (neg_lt_neg hRinv).trans_le ht.1
  have ht0 : t < 0 := ht.2.trans_lt (neg_neg_of_pos hη.1)
  have hsub : Icc (-R) t ⊆ Icc (-(b⁻¹)) (-b) :=
    Icc_subset_Icc has.le (ht.2.trans (neg_le_neg hbη))
  have hsubo : Ioo (-R) t ⊆ Ioo (-(b⁻¹)) (-b) := by
    intro r hr
    exact ⟨has.trans hr.1, hr.2.trans_le (ht.2.trans (neg_le_neg hbη))⟩
  have hSR (r : ℝ) (hr : r ∈ Ioo (-R) 0) (x : M) (V : TangentSpace I x) :
      -2 * ricciTensor (g r) x V V ≤ deriv (fun q => (g q).inner x V V) r := by
    have hm := metricDerivAt S hS ⟨r, hflow ⟨has.trans hr.1, hr.2⟩⟩ x V V
    change HasDerivAt _ (-2 * metricRicciAt (g r) x (vec2 V V)) r at hm
    simpa only [SolutionOn.family_metric, metricRicciAt_apply_eq_ricciTensor] using hm.deriv.ge
  have hratio : 4 * ((n : ℝ) + 1) - 1 ≤ (0 - -R) / (0 - t) := by
    apply (le_div_iff₀ (sub_pos.mpr ht0)).mpr
    have hh := mul_le_mul (show 4 * ((n : ℝ) + 1) - 1 ≤
        4 * ((n : ℝ) + 1) by linarith) (show 0 - t ≤ η⁻¹ by linarith only [ht.1])
      (sub_pos.mpr ht0).le (by positivity : 0 ≤ 4 * ((n : ℝ) + 1))
    have he : 4 * ((n : ℝ) + 1) * η⁻¹ = R := by dsimp only [R]; ring
    simpa only [he, sub_neg_eq_add, zero_add] using hh
  have hhyper := heat_gradient_hypercontractivity hK hg has.le hst ht0 le_rfl u
    (hu.mono (prod_mono hsub Subset.rfl))
    (fun r hr x => (hheat r (hsub (Ioo_subset_Icc_self hr)) x).hasDerivAt
      (Icc_mem_nhds (hsubo hr).1 (hsubo hr).2)) hSR
    (q := 2) (p := 4 * ((n : ℝ) + 1)) (by norm_num)
    (by linarith only [hN]) (by simpa only [show (2 : ℝ) - 1 = 1 from by norm_num,
      div_one] using hratio) p
  have hvc (r : ℝ) (hr : r ∈ Icc (-(b⁻¹)) (-b)) : Continuous (v r) := by
    have hur : ContMDiff I 𝓘(ℝ) ∞ (u r) := contMDiffOn_univ.mp
      (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun x _ => ⟨hr, mem_univ x⟩))
    exact (normGradSqFun_contMDiff (g r) hur).continuous.sqrt
  have hsband : -R ∈ Icc (-(b⁻¹)) (-b) := hsub ⟨le_rfl, hst.le⟩
  have htband : t ∈ Icc (-(b⁻¹)) (-b) := hsub ⟨hst.le, le_rfl⟩
  let := hK.isProbabilityMeasure_conjugate has.le (by linarith only [hRpos]) le_rfl p
  let := hK.isProbabilityMeasure_conjugate (has.le.trans hst.le) ht0.le le_rfl p
  have hsmem : MemLp (v (-R)) 2 (ν (-R)) :=
    (hvc (-R) hsband).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htmem : MemLp (v t) (ENNReal.ofReal (4 * ((n : ℝ) + 1))) (ν t) :=
    (hvc t htband).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Finiteness is derived separately from the totalized seminorm identity.
  have htpow : Integrable (fun x => v t x ^ (4 * (n + 1))) (ν t) :=
    ((hvc t htband).pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl2 : (lpNorm (v (-R)) 2 (ν (-R))) ^ 2 =
      ∫ x, normGradSqFun (g (-R)) (u (-R)) x ∂ν (-R) := by
    rw [lpNorm_two_sq_eq_integral_sq hsmem.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with x
    exact Real.sq_sqrt (normGradSqFun_nonneg (g (-R)) (u (-R)) x)
  have hearly := henergy (-R) ⟨has.le, by linarith only [hR1]⟩
  have hγ1 : γ ≤ 1 := hγ.2.trans (by norm_num)
  have hbound : (lpNorm (v (-R)) 2 (ν (-R))) ^ 2 ≤ 10 * R := by
    rw [hl2]
    change (∫ x, normGradSqFun (S.base.metric (-R)) (u (-R)) x
      ∂conjugateKernelMeasure S.base.metric K 0 p (-R)) ≤ 10 * R
    calc
      _ ≤ 10 * |-R| ^ γ := hearly
      _ ≤ 10 * R := by
        rw [abs_neg, abs_of_pos hRpos]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hR1.le hγ1) (by norm_num)
  have hnorm : lpNorm (v t) (ENNReal.ofReal (4 * ((n : ℝ) + 1))) (ν t) ≤
      lpNorm (v (-R)) 2 (ν (-R)) := by
    simpa only [ENNReal.ofReal_ofNat] using hhyper
  have hint : (lpNorm (v t) (ENNReal.ofReal (4 * ((n : ℝ) + 1))) (ν t)) ^
      (4 * (n + 1)) = ∫ x, v t x ^ (4 * (n + 1)) ∂ν t := by
    have hh := lpNorm_rpow_eq_integral_of_nonneg htmem.aestronglyMeasurable
      (fun x => Real.sqrt_nonneg (normGradSqFun (g t) (u t) x))
      (show 0 < 4 * ((n : ℝ) + 1) by positivity)
    have he : 4 * ((n : ℝ) + 1) = ((4 * (n + 1) : ℕ) : ℝ) := by norm_cast
    simpa only [he, Real.rpow_natCast] using hh
  change (∫ x, v t x ^ (4 * (n + 1)) ∂ν t) ≤ (10 * R) ^ (2 * (n + 1))
  rw [← hint]
  calc
    _ ≤ (lpNorm (v (-R)) 2 (ν (-R))) ^ (4 * (n + 1)) :=
      pow_le_pow_left₀ lpNorm_nonneg hnorm _
    _ = ((lpNorm (v (-R)) 2 (ν (-R))) ^ 2) ^ (2 * (n + 1)) := by
      rw [← pow_mul]
      congr 1
      omega
    _ ≤ (10 * R) ^ (2 * (n + 1)) := pow_le_pow_left₀ (sq_nonneg _) hbound _

end RicciFlow.Bamler.Structure

/-! The second stage proves only the fixed initial-time centered determinant and
mixed Gram moments in `eq_h_3_2_T`. All constants below are chosen from the
ambient dimension before the target band and initial time. No transport of
iterated differential forms or weak exterior evolution is used. -/

namespace RicciFlow.Bamler.Structure
open scoped BigOperators RealInnerProductSpace

/-- A coarse zero-safe product bound, with the empty family handled directly. -/
private theorem initial_prod_le_one_add_sum_pow {m N : ℕ} (hm : m ≤ N)
    (f : Fin m → ℝ) (h0 : ∀ i, 0 ≤ f i) :
    (∏ i, f i) ≤ 1 + ∑ i, f i ^ N := by
  classical
  by_cases hm0 : m = 0
  · subst m
    simp
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ f hne
  by_cases hj1 : f j ≤ 1
  · have hp : (∏ i, f i) ≤ 1 := by
      calc
        _ ≤ ∏ _i : Fin m, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => h0 i) (fun i hi => (hj i hi).trans hj1)
        _ = 1 := by simp
    exact hp.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => pow_nonneg (h0 i) _)))
  · have hj1' : 1 ≤ f j := (lt_of_not_ge hj1).le
    have hp : (∏ i, f i) ≤ (f j) ^ m := by
      calc
        _ ≤ ∏ _i : Fin m, f j :=
          Finset.prod_le_prod₀ (fun i _ => h0 i) hj
        _ = _ := by simp
    have hs : f j ^ N ≤ ∑ i, f i ^ N :=
      Finset.single_le_sum (fun i _ => pow_nonneg (h0 i) N) (Finset.mem_univ j)
    exact (hp.trans ((pow_le_pow_right₀ hj1' hm).trans hs)).trans
      (le_add_of_nonneg_left zero_le_one)

private theorem initial_product_moment_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {m N q : ℕ} (hm : m ≤ N) (f : Fin m → X → ℝ)
    (hf : ∀ i, Continuous (f i)) (h0 : ∀ i x, 0 ≤ f i x)
    {A : ℝ} (hA : ∀ i, (∫ x, f i x ^ (q * N) ∂μ) ≤ A) :
    (∫ x, (∏ i, f i x) ^ q ∂μ) ≤ 1 + m * A := by
  have hi (i : Fin m) : Integrable (fun x => f i x ^ (q * N)) μ :=
    ((hf i).pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpi : Integrable (fun x => (∏ i, f i x) ^ q) μ :=
    ((continuous_finsetProd _ (fun i _ => hf i)).pow q).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ x, 1 + ∑ i, f i x ^ (q * N) ∂μ := by
      apply integral_mono hpi ((integrable_const 1).add (integrable_finsetSum _ (fun i _ => hi i)))
      intro x
      change (∏ i, f i x) ^ q ≤ 1 + ∑ i, f i x ^ (q * N)
      have hh := initial_prod_le_one_add_sum_pow hm (fun i => f i x ^ q)
        (fun i => pow_nonneg (h0 i x) q)
      simpa only [← Finset.prod_pow, ← pow_mul] using hh
    _ = 1 + ∑ i, ∫ x, f i x ^ (q * N) ∂μ := by
      rw [integral_add (integrable_const 1) (integrable_finsetSum _ (fun i _ => hi i)),
        integral_finsetSum _ (fun i _ => hi i)]
      simp
    _ ≤ 1 + m * A := by
      have hh := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hA i)
      simpa using add_le_add_left hh 1

/-- Pointwise Hadamard through the canonical cotangent Hilbert structure. -/
private theorem initial_gradient_gram_le_product
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) {k : ℕ} (f : Fin k → M → ℝ) (x : M) :
    Real.sqrt (Matrix.of (fun i j => g.inner x (gradientFun g (f i) x)
      (gradientFun g (f j) x))).det ≤
      ∏ i, Real.sqrt (normGradSqFun g (f i) x) := by
  let D := cotangentMetricData (I := I) g x
  let : NormedAddCommGroup (Tensor0SSpace 1 I x) := D.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (Tensor0SSpace 1 I x) := D.toInnerProductSpaceOfTopology
  have hn (i : Fin k) : ‖differential1FormFun (I := I) (f i) x‖ =
      Real.sqrt (normGradSqFun g (f i) x) := by
    rw [norm_eq_sqrt_real_inner]
    exact congrArg Real.sqrt (differential1FormFun_sharp_inner_apply g (f i) (f i) x).2.1
  have hg : Matrix.gram ℝ (fun i => differential1FormFun (I := I) (f i) x) =
      Matrix.of (fun i j => g.inner x (gradientFun g (f i) x) (gradientFun g (f j) x)) := by
    ext i j
    exact (differential1FormFun_sharp_inner_apply g (f i) (f j) x).2.1
  have hh := exteriorPower.norm_ιMulti_le_prod_norm k
    (fun i => differential1FormFun (I := I) (f i) x)
  rwa [exteriorPower.norm_ιMulti_eq_sqrt_det_gram, hg,
    Finset.prod_congr rfl (fun i _ => hn i)] at hh

private theorem initial_holder_three_halves {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f v : X → ℝ} (hf : Continuous f) (hv : Continuous v)
    (hf0 : ∀ x, 0 ≤ f x) (hv0 : ∀ x, 0 ≤ v x)
    {B D : ℝ} (hB : 1 ≤ B)
    (hf6 : (∫ x, f x ^ 6 ∂μ) ≤ B) (hv2 : (∫ x, v x ^ 2 ∂μ) ≤ D) :
    (∫ x, (f x * v x) ^ (3 / 2 : ℝ) ∂μ) ≤ B * D ^ (3 / 4 : ℝ) := by
  have hfm : MemLp (fun x => f x ^ (3 / 2 : ℝ)) (ENNReal.ofReal 4) μ :=
    (hf.rpow_const (fun _ => Or.inr (by norm_num))).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hvm : MemLp (fun x => v x ^ (3 / 2 : ℝ)) (ENNReal.ofReal (4 / 3 : ℝ)) μ :=
    (hv.rpow_const (fun _ => Or.inr (by norm_num))).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg
    (show Real.HolderConjugate 4 (4 / 3 : ℝ) by constructor <;> norm_num)
    (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (hf0 x) _))
    (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (hv0 x) _)) hfm hvm
  have he1 (x : X) : (f x ^ (3 / 2 : ℝ)) ^ (4 : ℝ) = f x ^ 6 := by
    rw [← Real.rpow_mul (hf0 x)]
    norm_num
  have he2 (x : X) : (v x ^ (3 / 2 : ℝ)) ^ (4 / 3 : ℝ) = v x ^ 2 := by
    rw [← Real.rpow_mul (hv0 x)]
    norm_num
  simp_rw [he1, he2] at hh
  have hprod : (fun x => (f x * v x) ^ (3 / 2 : ℝ)) =
      (fun x => f x ^ (3 / 2 : ℝ) * v x ^ (3 / 2 : ℝ)) := by
    funext x
    exact Real.mul_rpow (hf0 x) (hv0 x)
  rw [hprod]
  apply hh.trans
  have hfint : 0 ≤ ∫ x, f x ^ 6 ∂μ := integral_nonneg (fun x => pow_nonneg (hf0 x) _)
  have hvint : 0 ≤ ∫ x, v x ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  have hbroot : B ^ (1 / 4 : ℝ) ≤ B := Real.rpow_le_self_of_one_le hB (by norm_num)
  have hb := mul_le_mul ((Real.rpow_le_rpow hfint hf6 (by norm_num : 0 ≤ (1 / 4 : ℝ))).trans hbroot)
    (Real.rpow_le_rpow hvint hv2 (by norm_num : 0 ≤ (3 / 4 : ℝ)))
    (Real.rpow_nonneg hvint _) (by linarith only [hB])
  convert hb using 1
  norm_num

end RicciFlow.Bamler.Structure

namespace RicciFlow.Bamler.Structure
open scoped BigOperators

/-- The empty-prefix initial estimate uses probability norm monotonicity. -/
private theorem initial_probability_three_halves
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {v : X → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x)
    {D : ℝ} (hv2 : (∫ x, v x ^ 2 ∂μ) ≤ D) :
    (∫ x, v x ^ (3 / 2 : ℝ) ∂μ) ≤ D ^ (3 / 4 : ℝ) := by
  have hm : MemLp v 2 μ := hv.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun x => v x ^ (3 / 2 : ℝ)) μ :=
    (hv.rpow_const (fun _ => Or.inr (by norm_num))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hn := lpNorm_mono_exponent_of_memLp hm
    (show ENNReal.ofReal (3 / 2 : ℝ) ≤ 2 by norm_num)
  rw [← lpNorm_rpow_eq_integral_of_nonneg hv.aestronglyMeasurable hv0
    (by norm_num : 0 < (3 / 2 : ℝ))]
  have hL2 := lpNorm_two_sq_eq_integral_sq hm.aestronglyMeasurable
  calc
    _ ≤ (lpNorm v 2 μ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow lpNorm_nonneg hn (by norm_num)
    _ = ((lpNorm v 2 μ) ^ 2) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul lpNorm_nonneg]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (sq_nonneg _) (hL2.trans_le hv2) (by norm_num)

private theorem initial_center_three_halves_le {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) :
    |s - a| ^ (3 / 2 : ℝ) ≤ s ^ (3 / 2 : ℝ) + a ^ (3 / 2 : ℝ) := by
  have hb : |s - a| ≤ max s a := by
    apply abs_le.mpr
    constructor <;> linarith only [le_max_left s a, le_max_right s a, hs, ha]
  have hh := Real.rpow_le_rpow (abs_nonneg (s - a)) hb (by norm_num : 0 ≤ (3 / 2 : ℝ))
  rcases le_total s a with h | h
  · rw [max_eq_right h] at hh
    exact hh.trans (le_add_of_nonneg_left (Real.rpow_nonneg hs _))
  · rw [max_eq_left h] at hh
    exact hh.trans (le_add_of_nonneg_right (Real.rpow_nonneg ha _))

end RicciFlow.Bamler.Structure

namespace RicciFlow.Bamler.Structure
open scoped BigOperators

/-- Both moments at the actual time `-Tlarge`, with a dimension-only constant. -/
private theorem transformation_initial_mixed_moment :
  ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ η : ℝ, η ∈ Ioo (0 : ℝ) (1 / 10) →
    ∀ Tlarge : ℝ, 2 * η⁻¹ < Tlarge →
    ∃ b0 : ℝ, 0 < b0 ∧
      ∀ γ : ℝ, γ ∈ Ioc (0 : ℝ) (1 / 10) →
      ∀ b : ℝ, 0 < b → b ≤ min b0 η →
      ∀ (E H M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [CompactSpace M] [I.Boundaryless],
      Module.finrank ℝ E = n →
      ∀ {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J),
      IsSolutionOn S → ∀ K : KernelFunction M,
      IsEvolvingHeatKernel S.base.metric (-(b⁻¹)) 0 K →
      MetricFamilyLocallySmoothOn S.base.metric (-(b⁻¹)) 0 →
      Ioo (-(b⁻¹)) 0 ⊆ J.regular → Icc (-(b⁻¹)) 0 ⊆ J.carrier →
      ∀ (p : M) (m : ℕ), m ≤ n →
      ∀ y : Fin (m + 1) → ℝ → M → ℝ,
      (∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i))
        (Icc (-(b⁻¹)) (-b) ×ˢ univ)) →
      (∀ i t, t ∈ Icc (-(b⁻¹)) (-b) → ∀ x,
        HasDerivWithinAt (fun r => y i r x) (sliceLaplacian S.base.metric t (y i t) x)
          (Icc (-(b⁻¹)) (-b)) t) →
      IsStrongSplittingMap S.base.metric K 0 b 1 p (fun i : Fin m => y i.castSucc) →
      (∀ t ∈ Icc (-(b⁻¹)) (-1),
        (∫ x, normGradSqFun (S.base.metric t) (y (Fin.last m) t) x
          ∂conjugateKernelMeasure S.base.metric K 0 p t) ≤ 10 * |t| ^ γ) →
      let ν := fun t => conjugateKernelMeasure S.base.metric K 0 p t
      let G := fun t x i j => (S.base.metric t).inner x
        (gradientFun (S.base.metric t) (y i t) x)
        (gradientFun (S.base.metric t) (y j t) x)
      let w := fun t x => Real.sqrt (Matrix.det (G t x))
      let a := (η⁻¹ - η)⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, w t x ∂ν t
      ((η⁻¹ - η)⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
        G t x (Fin.last m) (Fin.last m) ∂ν t) = 1 →
      (∫ x, |w (-Tlarge) x - a| ^ (3 / 2 : ℝ) ∂ν (-Tlarge)) ≤
        C * Tlarge ^ (3 * γ / 4) ∧
      ∀ i : Fin m,
        (∫ x, |G (-Tlarge) x i.castSucc (Fin.last m)| ^ (3 / 2 : ℝ)
          ∂ν (-Tlarge)) ≤ C * Tlarge ^ (3 * γ / 4) := by
  intro n
  let N := n + 1
  let B : ℝ := 1 + ((n : ℝ) + 1) * (2 : ℝ) ^ (3 * N)
  have hB : 1 ≤ B := by
    dsimp only [B]
    exact le_add_of_nonneg_right (by positivity)
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  refine ⟨100 * B ^ 2, by positivity, ?_⟩
  intro η hη Tlarge hT
  have hη1 : η < 1 := hη.2.trans (by norm_num)
  have hηinv : 1 < η⁻¹ := (one_lt_inv₀ hη.1).mpr hη1
  have hT1 : 1 < Tlarge := by linarith only [hT, hηinv]
  have hT0 : 0 < Tlarge := zero_lt_one.trans hT1
  let θ : ℝ := min η (min (2 * Tlarge)⁻¹ (6 * ((n : ℝ) + 1))⁻¹)
  have hθ0 : 0 < θ := by
    exact lt_min hη.1 (lt_min (inv_pos.mpr (mul_pos (by norm_num) hT0))
      (inv_pos.mpr (by positivity)))
  have hθη : θ ≤ η := min_le_left _ _
  have hθ1 : θ < 1 := hθη.trans_lt hη1
  have hθT : θ ≤ (2 * Tlarge)⁻¹ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hθN : θ ≤ (6 * ((n : ℝ) + 1))⁻¹ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hθinvT : 2 * Tlarge ≤ θ⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hθ0 hθT
  have hθinvN : 6 * ((n : ℝ) + 1) ≤ θ⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hθ0 hθN
  refine ⟨min (θ ^ 2 / 2) Tlarge⁻¹, by positivity, ?_⟩
  intro γ hγ b hb hsmall E H M _ _ _ _ I _ _ _ _ _ _ hn J S hS K hK hg hflow hcarrier
    p m hmn y hy hheat hsplit henergy
  classical
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K 0 p t
  let G : ℝ → M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun t x i j =>
    (g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x)
  let w := fun t x => Real.sqrt (G t x).det
  let a := (η⁻¹ - η)⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, w t x ∂ν t
  let v := fun i t x => Real.sqrt (normGradSqFun (g t) (y i t) x)
  let P := fun t x => ∏ i : Fin m, v i.castSucc t x
  change ((η⁻¹ - η)⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
    G t x (Fin.last m) (Fin.last m) ∂ν t) = 1 →
    (∫ x, |w (-Tlarge) x - a| ^ (3 / 2 : ℝ) ∂ν (-Tlarge)) ≤
      100 * B ^ 2 * Tlarge ^ (3 * γ / 4) ∧
    ∀ i : Fin m, (∫ x, |G (-Tlarge) x i.castSucc (Fin.last m)| ^ (3 / 2 : ℝ)
      ∂ν (-Tlarge)) ≤ 100 * B ^ 2 * Tlarge ^ (3 * γ / 4)
  intro hmean
  have hbη : b ≤ η := hsmall.trans (min_le_right _ _)
  have hbθ : b ≤ θ ^ 2 / 2 :=
    (hsmall.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hbT : b ≤ Tlarge⁻¹ :=
    (hsmall.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hb1 : b < 1 := hbη.trans_lt hη1
  have hbθ' : b ≤ θ := by nlinarith only [hbθ, hθ0, hθ1]
  have hTb : Tlarge ≤ b⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hb hbT
  have hbandθ : Icc (-θ⁻¹) (-θ) ⊆ Icc (-(b⁻¹)) (-b) :=
    Icc_subset_Icc (neg_le_neg (inv_anti₀ hb hbθ')) (neg_le_neg hbθ')
  have hbandη : Icc (-η⁻¹) (-η) ⊆ Icc (-θ⁻¹) (-θ) :=
    Icc_subset_Icc (neg_le_neg (inv_anti₀ hθ0 hθη)) (neg_le_neg hθη)
  have htime : -Tlarge ∈ Icc (-θ⁻¹) (-θ) := by
    constructor <;> linarith only [hθinvT, hθη, hη1, hT1]
  have hvc (i : Fin (m + 1)) (t : ℝ) (ht : t ∈ Icc (-(b⁻¹)) (-b)) :
      Continuous (v i t) := by
    have hu : ContMDiff I 𝓘(ℝ) ∞ (y i t) := contMDiffOn_univ.mp
      ((hy i).comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun x _ => ⟨ht, mem_univ x⟩))
    exact (normGradSqFun_contMDiff (g t) hu).continuous.sqrt
  have hprob (t : ℝ) (ht : t ∈ Icc (-(b⁻¹)) (-b)) : IsProbabilityMeasure (ν t) :=
    hK.isProbabilityMeasure_conjugate ht.1
      (ht.2.trans (neg_nonpos.mpr hb.le)) le_rfl p
  have hprefix (t : ℝ) (ht : t ∈ Icc (-θ⁻¹) (-θ))
      (q : ℕ) (hq0 : 0 < q) (hq : q ≤ 3 * N) (i : Fin m) :
      (∫ x, v i.castSucc t x ^ (2 * q) ∂ν t) ≤ (2 : ℝ) ^ q := by
    let := hprob t (hbandθ ht)
    have hi := hsplit.gradient_lp_sq_le_on_epsilon_band hS hK hg
      (by simp [splittingStart]) le_rfl
      (by simpa [splittingStart] using hflow)
      (by simpa [splittingStart, splittingEnd] using
        (Icc_subset_Icc le_rfl (neg_nonpos.mpr hb.le)).trans hcarrier)
      hb ⟨hθ0, hθ1⟩ hbθ (by norm_num : (0 : ℝ) < 1)
      (by simpa [splittingStart, splittingEnd] using ht)
      (show 2 * (q : ℝ) ∈ Icc (1 : ℝ) θ⁻¹ from
        ⟨by exact_mod_cast (show 1 ≤ 2 * q by omega), by
          have hq' : (q : ℝ) ≤ 3 * ((n : ℝ) + 1) := by exact_mod_cast hq
          linarith only [hq', hθinvN]⟩) i
    have hc := hvc i.castSucc t (hbandθ ht)
    have hm : MemLp (v i.castSucc t) (ENNReal.ofReal (2 * (q : ℝ))) (ν t) :=
      hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    -- Actual finiteness is proved before using the totalized real seminorm identity.
    have hfinite : Integrable (fun x => v i.castSucc t x ^ (2 * q)) (ν t) :=
      (hc.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have he : 2 * (q : ℝ) = ((2 * q : ℕ) : ℝ) := by norm_cast
    have hint := lpNorm_rpow_eq_integral_of_nonneg hm.aestronglyMeasurable
      (fun x => Real.sqrt_nonneg _) (by positivity : 0 < 2 * (q : ℝ))
    simp only [he, Real.rpow_natCast] at hint
    rw [he] at hi
    rw [← hint, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (hi.trans (show 1 + b ≤ 2 by linarith only [hb1])) q
  have hPmoment (q : ℕ) (hq : q = 2 ∨ q = 6)
      (t : ℝ) (ht : t ∈ Icc (-θ⁻¹) (-θ)) :
      (∫ x, P t x ^ q ∂ν t) ≤ B := by
    let := hprob t (hbandθ ht)
    have hN0 : 0 < N := by dsimp only [N]; omega
    have hA (i : Fin m) : (∫ x, v i.castSucc t x ^ (q * N) ∂ν t) ≤
        (2 : ℝ) ^ (3 * N) := by
      rcases hq with rfl | rfl
      · exact (hprefix t ht N hN0 (by omega) i).trans
          (pow_le_pow_right₀ (by norm_num) (by omega))
      · simpa only [show 6 * N = 2 * (3 * N) by omega] using
          hprefix t ht (3 * N) (by omega) le_rfl i
    have hh := initial_product_moment_le (Nat.le_succ_of_le hmn)
      (fun i : Fin m => v i.castSucc t) (fun i => hvc i.castSucc t (hbandθ ht))
      (fun i x => Real.sqrt_nonneg _) hA
    change (∫ x, P t x ^ q ∂ν t) ≤ 1 + m * (2 : ℝ) ^ (3 * N) at hh
    apply hh.trans
    dsimp only [B]
    have hm' : (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hmn
    nlinarith only [mul_le_mul_of_nonneg_right hm' (show 0 ≤ (2 : ℝ) ^ (3 * N) by positivity)]
  have hWle (t : ℝ) (x : M) : w t x ≤ P t x * v (Fin.last m) t x := by
    have hh := initial_gradient_gram_le_product (g t) (fun i => y i t) x
    have he : Matrix.of (fun i j => (g t).inner x
        (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x)) = G t x := by
      ext i j
      rfl
    rw [he] at hh
    simpa only [Fin.prod_univ_castSucc, w, v, P] using hh
  have hpc (t : ℝ) (ht : t ∈ Icc (-(b⁻¹)) (-b)) : Continuous (P t) :=
    continuous_finsetProd _ (fun i _ => hvc i.castSucc t ht)
  have hP0 (t : ℝ) (x : M) : 0 ≤ P t x :=
    Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _)
  let := hprob (-Tlarge) (hbandθ htime)
  have hv2 : (∫ x, v (Fin.last m) (-Tlarge) x ^ 2 ∂ν (-Tlarge)) ≤
      10 * Tlarge ^ γ := by
    have he := henergy (-Tlarge) ⟨neg_le_neg hTb, by linarith only [hT1]⟩
    simpa only [v, Real.sq_sqrt (normGradSqFun_nonneg _ _ _), abs_neg,
      abs_of_pos hT0] using he
  have hscale : (10 * Tlarge ^ γ) ^ (3 / 4 : ℝ) ≤ 10 * Tlarge ^ (3 * γ / 4) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hT0.le _),
      ← Real.rpow_mul hT0.le]
    have hh : (10 : ℝ) ^ (3 / 4 : ℝ) ≤ 10 :=
      Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    have he : γ * (3 / 4 : ℝ) = 3 * γ / 4 := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hT0.le _)
  have hraw : (∫ x, w (-Tlarge) x ^ (3 / 2 : ℝ) ∂ν (-Tlarge)) ≤
      10 * B * Tlarge ^ (3 * γ / 4) := by
    have hGc : Continuous (G (-Tlarge)) := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      have hh := gradient_pairing_continuousOn_family g
        (hg.contMDiffOn.mono (prod_mono
          (Icc_subset_Icc le_rfl (neg_nonpos.mpr hb.le)) Subset.rfl)) (y i) (y j) (hy i) (hy j)
      exact hh.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hbandθ htime, mem_univ _⟩)
    have hwc : Continuous (w (-Tlarge)) := hGc.matrix_det.sqrt
    have hwi : Integrable (fun x => w (-Tlarge) x ^ (3 / 2 : ℝ)) (ν (-Tlarge)) :=
      (hwc.rpow_const
        (fun _ => Or.inr (by norm_num : 0 ≤ (3 / 2 : ℝ)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hbound : (∫ x, w (-Tlarge) x ^ (3 / 2 : ℝ) ∂ν (-Tlarge)) ≤
        B * (10 * Tlarge ^ γ) ^ (3 / 4 : ℝ) := by
      -- The empty prefix uses the direct probability argument, without product Hölder.
      by_cases hm0 : m = 0
      · have hmono : (∫ x, w (-Tlarge) x ^ (3 / 2 : ℝ) ∂ν (-Tlarge)) ≤
            ∫ x, v (Fin.last m) (-Tlarge) x ^ (3 / 2 : ℝ) ∂ν (-Tlarge) := by
          apply integral_mono hwi
            (((hvc (Fin.last m) (-Tlarge) (hbandθ htime)).rpow_const
              (fun _ => Or.inr (by norm_num))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
          intro x
          apply Real.rpow_le_rpow (Real.sqrt_nonneg _) _ (by norm_num)
          have hPeq : P (-Tlarge) x = 1 := by
            apply Finset.prod_eq_one
            intro i _
            have hi := i.isLt
            omega
          simpa only [hPeq, one_mul] using hWle (-Tlarge) x
        have hh := initial_probability_three_halves (hvc (Fin.last m) (-Tlarge) (hbandθ htime))
          (fun x => Real.sqrt_nonneg _) hv2
        exact (hmono.trans hh).trans (le_mul_of_one_le_left (by positivity) hB)
      · have hh := initial_holder_three_halves (hpc (-Tlarge) (hbandθ htime))
          (hvc (Fin.last m) (-Tlarge) (hbandθ htime)) (hP0 (-Tlarge))
          (fun x => Real.sqrt_nonneg _) hB (hPmoment 6 (Or.inr rfl) (-Tlarge) htime) hv2
        apply le_trans _ hh
        apply integral_mono hwi
          ((((hpc (-Tlarge) (hbandθ htime)).mul
            (hvc (Fin.last m) (-Tlarge) (hbandθ htime))).rpow_const
            (fun _ => Or.inr (by norm_num))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
        intro x
        exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (hWle (-Tlarge) x) (by norm_num)
    calc
      _ ≤ _ := hbound
      _ ≤ B * (10 * Tlarge ^ (3 * γ / 4)) :=
        mul_le_mul_of_nonneg_left hscale (by linarith only [hB])
      _ = _ := by ring
  -- Normalize the same actual kernel slab; the supplied last diagonal mean is exactly one.
  let L := η⁻¹ - η
  let μ := (RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume.slabVolume
    g (-(η⁻¹)) (-η)).withDensity
      (fun z => ENNReal.ofReal (K p 0 z.2 z.1 / L))
  let G₀ : ℝ × M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    (RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume.slab
      (M := M) (-(η⁻¹)) (-η)).indicator (fun z => G z.1 z.2)
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ → ℝ :=
    fun A => ∏ i : Fin m, Real.sqrt (A i.castSucc i.castSucc)
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ → ℝ :=
    fun A => Real.sqrt (A (Fin.last m) (Fin.last m))
  have hQc : Continuous Q := continuous_finsetProd _
    (fun i _ => ((continuous_apply i.castSucc).comp (continuous_apply i.castSucc)).sqrt)
  have hRc : Continuous R :=
    ((continuous_apply (Fin.last m)).comp (continuous_apply (Fin.last m))).sqrt
  have hQ0 (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : 0 ≤ Q A :=
    Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _)
  have hR0 (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : 0 ≤ R A :=
    Real.sqrt_nonneg _
  have hdata := splittingGram_probability_data g K b η p hb hbη hη1 hK hg (m + 1) y hy
  dsimp only at hdata
  rcases hdata with ⟨hL, _hL0, _hLfin, hprobμ, _hGmeas, _hPSD, _hEq, _hdiag, htest⟩
  change 0 < L at hL
  change IsProbabilityMeasure μ at hprobμ
  let := hprobμ
  have hQdata := htest (fun A => Q A ^ 2) (hQc.pow 2)
  have hRdata := htest (fun A => R A ^ 2) (hRc.pow 2)
  have hWdata := htest (fun A => Real.sqrt A.det) continuous_id.matrix_det.sqrt
  have hQRdata := htest (fun A => Q A * R A) (hQc.mul hRc)
  have hsd : -(η⁻¹) < -η := by dsimp only [L] at hL; linarith only [hL]
  have hlen : -η - -(η⁻¹) = L := by dsimp only [L]; ring
  have hQP : (∫ z, Q (G₀ z) ^ 2 ∂μ) ≤ B := by
    rw [hQdata.2.2.2]
    change L⁻¹ * (∫ t in (-(η⁻¹))..(-η), ∫ x, P t x ^ 2 ∂ν t) ≤ B
    calc
      _ ≤ L⁻¹ * ∫ _t in (-(η⁻¹))..(-η), B := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
        apply intervalIntegral.integral_mono_on hsd.le hQdata.2.2.1 intervalIntegrable_const
        intro t ht
        exact hPmoment 2 (Or.inl rfl) t (hbandη ht)
      _ = B := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen, ← mul_assoc,
          inv_mul_cancel₀ hL.ne', one_mul]
  have hlast : (∫ z, R (G₀ z) ^ 2 ∂μ) = 1 := by
    rw [hRdata.2.2.2]
    change L⁻¹ * (∫ t in (-(η⁻¹))..(-η), ∫ x, v (Fin.last m) t x ^ 2 ∂ν t) = 1
    have heq (t : ℝ) (x : M) : v (Fin.last m) t x ^ 2 =
        G t x (Fin.last m) (Fin.last m) :=
      Real.sq_sqrt (normGradSqFun_nonneg (g t) (y (Fin.last m) t) x)
    simp_rw [heq]
    exact hmean
  have hW₀ (z : ℝ × M) : Real.sqrt (G₀ z).det ≤ Q (G₀ z) * R (G₀ z) := by
    by_cases hz : z ∈ RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume.slab
        (M := M) (-(η⁻¹)) (-η)
    · change Real.sqrt ((RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume.slab
        (M := M) (-(η⁻¹)) (-η)).indicator (fun z => G z.1 z.2) z).det ≤ _
      simp only [G₀, indicator_of_mem hz]
      exact hWle z.1 z.2
    · simp only [G₀, indicator_of_notMem hz, Matrix.det_zero, Real.sqrt_zero, R,
        Matrix.zero_apply, mul_zero]
      exact le_rfl
  have haeq : a = ∫ z, Real.sqrt (G₀ z).det ∂μ := hWdata.2.2.2.symm
  have ha0 : 0 ≤ a := by rw [haeq]; exact integral_nonneg (fun z => Real.sqrt_nonneg _)
  have haB : a ≤ B := by
    have hc := integral_sqrt_mul_sqrt_le hQdata.1 hRdata.1
      (fun z => sq_nonneg (Q (G₀ z))) (fun z => sq_nonneg (R (G₀ z)))
    simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (hQ0 _),
      abs_of_nonneg (hR0 _)] at hc
    have hsqrt : Real.sqrt B ≤ B := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by linarith only [hB], by nlinarith only [hB]⟩
    calc
      _ = _ := haeq
      _ ≤ ∫ z, Q (G₀ z) * R (G₀ z) ∂μ := integral_mono hWdata.1 hQRdata.1 hW₀
      _ ≤ Real.sqrt (∫ z, Q (G₀ z) ^ 2 ∂μ) * Real.sqrt (∫ z, R (G₀ z) ^ 2 ∂μ) := hc
      _ ≤ Real.sqrt B := by
        rw [hlast, Real.sqrt_one, mul_one]
        exact Real.sqrt_le_sqrt hQP
      _ ≤ B := hsqrt
  have ha32 : a ^ (3 / 2 : ℝ) ≤ B ^ 2 := by
    calc
      _ ≤ B ^ (3 / 2 : ℝ) := Real.rpow_le_rpow ha0 haB (by norm_num)
      _ ≤ B ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
      _ = _ := Real.rpow_two _
  have hfactor : 1 ≤ Tlarge ^ (3 * γ / 4) :=
    Real.one_le_rpow hT1.le (by have hγ0 := hγ.1; positivity)
  have hGc : Continuous (G (-Tlarge)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have hh := gradient_pairing_continuousOn_family g
      (hg.contMDiffOn.mono (prod_mono
        (Icc_subset_Icc le_rfl (neg_nonpos.mpr hb.le)) Subset.rfl)) (y i) (y j) (hy i) (hy j)
    exact hh.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hbandθ htime, mem_univ _⟩)
  have hwc : Continuous (w (-Tlarge)) := hGc.matrix_det.sqrt
  have hfinal : 10 * B * Tlarge ^ (3 * γ / 4) + B ^ 2 ≤
      100 * B ^ 2 * Tlarge ^ (3 * γ / 4) := by
    have hBB : B ≤ B ^ 2 := by nlinarith only [hB]
    have hmul := mul_le_mul_of_nonneg_right hBB
      (show 0 ≤ Tlarge ^ (3 * γ / 4) by positivity)
    have hmul' := mul_le_mul_of_nonneg_left hfactor (sq_nonneg B)
    nlinarith only [hmul, hmul', hB, hfactor, sq_nonneg B]
  constructor
  · have hci : Integrable (fun x => |w (-Tlarge) x - a| ^ (3 / 2 : ℝ)) (ν (-Tlarge)) :=
      ((hwc.sub continuous_const).abs.rpow_const
        (fun _ => Or.inr (by norm_num))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hwi : Integrable (fun x => w (-Tlarge) x ^ (3 / 2 : ℝ)) (ν (-Tlarge)) :=
      (hwc.rpow_const (fun _ => Or.inr (by norm_num))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc
      _ ≤ ∫ x, w (-Tlarge) x ^ (3 / 2 : ℝ) + a ^ (3 / 2 : ℝ) ∂ν (-Tlarge) :=
        integral_mono hci (hwi.add (integrable_const _))
          (fun x => initial_center_three_halves_le (Real.sqrt_nonneg _) ha0)
      _ = (∫ x, w (-Tlarge) x ^ (3 / 2 : ℝ) ∂ν (-Tlarge)) + a ^ (3 / 2 : ℝ) := by
        rw [integral_add hwi (integrable_const _)]
        simp
      _ ≤ 10 * B * Tlarge ^ (3 * γ / 4) + B ^ 2 := add_le_add hraw ha32
      _ ≤ _ := hfinal
  · intro i
    have hgic : Continuous (fun x => G (-Tlarge) x i.castSucc (Fin.last m)) :=
      (continuous_apply (Fin.last m)).comp ((continuous_apply i.castSucc).comp hGc)
    have hmi : Integrable
        (fun x => |G (-Tlarge) x i.castSucc (Fin.last m)| ^ (3 / 2 : ℝ)) (ν (-Tlarge)) :=
      (hgic.abs.rpow_const (fun _ => Or.inr (by norm_num))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hvi := hvc i.castSucc (-Tlarge) (hbandθ htime)
    have hvl := hvc (Fin.last m) (-Tlarge) (hbandθ htime)
    have hi6 : (∫ x, v i.castSucc (-Tlarge) x ^ 6 ∂ν (-Tlarge)) ≤ B := by
      have hh := hprefix (-Tlarge) htime 3 (by norm_num) (by dsimp only [N]; omega) i
      have hpow : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * N) :=
        pow_le_pow_right₀ (by norm_num) (by dsimp only [N]; omega)
      have hN1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (show 1 ≤ n + 1 by omega)
      have hmul := mul_le_mul_of_nonneg_right hN1
        (show 0 ≤ (2 : ℝ) ^ (3 * N) by positivity)
      exact hh.trans (hpow.trans (by dsimp only [B]; nlinarith only [hmul]))
    have hh := initial_holder_three_halves hvi hvl (fun x => Real.sqrt_nonneg _)
      (fun x => Real.sqrt_nonneg _) hB hi6 hv2
    have hpoint (x : M) : |G (-Tlarge) x i.castSucc (Fin.last m)| ≤
        v i.castSucc (-Tlarge) x * v (Fin.last m) (-Tlarge) x :=
      SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic (g (-Tlarge)) x _ _
    calc
      _ ≤ ∫ x, (v i.castSucc (-Tlarge) x * v (Fin.last m) (-Tlarge) x) ^
          (3 / 2 : ℝ) ∂ν (-Tlarge) := by
        apply integral_mono hmi
          (((hvi.mul hvl).rpow_const
            (fun _ => Or.inr (by norm_num))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
        intro x
        exact Real.rpow_le_rpow (abs_nonneg _) (hpoint x) (by norm_num)
      _ ≤ B * (10 * Tlarge ^ γ) ^ (3 / 4 : ℝ) := hh
      _ ≤ B * (10 * Tlarge ^ (3 * γ / 4)) :=
        mul_le_mul_of_nonneg_left hscale (by linarith only [hB])
      _ = 10 * B * Tlarge ^ (3 * γ / 4) := by ring
      _ ≤ _ := (le_add_of_nonneg_right (sq_nonneg B)).trans hfinal

end RicciFlow.Bamler.Structure

namespace RicciFlow.Bamler.Structure

private theorem interpolation_probability_lower_moment
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (q p : ℕ) (hq : 0 < q) (hqp : q ≤ p) (B : ℝ) (hB : 1 ≤ B)
    (hbound : (∫ x, f x ^ p ∂μ) ≤ B) :
    (∫ x, f x ^ q ∂μ) ≤ B := by
  have hp : 0 < p := hq.trans_le hqp
  have hm : MemLp f (ENNReal.ofReal (p : ℝ)) μ :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono := lpNorm_mono_exponent_of_memLp hm
    (ENNReal.ofReal_le_ofReal (show (q : ℝ) ≤ p by exact_mod_cast hqp))
  have hpow (r : ℕ) (hr : 0 < r) :
      lpNorm f (ENNReal.ofReal (r : ℝ)) μ ^ r = ∫ x, f x ^ r ∂μ := by
    simpa only [Real.rpow_natCast] using
      lpNorm_rpow_eq_integral_of_nonneg hf.aestronglyMeasurable hf0
        (show (0 : ℝ) < r by exact_mod_cast hr)
  rw [← hpow p hp] at hbound
  rw [← hpow q hq]
  calc
    _ ≤ lpNorm f (ENNReal.ofReal (p : ℝ)) μ ^ q :=
      pow_le_pow_left₀ (lpNorm_nonneg) hmono q
    _ ≤ B := by
      by_cases hh : lpNorm f (ENNReal.ofReal (p : ℝ)) μ ≤ 1
      · exact (pow_le_one₀ (lpNorm_nonneg) hh).trans hB
      · exact (pow_le_pow_right₀ (le_of_lt (lt_of_not_ge hh)) hqp).trans hbound

private theorem transformation_actual_gram_interpolation :
  ∀ n : ℕ, ∀ η : ℝ, η ∈ Ioo (0 : ℝ) (1 / 10) →
    ∃ C b0 : ℝ, 1 ≤ C ∧ 0 < b0 ∧
      ∀ γ : ℝ, γ ∈ Ioc (0 : ℝ) (1 / 10) →
      ∀ b : ℝ, 0 < b → b ≤ min b0 η →
      ∀ (E H M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [CompactSpace M] [I.Boundaryless],
      Module.finrank ℝ E = n →
      ∀ {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J),
      IsSolutionOn S → ∀ K : KernelFunction M,
      IsEvolvingHeatKernel S.base.metric (-(b⁻¹)) 0 K →
      MetricFamilyLocallySmoothOn S.base.metric (-(b⁻¹)) 0 →
      Ioo (-(b⁻¹)) 0 ⊆ J.regular → Icc (-(b⁻¹)) 0 ⊆ J.carrier →
      ∀ (p : M) (m : ℕ), m ≤ n →
      ∀ y : Fin (m + 1) → ℝ → M → ℝ,
      (∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i))
        (Icc (-(b⁻¹)) (-b) ×ˢ univ)) →
      (∀ i t, t ∈ Icc (-(b⁻¹)) (-b) → ∀ x,
        HasDerivWithinAt (fun r => y i r x) (sliceLaplacian S.base.metric t (y i t) x)
          (Icc (-(b⁻¹)) (-b)) t) →
      IsStrongSplittingMap S.base.metric K 0 b 1 p (fun i : Fin m => y i.castSucc) →
      (∀ t ∈ Icc (-(b⁻¹)) (-1),
        (∫ x, normGradSqFun (S.base.metric t) (y (Fin.last m) t) x
          ∂conjugateKernelMeasure S.base.metric K 0 p t) ≤ 10 * |t| ^ γ) →
      let g := S.base.metric
      let L := η⁻¹ - η
      let ν := fun t => conjugateKernelMeasure g K 0 p t
      let G : ℝ → M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun t x i j =>
        (g t).inner x (gradientFun (g t) (y i t) x)
        (gradientFun (g t) (y j t) x)
      let w := fun t x => Real.sqrt (Matrix.det (G t x))
      let a := L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, w t x ∂ν t
      let e := fun t x =>
        (∑ i : Fin m, ∑ j : Fin m,
          |G t x i.castSucc j.castSucc - (if i = j then 1 else 0)|) +
        ∑ i : Fin m, |G t x i.castSucc (Fin.last m)|
      let D := L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, e t x ∂ν t
      let O := L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, |w t x - a| ∂ν t
      (L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
        G t x (Fin.last m) (Fin.last m) ∂ν t) = 1 →
      0 ≤ a ∧
      (L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
        |Matrix.det (G t x) - G t x (Fin.last m) (Fin.last m)| ∂ν t) ≤
          C * Real.sqrt D ∧
      (L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
        |w t x ^ 2 - a ^ 2| ∂ν t) ≤ C * Real.sqrt O ∧
      (∫ t in (-(η⁻¹))..(-η), ∫ x,
        |G t x (Fin.last m) (Fin.last m) - 1| ∂ν t) ≤
          2 * L * C * (Real.sqrt D + Real.sqrt O) := by
  intro n η hη
  obtain ⟨Mlast, blast, hMlast, hblast, htarget⟩ :=
    transformation_last_gradient_target_moment n η hη
  let N := n + 1
  let θ : ℝ := min η (4 * ((n : ℝ) + 1))⁻¹
  let Mbound : ℝ := max ((2 : ℝ) ^ (2 * N)) Mlast
  let B : ℝ := max 1 (((n : ℝ) + 1) * Mbound)
  have hθ0 : 0 < θ := lt_min hη.1 (inv_pos.mpr (by positivity))
  have hθη : θ ≤ η := min_le_left _ _
  have hη1 : η < 1 := hη.2.trans (by norm_num)
  have hθ1 : θ < 1 := hθη.trans_lt hη1
  have hθN : 4 * ((n : ℝ) + 1) ≤ θ⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hθ0 (min_le_right η _)
  have hM1 : 1 ≤ Mbound :=
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (le_max_left _ _)
  obtain ⟨C, hC, hHRG⟩ :=
    RicciFlow.Analysis.Matrix.exists_gramMomentInterpolation_constant (n + 1) B
      (by omega) (le_max_left _ _)
  refine ⟨C, min blast (θ ^ 2 / 2), hC, by positivity, ?_⟩
  intro γ hγ b hb hsmall E H M _ _ _ _ I _ _ _ _ _ _ hn J S hS K hK hg hflow hcarrier
    p m hmn y hy hheat hsplit henergy
  classical
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let g := S.base.metric
  let L := η⁻¹ - η
  let ν := fun t => conjugateKernelMeasure g K 0 p t
  let G : ℝ → M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun t x i j =>
    (g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x)
  let w := fun t x => Real.sqrt (G t x).det
  let a := L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, w t x ∂ν t
  let err : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ → ℝ := fun A =>
    (∑ i : Fin m, ∑ j : Fin m,
      |A i.castSucc j.castSucc - (if i = j then 1 else 0)|) +
    ∑ i : Fin m, |A i.castSucc (Fin.last m)|
  let D := L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, err (G t x) ∂ν t
  let O := L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, |w t x - a| ∂ν t
  change (L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
    G t x (Fin.last m) (Fin.last m) ∂ν t) = 1 →
    0 ≤ a ∧
    (L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
      |(G t x).det - G t x (Fin.last m) (Fin.last m)| ∂ν t) ≤ C * Real.sqrt D ∧
    (L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
      |w t x ^ 2 - a ^ 2| ∂ν t) ≤ C * Real.sqrt O ∧
    (∫ t in (-(η⁻¹))..(-η), ∫ x,
      |G t x (Fin.last m) (Fin.last m) - 1| ∂ν t) ≤
      2 * L * C * (Real.sqrt D + Real.sqrt O)
  intro hmean
  have hbη : b ≤ η := hsmall.trans (min_le_right _ _)
  have hbblast : b ≤ blast :=
    (hsmall.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hbθ : b ≤ θ ^ 2 / 2 :=
    (hsmall.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hbθ' : b ≤ θ := by nlinarith only [hbθ, hθ0, hθ1]
  have hb1 : b < 1 := hbη.trans_lt hη1
  have hband : Icc (-(η⁻¹)) (-η) ⊆ Icc (-(b⁻¹)) (-b) :=
    Icc_subset_Icc (neg_le_neg (inv_anti₀ hb hbη)) (neg_le_neg hbη)
  have hbandθ : Icc (-(η⁻¹)) (-η) ⊆ Icc (-(θ⁻¹)) (-θ) :=
    Icc_subset_Icc (neg_le_neg (inv_anti₀ hθ0 hθη)) (neg_le_neg hθη)
  let v := fun i t x => Real.sqrt (normGradSqFun (g t) (y i t) x)
  have hvc (i : Fin (m + 1)) (t : ℝ) (ht : t ∈ Icc (-(η⁻¹)) (-η)) :
      Continuous (v i t) := by
    have hu : ContMDiff I 𝓘(ℝ) ∞ (y i t) := contMDiffOn_univ.mp
      ((hy i).comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun x _ => ⟨hband ht, mem_univ x⟩))
    exact (normGradSqFun_contMDiff (g t) hu).continuous.sqrt
  have hhigh (i : Fin (m + 1)) (t : ℝ) (ht : t ∈ Icc (-(η⁻¹)) (-η)) :
      (∫ x, v i t x ^ (4 * N) ∂ν t) ≤ Mbound := by
    let := hK.isProbabilityMeasure_conjugate (hband ht).1
      ((hband ht).2.trans (neg_nonpos.mpr hb.le)) le_rfl p
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (htarget γ hγ b hb (le_min hbblast hbη) E H M I hn S hS K hK hg hflow
        hcarrier p (y (Fin.last m)) (hy _) (hheat _) henergy t ht).trans (le_max_right _ _)
    · have hi := hsplit.gradient_lp_sq_le_on_epsilon_band hS hK hg
        (by simp [splittingStart]) le_rfl
        (by simpa [splittingStart] using hflow)
        (by simpa [splittingStart, splittingEnd] using
          (Icc_subset_Icc le_rfl (neg_nonpos.mpr hb.le)).trans hcarrier)
        hb ⟨hθ0, hθ1⟩ hbθ (by norm_num : (0 : ℝ) < 1)
        (by simpa [splittingStart, splittingEnd] using hbandθ ht)
        (show 4 * ((n : ℝ) + 1) ∈ Icc (1 : ℝ) θ⁻¹ from
          ⟨by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith, hθN⟩) j
      have he : 4 * ((n : ℝ) + 1) = ((4 * N : ℕ) : ℝ) := by dsimp [N]; push_cast; ring
      have hint := lpNorm_rpow_eq_integral_of_nonneg (μ := ν t)
        (hvc j.castSucc t ht).aestronglyMeasurable
        (fun x => Real.sqrt_nonneg _) (by positivity : 0 < 4 * ((n : ℝ) + 1))
      simp only [he, Real.rpow_natCast] at hint
      rw [he] at hi
      calc
        _ = lpNorm (v j.castSucc t) (ENNReal.ofReal ((4 * N : ℕ) : ℝ)) (ν t) ^ (4 * N) :=
          hint.symm
        _ = (lpNorm (v j.castSucc t) (ENNReal.ofReal ((4 * N : ℕ) : ℝ)) (ν t) ^ 2) ^ (2 * N) := by
          rw [← pow_mul]; congr 1; omega
        _ ≤ (2 : ℝ) ^ (2 * N) := pow_le_pow_left₀ (sq_nonneg _)
          (hi.trans (show 1 + b ≤ 2 by linarith only [hb1])) _
        _ ≤ Mbound := le_max_left _ _
  have hlow (i : Fin (m + 1)) (t : ℝ) (ht : t ∈ Icc (-(η⁻¹)) (-η)) :
      (∫ x, v i t x ^ (4 * (m + 1)) ∂ν t) ≤ Mbound := by
    let := hK.isProbabilityMeasure_conjugate (hband ht).1
      ((hband ht).2.trans (neg_nonpos.mpr hb.le)) le_rfl p
    exact interpolation_probability_lower_moment (ν t) (v i t) (hvc i t ht)
      (fun x => Real.sqrt_nonneg _) (4 * (m + 1)) (4 * N) (by omega)
      (by dsimp only [N]; omega) Mbound hM1 (hhigh i t ht)
  let μ := (RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume.slabVolume
    g (-(η⁻¹)) (-η)).withDensity
      (fun z => ENNReal.ofReal (K p 0 z.2 z.1 / L))
  let G₀ : ℝ × M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    (RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume.slab
      (M := M) (-(η⁻¹)) (-η)).indicator (fun z => G z.1 z.2)
  have hdata := splittingGram_probability_data g K b η p hb hbη hη1 hK hg (m + 1) y hy
  dsimp only at hdata
  rcases hdata with ⟨hL, _hL0, _hLfin, hprobμ, hGmeas, hPSD, _hEq, _hdiag, htest⟩
  change 0 < L at hL
  change IsProbabilityMeasure μ at hprobμ
  let := hprobμ
  have hsd : -(η⁻¹) < -η := by dsimp only [L] at hL; linarith only [hL]
  have hlen : -η - -(η⁻¹) = L := by dsimp only [L]; ring
  have hdiagdata (i : Fin (m + 1)) := htest (fun A => |A i i| ^ (2 * (m + 1)))
    ((((continuous_apply i).comp (continuous_apply i)).abs).pow _)
  have hdiageq (i : Fin (m + 1)) (t : ℝ) (x : M) :
      |G t x i i| ^ (2 * (m + 1)) = v i t x ^ (4 * (m + 1)) := by
    have heq : G t x i i = v i t x ^ 2 :=
      (Real.sq_sqrt (normGradSqFun_nonneg (g t) (y i t) x)).symm
    rw [heq, abs_of_nonneg (sq_nonneg _), ← pow_mul]
    congr 1
    omega
  have hmoment (i : Fin (m + 1)) :
      (∫ z, |G₀ z i i| ^ (2 * (m + 1)) ∂μ) ≤ Mbound := by
    rw [(hdiagdata i).2.2.2]
    calc
      _ ≤ L⁻¹ * ∫ _t in (-(η⁻¹))..(-η), Mbound := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
        apply intervalIntegral.integral_mono_on hsd.le (hdiagdata i).2.2.1 intervalIntegrable_const
        intro t ht
        change (∫ x, |G t x i i| ^ (2 * (m + 1)) ∂ν t) ≤ Mbound
        simp_rw [hdiageq]
        exact hlow i t ht
      _ = Mbound := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen, ← mul_assoc,
          inv_mul_cancel₀ hL.ne', one_mul]
  have hsum : (∑ i, ∫ z, |G₀ z i i| ^ (2 * (m + 1)) ∂μ) ≤ B := by
    calc
      _ ≤ ∑ _i : Fin (m + 1), Mbound := Finset.sum_le_sum (fun i _ => hmoment i)
      _ = (m + 1 : ℝ) * Mbound := by simp
      _ ≤ ((n : ℝ) + 1) * Mbound :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
          (zero_le_one.trans hM1)
      _ ≤ B := le_max_right _ _
  have hlastc : Continuous (fun A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ =>
      A (Fin.last m) (Fin.last m)) :=
    (continuous_apply (Fin.last m)).comp (continuous_apply (Fin.last m))
  have hlastdata := htest (fun A => A (Fin.last m) (Fin.last m)) hlastc
  have hlast : (∫ z, G₀ z (Fin.last m) (Fin.last m) ∂μ) = 1 := by
    rw [hlastdata.2.2.2]
    exact hmean
  have hresult := hHRG (ℝ × M) μ m (Nat.add_le_add_right hmn 1) G₀
    hGmeas hPSD (fun i => (hdiagdata i).1) hsum hlast
  have herrc : Continuous err := by
    apply Continuous.add
    · apply continuous_finsetSum
      intro i _
      apply continuous_finsetSum
      intro j _
      have hc : Continuous (fun A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ =>
          A i.castSucc j.castSucc) :=
        (continuous_apply j.castSucc).comp (continuous_apply i.castSucc)
      exact (hc.sub continuous_const).abs
    · apply continuous_finsetSum
      intro i _
      exact ((continuous_apply (Fin.last m)).comp (continuous_apply i.castSucc)).abs
  have hwdata := htest (fun A => Real.sqrt A.det) continuous_id.matrix_det.sqrt
  have hedata := htest err herrc
  have haeq : (∫ z, Real.sqrt (G₀ z).det ∂μ) = a := hwdata.2.2.2
  have hΔdata := htest (fun A => |A.det - A (Fin.last m) (Fin.last m)|)
    ((continuous_id.matrix_det.sub hlastc).abs)
  have hOdata := htest (fun A => |Real.sqrt A.det - a|)
    ((continuous_id.matrix_det.sqrt.sub continuous_const).abs)
  have hSdata := htest (fun A => |Real.sqrt A.det ^ 2 - a ^ 2|)
    (((continuous_id.matrix_det.sqrt.pow 2).sub continuous_const).abs)
  have hQdata := htest (fun A => |A (Fin.last m) (Fin.last m) - 1|)
    ((hlastc.sub continuous_const).abs)
  dsimp only at hresult
  change Integrable (fun z => Real.sqrt (G₀ z).det) μ ∧ Integrable (fun z => err (G₀ z)) μ ∧
    Integrable (fun z => |Real.sqrt (G₀ z).det - ∫ z, Real.sqrt (G₀ z).det ∂μ|) μ ∧
    Integrable (fun z => |(G₀ z).det - G₀ z (Fin.last m) (Fin.last m)|) μ ∧
    Integrable (fun z => |Real.sqrt (G₀ z).det ^ 2 - (∫ z, Real.sqrt (G₀ z).det ∂μ) ^ 2|) μ ∧
    0 ≤ (∫ z, Real.sqrt (G₀ z).det ∂μ) ∧
    (∫ z, |(G₀ z).det - G₀ z (Fin.last m) (Fin.last m)| ∂μ) ≤
      C * Real.sqrt (∫ z, err (G₀ z) ∂μ) ∧
    (∫ z, |Real.sqrt (G₀ z).det ^ 2 - (∫ z, Real.sqrt (G₀ z).det ∂μ) ^ 2| ∂μ) ≤
      C * Real.sqrt (∫ z, |Real.sqrt (G₀ z).det - ∫ z, Real.sqrt (G₀ z).det ∂μ| ∂μ) ∧
    (∫ z, |G₀ z (Fin.last m) (Fin.last m) - 1| ∂μ) ≤
      2 * C * (Real.sqrt (∫ z, err (G₀ z) ∂μ) +
        Real.sqrt (∫ z, |Real.sqrt (G₀ z).det - ∫ z, Real.sqrt (G₀ z).det ∂μ| ∂μ)) at hresult
  rw [haeq] at hresult
  rcases hresult with ⟨_hwi, _hei, _hoi, _hΔi, _hSi, ha0, hΔ, hSbound, hQ⟩
  rw [hΔdata.2.2.2, hedata.2.2.2] at hΔ
  rw [hSdata.2.2.2, hOdata.2.2.2] at hSbound
  rw [hQdata.2.2.2, hedata.2.2.2, hOdata.2.2.2] at hQ
  refine ⟨ha0, hΔ, hSbound, ?_⟩
  have hh := mul_le_mul_of_nonneg_left hQ hL.le
  have hcancel : L * L⁻¹ = 1 := mul_inv_cancel₀ hL.ne'
  rw [← mul_assoc, hcancel, one_mul] at hh
  calc
    _ ≤ L * (2 * C * (Real.sqrt D + Real.sqrt O)) := hh
    _ = _ := by ring

end RicciFlow.Bamler.Structure

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem transformation_clipped_scalar_tail {Z : ℝ} (hZ : 0 < Z) (r : ℝ) :
    |r - max (-Z) (min Z r)| ≤ (Real.sqrt Z)⁻¹ * |r| ^ (3 / 2 : ℝ) := by
  have hbasic : |r - max (-Z) (min Z r)| ≤ |r| := by
    by_cases hlo : r < -Z
    · rw [min_eq_right (by linarith), max_eq_left hlo.le, abs_of_neg (by linarith),
        abs_of_neg (by linarith)]
      linarith only [hZ]
    · by_cases hhi : Z < r
      · rw [min_eq_left hhi.le, max_eq_right (by linarith), abs_of_pos (by linarith),
          abs_of_pos (by linarith)]
        linarith only [hZ]
      · rw [min_eq_right (le_of_not_gt hhi), max_eq_right (le_of_not_gt hlo), sub_self, abs_zero]
        exact abs_nonneg r
  by_cases hsmall : |r| ≤ Z
  · have hh := abs_le.mp hsmall
    rw [min_eq_right hh.2, max_eq_right hh.1, sub_self, abs_zero]
    positivity
  · have hlarge : Z ≤ |r| := (lt_of_not_ge hsmall).le
    have he : |r| ^ (3 / 2 : ℝ) = |r| * Real.sqrt |r| := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add' (abs_nonneg r) (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [he]
    refine hbasic.trans ?_
    have hh := (le_div_iff₀ (Real.sqrt_pos.mpr hZ)).mpr
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlarge) (abs_nonneg r))
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hh

private theorem transformation_kernelEvolution_const_mul
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a B s t : ℝ} (hK : IsEvolvingHeatKernel g a B K)
    (has : a ≤ s) (hst : s ≤ t) (htB : t ≤ B)
    (c : ℝ) (φ : M → ℝ) (x : M) :
    kernelEvolution g K s (fun y => c * φ y) t x =
      c * kernelEvolution g K s φ t x := by
  rw [hK.kernelEvolution_eq_integral has hst htB x,
    hK.kernelEvolution_eq_integral has hst htB x]
  exact integral_const_mul c φ

private theorem transformation_actual_clipped_evolution_packet [I.Boundaryless]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a B s T Z : ℝ}
    (hK : IsEvolvingHeatKernel g a B K) (hg : MetricFamilyLocallySmoothOn g a B)
    (has : a ≤ s) (hsT : s < T) (hTB : T ≤ B) (hZ : 0 < Z)
    {φ : M → ℝ} (hφ : Continuous φ)
    (hSR : ∀ q ∈ Ioo s T, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)
    (p : M) :
    let φZ := fun x => max (-Z) (min Z (φ x))
    let u := kernelEvolution g K s φ
    let u' := kernelEvolution g K s φZ
    let u'' := kernelEvolution g K s (fun x => φ x - φZ x)
    let ν := fun t => conjugateKernelMeasure g K T p t
    let a' := ∫ x, φZ x ∂ν s
    (∀ t ∈ Icc s T, ∀ x, u t x = u' t x + u'' t x ∧ |u' t x| ≤ Z) ∧
    (∀ t ∈ Icc s T,
      Integrable (u t) (ν t) ∧ Integrable (u' t) (ν t) ∧
      Integrable (u'' t) (ν t) ∧ Integrable (fun x => |u' t x - a'|) (ν t) ∧
      Integrable (fun x => (u' t x - a') ^ 2) (ν t)) ∧
    (∀ t ∈ Icc s T, (∫ x, u' t x ∂ν t) = a') ∧
    (∀ t ∈ Icc s T, (∫ x, |u'' t x| ∂ν t) ≤
      (Real.sqrt Z)⁻¹ * ∫ x, |φ x| ^ (3 / 2 : ℝ) ∂ν s) ∧
    (∀ t ∈ Ioo s T, (∫ x, |u' t x - a'| ∂ν t) ≤
      Z * Real.sqrt ((T - t) / (t - s))) ∧
    (∫ x, |u' T x - a'| ∂ν T) = 0 ∧
    (∫ x, |u' s x - a'| ∂ν s) ≤ 2 * Z := by
  classical
  let φZ := fun x => max (-Z) (min Z (φ x))
  let u := kernelEvolution g K s φ
  let u' := kernelEvolution g K s φZ
  let u'' := kernelEvolution g K s (fun x => φ x - φZ x)
  let ν := fun t => conjugateKernelMeasure g K T p t
  let a' := ∫ x, φZ x ∂ν s
  change (∀ t ∈ Icc s T, ∀ x, u t x = u' t x + u'' t x ∧ |u' t x| ≤ Z) ∧
    (∀ t ∈ Icc s T,
      Integrable (u t) (ν t) ∧ Integrable (u' t) (ν t) ∧
      Integrable (u'' t) (ν t) ∧ Integrable (fun x => |u' t x - a'|) (ν t) ∧
      Integrable (fun x => (u' t x - a') ^ 2) (ν t)) ∧
    (∀ t ∈ Icc s T, (∫ x, u' t x ∂ν t) = a') ∧
    (∀ t ∈ Icc s T, (∫ x, |u'' t x| ∂ν t) ≤
      (Real.sqrt Z)⁻¹ * ∫ x, |φ x| ^ (3 / 2 : ℝ) ∂ν s) ∧
    (∀ t ∈ Ioo s T, (∫ x, |u' t x - a'| ∂ν t) ≤
      Z * Real.sqrt ((T - t) / (t - s))) ∧
    (∫ x, |u' T x - a'| ∂ν T) = 0 ∧
    (∫ x, |u' s x - a'| ∂ν s) ≤ 2 * Z
  have hφZ : Continuous φZ := continuous_const.max (continuous_const.min hφ)
  have htail : Continuous (fun x => φ x - φZ x) := hφ.sub hφZ
  have hb (x : M) : |φZ x| ≤ Z := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by linarith only [hZ]) (min_le_left _ _)⟩
  have hc (ψ : M → ℝ) (hψ : Continuous ψ) (t : ℝ) (ht : t ∈ Icc s T) :
      Continuous (kernelEvolution g K s ψ t) :=
    (hK.solvesContinuousData s ⟨has, hsT.trans_le hTB⟩ ψ hψ).continuous.comp_continuous
      (continuous_const.prodMk continuous_id)
      (fun _ => ⟨⟨ht.1, ht.2.trans hTB⟩, mem_univ _⟩)
  have hp (t : ℝ) (ht : t ∈ Icc s T) : IsProbabilityMeasure (ν t) :=
    hK.isProbabilityMeasure_conjugate (has.trans ht.1) ht.2 hTB p
  have hint (t : ℝ) (ht : t ∈ Icc s T) :
      Integrable (u t) (ν t) ∧ Integrable (u' t) (ν t) ∧
      Integrable (u'' t) (ν t) ∧ Integrable (fun x => |u' t x - a'|) (ν t) ∧
      Integrable (fun x => (u' t x - a') ^ 2) (ν t) := by
    let := hp t ht
    exact ⟨(hc φ hφ t ht).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      (hc φZ hφZ t ht).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      (hc _ htail t ht).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      ((hc φZ hφZ t ht).sub continuous_const).abs.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _),
      (((hc φZ hφZ t ht).sub continuous_const).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)⟩
  have hmean (t : ℝ) (ht : t ∈ Icc s T) : (∫ x, u' t x ∂ν t) = a' := by
    rcases ht.1.eq_or_lt with heq | hst
    · subst t
      simp only [u', kernelEvolution_self]
      rfl
    · exact (hK.integral_kernelEvolution has hst ht.2 hTB φZ hφZ p).trans
        (hK.kernelEvolution_eq_integral has hsT.le hTB p φZ)
  have hab (t : ℝ) (ht : t ∈ Icc s T) (x : M) : |u' t x| ≤ Z :=
    kernelEvolution_abs_le hK has ht.1 (ht.2.trans hTB) hφZ hb x
  have ha : |a'| ≤ Z := by
    let := hp s ⟨le_rfl, hsT.le⟩
    exact abs_integral_le_integral_abs.trans (by
      have hh := integral_mono (μ := ν s)
        (hφZ.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const Z) hb
      simpa using hh)
  refine ⟨?_, hint, hmean, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    refine ⟨?_, hab t ht x⟩
    have he : (fun y => φZ y + (φ y - φZ y)) = φ := by funext y; ring
    simpa only [he] using kernelEvolution_add hK has ht.1 (ht.2.trans hTB) hφZ htail x
  · intro t ht
    let := hp s ⟨le_rfl, hsT.le⟩
    have hpowc : Continuous (fun x => (Real.sqrt Z)⁻¹ * |φ x| ^ (3 / 2 : ℝ)) :=
      (hφ.abs.rpow_const (fun _ => Or.inr (by norm_num))).const_mul _
    refine (hK.integral_abs_kernelEvolution_le_initial has ht.1 ht.2 hTB htail p).trans ?_
    calc
      _ ≤ ∫ x, (Real.sqrt Z)⁻¹ * |φ x| ^ (3 / 2 : ℝ) ∂ν s := by
        apply integral_mono
          (htail.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hpowc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        intro x
        exact transformation_clipped_scalar_tail hZ (φ x)
      _ = _ := integral_const_mul _ _
  · intro t ht
    let := hp t ⟨ht.1.le, ht.2.le⟩
    let χ := fun x => Z⁻¹ * φZ x
    have hχ : Continuous χ := hφZ.const_mul _
    have hχb (x : M) : |χ x| ≤ 1 := by
      dsimp only [χ]
      rw [abs_mul, abs_inv, abs_of_pos hZ]
      exact (mul_le_mul_of_nonneg_left (hb x) (inv_pos.mpr hZ).le).trans_eq
        (inv_mul_cancel₀ hZ.ne')
    have hu (x : M) : u' t x = Z * kernelEvolution g K s χ t x := by
      have hh := transformation_kernelEvolution_const_mul hK has ht.1.le
        (ht.2.le.trans hTB) Z χ x
      have he : (fun y => Z * χ y) = φZ := by
        funext y
        dsimp only [χ]
        rw [← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]
      simpa only [he] using hh
    have hv := kernelEvolution_variance_le_time_ratio hK hg has ht.1 ht.2 hTB hχ hχb hSR p
    have hvar : ProbabilityTheory.variance (u' t) (ν t) ≤ Z ^ 2 * ((T - t) / (t - s)) := by
      rw [show u' t = fun x => Z * kernelEvolution g K s χ t x from funext hu,
        ProbabilityTheory.variance_const_mul]
      exact mul_le_mul_of_nonneg_left hv (sq_nonneg Z)
    have hsquare : (∫ x, (u' t x - a') ^ 2 ∂ν t) ≤ Z ^ 2 * ((T - t) / (t - s)) := by
      rw [ProbabilityTheory.variance_eq_integral
        (hc φZ hφZ t ⟨ht.1.le, ht.2.le⟩).measurable.aemeasurable,
        hmean t ⟨ht.1.le, ht.2.le⟩] at hvar
      exact hvar
    have hcs := (RicciFlow.Analysis.Integration.Integral.integrable_sqrt_mul_sqrt_and_integral_le
      (hint t ⟨ht.1.le, ht.2.le⟩).2.2.2.2 (integrable_const (1 : ℝ))
      (ae_of_all _ fun x => sq_nonneg (u' t x - a'))
      (ae_of_all _ fun _ => zero_le_one)).2
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_one, mul_one] at hcs
    calc
      _ ≤ Real.sqrt (∫ x, (u' t x - a') ^ 2 ∂ν t) := by simpa using hcs
      _ ≤ Real.sqrt (Z ^ 2 * ((T - t) / (t - s))) := Real.sqrt_le_sqrt hsquare
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg Z), Real.sqrt_sq (hZ.le)]
  · have he : u' T p = a' := by
      simpa only [ν, conjugateKernelMeasure_self, integral_dirac] using hmean T ⟨hsT.le, le_rfl⟩
    simp only [ν, conjugateKernelMeasure_self, integral_dirac, he, sub_self, abs_zero]
  · let := hp s ⟨le_rfl, hsT.le⟩
    have hh := integral_mono (hint s ⟨le_rfl, hsT.le⟩).2.2.2.1
      (integrable_const (2 * Z)) (fun x =>
        (abs_sub (u' s x) a').trans (by linarith only [hab s ⟨le_rfl, hsT.le⟩ x, ha]))
    simpa using hh

end RicciFlow.Bamler.Structure


namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem transformation_smooth_evolution_error_le [I.Boundaryless]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a B s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a B K) (hg : MetricFamilyLocallySmoothOn g a B)
    (has : a ≤ s) (hsd : s < d) (hdT : d < T) (hTB : T ≤ B)
    (p : M) (h : ℝ → M → ℝ)
    (hh : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry h)
      (Icc s d ×ˢ univ)) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let u := kernelEvolution g K s (h s)
    let R := fun t x => derivWithin (fun r => h r x) (Icc s d) t -
      sliceLaplacian g t (h t) x
    IntervalIntegrable (fun t => ∫ x, |R t x| ∂ν t) volume s d ∧
    (∀ t ∈ Icc s d,
      (∫ x, |h t x - u t x| ∂ν t) ≤ ∫ q in s..t, ∫ x, |R q x| ∂ν q) ∧
    (∀ c e : ℝ, s ≤ c → c ≤ e → e ≤ d →
      (∫ t in c..e, ∫ x, |h t x - u t x| ∂ν t) ≤
        (e - c) * ∫ q in s..d, ∫ x, |R q x| ∂ν q) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let u := kernelEvolution g K s (h s)
  let R := fun t x => derivWithin (fun r => h r x) (Icc s d) t -
    sliceLaplacian g t (h t) x
  let F := fun t => ∫ x, |h t x - u t x| ∂ν t
  let A := fun t => ∫ x, |R t x| ∂ν t
  have hsB : s < B := hsd.trans (hdT.trans_le hTB)
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hsp (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f)
        (Icc s d ×ˢ univ)) (t : ℝ) (ht : t ∈ Icc s d) :
      ContMDiff I 𝓘(ℝ) ∞ (f t) := by
    rw [← contMDiffOn_univ]
    exact hf.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨ht, mem_univ y⟩)
  have hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)
      (Icc s d ×ˢ univ) :=
    (hK.smoothInitial s ⟨has, hsB⟩ (h s) (hsp h hh s ⟨le_rfl, hsd.le⟩)).mono
      (prod_mono (Icc_subset_Icc le_rfl (hdT.le.trans hTB)) Subset.rfl)
  have htm (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f)
        (Icc s d ×ˢ univ)) (q : ℝ) (hq : q ∈ Ioo s d) (x : M) :
      DifferentiableAt ℝ (fun r => f r x) q :=
    ((hf.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun r hr => ⟨hr, mem_univ x⟩)).contDiffOn.contDiffAt
        (Icc_mem_nhds hq.1 hq.2)).differentiableAt (by simp)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTB)) Subset.rfl)
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (RicciFlow.Analysis.Parabolic.contMDiffOn_heat_residual_within g
      (uniqueDiffOn_Icc hsd) hmetric hh).continuousOn
  have hAc : ContinuousOn A (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans hdT))
      hTB p htime _ hRc.abs
  have hAi : IntervalIntegrable A volume s d :=
    hAc.intervalIntegrable_of_Icc hsd.le
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans hdT))
      hTB p htime _ (hh.sub hu).continuousOn.abs
  have hAn (q : ℝ) : 0 ≤ A q := integral_nonneg (fun _ => abs_nonneg _)
  have hbound (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ ∫ q in s..t, A q := by
    rcases ht.1.eq_or_lt with rfl | hst
    · simp only [F, u, kernelEvolution_self, sub_self, abs_zero, integral_zero,
        intervalIntegral.integral_same, le_refl]
    have hdiff : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (Function.uncurry (fun q x => h q x - u q x)) (Icc s t ×ˢ univ) :=
      (hh.sub hu).mono (prod_mono (Icc_subset_Icc le_rfl ht.2) Subset.rfl)
    have hb := conjugate_integral_abs_le_initial_add_heat_residual hK hg has hst.le
      (ht.2.trans_lt hdT) hTB p (fun q x => h q x - u q x) hdiff
    have hzero : (∫ x, |h s x - u s x| ∂ν s) = 0 := by
      simp only [u, kernelEvolution_self, sub_self, abs_zero, integral_zero]
    have heq : (∫ q in s..t, ∫ x,
        |derivWithin (fun r => h r x - u r x) (Icc s t) q -
          sliceLaplacian g q (fun y => h q y - u q y) x| ∂ν q) =
        ∫ q in s..t, A q := by
      apply intervalIntegral.integral_congr_Ioo_of_le hst.le
      intro q hq
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        have hqd : q ∈ Ioo s d := ⟨hq.1, hq.2.trans_le ht.2⟩
        have hqdc : q ∈ Icc s d := Ioo_subset_Icc_self hqd
        have hheat := (hK.solvesContinuousData s ⟨has, hsB⟩ (h s)
          (hsp h hh s ⟨le_rfl, hsd.le⟩).continuous).equation q
            ⟨hq.1, hqd.2.trans (hdT.trans_le hTB)⟩ x
        have hres := RicciFlow.Analysis.Parabolic.heat_residual_sub_linear_time
          (g q) h u (hsp h hh q hqdc) (hsp u hu q hqdc)
          (htm h hh q hqd x) (htm u hu q hqd x) 0 0
        simp only [zero_mul, sub_zero, add_zero] at hres
        have hru : deriv (fun r => u r x) q - sliceLaplacian g q (u q) x = 0 :=
          sub_eq_zero.mpr hheat.deriv
        change |derivWithin (fun r => h r x - u r x) (Icc s t) q -
            sliceLaplacian g q (fun y => h q y - u q y) x| = |R q x|
        dsimp only [R]
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hq.1 hq.2),
          derivWithin_of_mem_nhds (Icc_mem_nhds hqd.1 hqd.2)]
        exact congrArg abs (by
          change _ = deriv (fun r => h r x) q - sliceLaplacian g q (h q) x
          change deriv (fun r => h r x - u r x) q -
            sliceLaplacian g q (fun y => h q y - u q y) x =
            (deriv (fun r => h r x) q - sliceLaplacian g q (h q) x) -
            (deriv (fun r => u r x) q - sliceLaplacian g q (u q) x) at hres
          simpa only [hru, sub_zero] using hres)
    change F t ≤ (∫ x, |h s x - u s x| ∂ν s) + _ at hb
    rw [hzero, zero_add, heq] at hb
    exact hb
  refine ⟨hAi, hbound, ?_⟩
  intro c e hsc hce hed
  have hceband : Icc c e ⊆ Icc s d := Icc_subset_Icc hsc hed
  have hFi : IntervalIntegrable F volume c e :=
    (hFc.mono hceband).intervalIntegrable_of_Icc hce
  calc
    (∫ t in c..e, F t) ≤ ∫ _t in c..e, (∫ q in s..d, A q) := by
      apply intervalIntegral.integral_mono_on hce hFi intervalIntegrable_const
      intro t ht
      have htt := hceband ht
      exact (hbound t htt).trans (intervalIntegral.integral_mono_interval
        le_rfl htt.1 htt.2 (ae_of_all _ hAn) hAi)
    _ = (e - c) * ∫ q in s..d, A q := by
      rw [intervalIntegral.integral_const, smul_eq_mul]

end RicciFlow.Bamler.Structure


namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem transformation_actual_clipped_band_estimate [I.Boundaryless]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a B η Tlarge Z : ℝ}
    (hK : IsEvolvingHeatKernel g a B K) (hg : MetricFamilyLocallySmoothOn g a B)
    (hη : η ∈ Ioo (0 : ℝ) (1 / 10)) (hT : 2 * η⁻¹ < Tlarge)
    (has : a ≤ -Tlarge) (h0B : 0 ≤ B) (hZ : 0 < Z)
    (hSR : ∀ q ∈ Ioo (-Tlarge) 0, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)
    (p : M) (h : ℝ → M → ℝ)
    (hh : ContinuousOn (Function.uncurry h) (Icc (-Tlarge) (-η) ×ˢ univ))
    (hzero : (∫ t in (-(η⁻¹))..(-η),
      ∫ x, h t x ∂conjugateKernelMeasure g K 0 p t) = 0) :
    let L := η⁻¹ - η
    let ν := fun t => conjugateKernelMeasure g K 0 p t
    let φ := h (-Tlarge)
    let φZ := fun x => max (-Z) (min Z (φ x))
    let a' := ∫ x, φZ x ∂ν (-Tlarge)
    let Eband := ∫ t in (-(η⁻¹))..(-η),
      ∫ x, |h t x - kernelEvolution g K (-Tlarge) φ t x| ∂ν t
    let Rtail := (Real.sqrt Z)⁻¹ * ∫ x, |φ x| ^ (3 / 2 : ℝ) ∂ν (-Tlarge)
    let Rosc := Z * Real.sqrt (2 / η) * Tlarge ^ (-(1 / 2 : ℝ))
    0 < L ∧
    IntervalIntegrable (fun t => ∫ x, |h t x| ∂ν t) volume (-(η⁻¹)) (-η) ∧
    IntervalIntegrable (fun t => ∫ x, |h t x - a'| ∂ν t) volume (-(η⁻¹)) (-η) ∧
    IntervalIntegrable (fun t => ∫ x,
      |h t x - kernelEvolution g K (-Tlarge) φ t x| ∂ν t)
      volume (-(η⁻¹)) (-η) ∧
    (∫ t in (-(η⁻¹))..(-η), ∫ x, |h t x - a'| ∂ν t) ≤
      Eband + L * (Rtail + Rosc) ∧
    L * |a'| ≤ (∫ t in (-(η⁻¹))..(-η), ∫ x, |h t x - a'| ∂ν t) ∧
    (∫ t in (-(η⁻¹))..(-η), ∫ x, |h t x| ∂ν t) ≤
      2 * Eband + 2 * L * (Rtail + Rosc) := by
  classical
  let L := η⁻¹ - η
  let ν := fun t => conjugateKernelMeasure g K 0 p t
  let φ := h (-Tlarge)
  let φZ := fun x => max (-Z) (min Z (φ x))
  let a' := ∫ x, φZ x ∂ν (-Tlarge)
  let u := kernelEvolution g K (-Tlarge) φ
  let u' := kernelEvolution g K (-Tlarge) φZ
  let u'' := kernelEvolution g K (-Tlarge) (fun x => φ x - φZ x)
  let F := fun t => ∫ x, |h t x| ∂ν t
  let A := fun t => ∫ x, |h t x - a'| ∂ν t
  let D := fun t => ∫ x, |h t x - u t x| ∂ν t
  let Rtail := (Real.sqrt Z)⁻¹ * ∫ x, |φ x| ^ (3 / 2 : ℝ) ∂ν (-Tlarge)
  let Rosc := Z * Real.sqrt (2 / η) * Tlarge ^ (-(1 / 2 : ℝ))
  change 0 < L ∧ IntervalIntegrable F volume (-(η⁻¹)) (-η) ∧
    IntervalIntegrable A volume (-(η⁻¹)) (-η) ∧
    IntervalIntegrable D volume (-(η⁻¹)) (-η) ∧
    (∫ t in (-(η⁻¹))..(-η), A t) ≤
      (∫ t in (-(η⁻¹))..(-η), D t) + L * (Rtail + Rosc) ∧
    L * |a'| ≤ (∫ t in (-(η⁻¹))..(-η), A t) ∧
    (∫ t in (-(η⁻¹))..(-η), F t) ≤
      2 * (∫ t in (-(η⁻¹))..(-η), D t) + 2 * L * (Rtail + Rosc)
  have hη1 : η < 1 := hη.2.trans (by norm_num)
  have hi : η < η⁻¹ := by
    have hi1 : 1 < η⁻¹ := (one_lt_inv₀ hη.1).mpr hη1
    exact hη1.trans hi1
  have hL : 0 < L := sub_pos.mpr hi
  have hηpos : 0 < η := hη.1
  have hTpos : 0 < Tlarge := (mul_pos (by norm_num) (inv_pos.mpr hηpos)).trans hT
  have hs0 : -Tlarge < 0 := neg_neg_of_pos hTpos
  have hsa : -Tlarge ≤ -η := by linarith [inv_pos.mpr hη.1]
  have hband (t : ℝ) (ht : t ∈ Icc (-(η⁻¹)) (-η)) : t ∈ Ioo (-Tlarge) 0 := by
    constructor
    · linarith only [hT, ht.1, inv_pos.mpr hη.1]
    · exact ht.2.trans_lt (neg_neg_of_pos hη.1)
  have hsub : Icc (-(η⁻¹)) (-η) ⊆ Icc (-Tlarge) (-η) := by
    intro t ht
    exact ⟨(hband t ht).1.le, ht.2⟩
  have hphysical : Icc (-(η⁻¹)) (-η) ⊆ Icc a 0 := by
    intro t ht
    exact ⟨has.trans (hband t ht).1.le, (hband t ht).2.le⟩
  have hφ : Continuous φ := hh.comp_continuous (continuous_const.prodMk continuous_id)
    (fun x => ⟨⟨le_rfl, hsa⟩, mem_univ x⟩)
  have huc : ContinuousOn (Function.uncurry u) (Icc (-Tlarge) (-η) ×ˢ univ) :=
    (hK.solvesContinuousData (-Tlarge) ⟨has, hs0.trans_le h0B⟩ φ hφ).continuous.mono
      (prod_mono (Icc_subset_Icc le_rfl (neg_nonpos.mpr hη.1.le |>.trans h0B)) Subset.rfl)
  have hhc := hh.mono (prod_mono hsub Subset.rfl)
  have hucc := huc.mono (prod_mono hsub Subset.rfl)
  have hfc (f : ℝ → M → ℝ)
      (hf : ContinuousOn (Function.uncurry f) (Icc (-(η⁻¹)) (-η) ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, f t x ∂ν t) (Icc (-(η⁻¹)) (-η)) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hs0) h0B p hphysical f hf
  have hFi : IntervalIntegrable F volume (-(η⁻¹)) (-η) :=
    (hfc (fun t x => |h t x|) hhc.abs).intervalIntegrable_of_Icc (neg_le_neg hi.le)
  have hAi : IntervalIntegrable A volume (-(η⁻¹)) (-η) :=
    (hfc (fun t x => |h t x - a'|) (hhc.sub continuousOn_const).abs).intervalIntegrable_of_Icc
       (neg_le_neg hi.le)
  have hDi : IntervalIntegrable D volume (-(η⁻¹)) (-η) :=
    (hfc (fun t x => |h t x - u t x|)
      (hhc.sub hucc).abs).intervalIntegrable_of_Icc (neg_le_neg hi.le)
  have hmi : IntervalIntegrable (fun t => ∫ x, h t x ∂ν t) volume (-(η⁻¹)) (-η) :=
    (hfc h hhc).intervalIntegrable_of_Icc (neg_le_neg hi.le)
  have hp (t : ℝ) (ht : t ∈ Icc (-(η⁻¹)) (-η)) : IsProbabilityMeasure (ν t) :=
    hK.isProbabilityMeasure_conjugate (hphysical ht).1 (hphysical ht).2 h0B p
  have hslice (f : ℝ → M → ℝ)
      (hf : ContinuousOn (Function.uncurry f) (Icc (-(η⁻¹)) (-η) ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc (-(η⁻¹)) (-η)) : Integrable (f t) (ν t) := by
    let := hp t ht
    exact (hf.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨ht, mem_univ x⟩)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hpacket := transformation_actual_clipped_evolution_packet hK hg has hs0 h0B hZ hφ hSR p
  have hosc (t : ℝ) (ht : t ∈ Icc (-(η⁻¹)) (-η)) :
      (∫ x, |u' t x - a'| ∂ν t) ≤ Rosc := by
    have hgap : 0 < t + Tlarge := by linarith [(hband t ht).1]
    have hratio : (0 - t) / (t - -Tlarge) ≤ (2 / η) / Tlarge := by
      apply (div_le_div_iff₀ (by linarith : 0 < t - -Tlarge) hTpos).mpr
      have hn : -t ≤ η⁻¹ := by linarith only [ht.1]
      have hhalf : Tlarge / 2 < t + Tlarge := by linarith only [hT, ht.1]
      have hi0 : 0 ≤ η⁻¹ := (inv_pos.mpr hη.1).le
      have hm := mul_le_mul_of_nonneg_left hn hTpos.le
      have hm2 := mul_le_mul_of_nonneg_left hhalf.le hi0
      rw [div_eq_mul_inv]
      nlinarith
    calc
      _ ≤ Z * Real.sqrt ((0 - t) / (t - -Tlarge)) := hpacket.2.2.2.2.1 t (hband t ht)
      _ ≤ Z * Real.sqrt ((2 / η) / Tlarge) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio) hZ.le
      _ = Rosc := by
        dsimp only [Rosc]
        rw [Real.sqrt_div (by positivity), Real.rpow_neg hTpos.le, ← Real.sqrt_eq_rpow]
        ring
  have hpoint (t : ℝ) (ht : t ∈ Icc (-(η⁻¹)) (-η)) :
      A t ≤ D t + (Rtail + Rosc) := by
    have htc : t ∈ Icc (-Tlarge) 0 := Ioo_subset_Icc_self (hband t ht)
    have hiu := hpacket.2.1 t htc
    calc
      A t ≤ ∫ x, |h t x - u t x| + (|u'' t x| + |u' t x - a'|) ∂ν t := by
        apply integral_mono (hslice (fun t x => |h t x - a'|) (hhc.sub continuousOn_const).abs t ht)
          ((hslice (fun t x => |h t x - u t x|) (hhc.sub hucc).abs t ht).add
            (hiu.2.2.1.abs.add hiu.2.2.2.1))
        intro x
        have he := (hpacket.1 t htc x).1
        calc
          |h t x - a'| = |(h t x - u t x) + (u'' t x + (u' t x - a'))| :=
            congrArg abs (by linarith only [he])
          _ ≤ |h t x - u t x| + |u'' t x + (u' t x - a')| := abs_add_le _ _
          _ ≤ _ := add_le_add le_rfl (abs_add_le _ _)
      _ = D t + ((∫ x, |u'' t x| ∂ν t) + ∫ x, |u' t x - a'| ∂ν t) := by
        exact (integral_add (hslice (fun t x => |h t x - u t x|) (hhc.sub hucc).abs t ht)
          (hiu.2.2.1.abs.add hiu.2.2.2.1)).trans
            (congrArg (fun r => D t + r) (integral_add hiu.2.2.1.abs hiu.2.2.2.1))
      _ ≤ _ := add_le_add le_rfl (add_le_add (hpacket.2.2.2.1 t htc) (hosc t ht))
  have hAbound : (∫ t in (-(η⁻¹))..(-η), A t) ≤
      (∫ t in (-(η⁻¹))..(-η), D t) + L * (Rtail + Rosc) := by
    calc
      _ ≤ ∫ t in (-(η⁻¹))..(-η), D t + (Rtail + Rosc) :=
        intervalIntegral.integral_mono_on (neg_le_neg hi.le) hAi
          (hDi.add intervalIntegrable_const) hpoint
      _ = _ := by
        rw [intervalIntegral.integral_add hDi intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [L]
        ring
  have hcenter (t : ℝ) (ht : t ∈ Icc (-(η⁻¹)) (-η)) :
      (∫ x, h t x - a' ∂ν t) = (∫ x, h t x ∂ν t) - a' := by
    let := hp t ht
    rw [integral_sub (hslice h hhc t ht) (integrable_const a')]
    simp
  have hmean : (∫ t in (-(η⁻¹))..(-η), ∫ x, h t x - a' ∂ν t) = -L * a' := by
    calc
      _ = ∫ t in (-(η⁻¹))..(-η), (∫ x, h t x ∂ν t) - a' :=
        intervalIntegral.integral_congr (fun t ht =>
          hcenter t (by simpa [uIcc_of_le (neg_le_neg hi.le)] using ht))
      _ = -L * a' := by
        rw [intervalIntegral.integral_sub hmi intervalIntegrable_const, hzero,
          intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [L]
        ring
  have hacenter : L * |a'| ≤ (∫ t in (-(η⁻¹))..(-η), A t) := by
    calc
      L * |a'| = |∫ t in (-(η⁻¹))..(-η), ∫ x, h t x - a' ∂ν t| := by
        rw [hmean, abs_mul, abs_neg, abs_of_pos hL]
      _ ≤ ∫ t in (-(η⁻¹))..(-η), |∫ x, h t x - a' ∂ν t| :=
        intervalIntegral.abs_integral_le_integral_abs (neg_le_neg hi.le)
      _ ≤ ∫ t in (-(η⁻¹))..(-η), A t := by
        apply intervalIntegral.integral_mono_on (neg_le_neg hi.le)
          ((hfc (fun t x => h t x - a')
            (hhc.sub continuousOn_const)).abs.intervalIntegrable_of_Icc (neg_le_neg hi.le)) hAi
        intro t _ht
        exact abs_integral_le_integral_abs
  have hfinal : (∫ t in (-(η⁻¹))..(-η), F t) ≤
      (∫ t in (-(η⁻¹))..(-η), A t) + L * |a'| := by
    calc
      _ ≤ ∫ t in (-(η⁻¹))..(-η), A t + |a'| := by
        apply intervalIntegral.integral_mono_on (neg_le_neg hi.le) hFi
          (hAi.add intervalIntegrable_const)
        intro t ht
        let := hp t ht
        calc
          F t ≤ ∫ x, |h t x - a'| + |a'| ∂ν t := by
            apply integral_mono (hslice (fun t x => |h t x|) hhc.abs t ht)
              ((hslice (fun t x => |h t x - a'|)
                (hhc.sub continuousOn_const).abs t ht).add (integrable_const _))
            intro x
            calc
              |h t x| = |(h t x - a') + a'| := congrArg abs (by ring)
              _ ≤ _ := abs_add_le _ _
          _ = A t + |a'| := by
            rw [integral_add (hslice (fun t x => |h t x - a'|)
              (hhc.sub continuousOn_const).abs t ht) (integrable_const _)]
            simp [A]
      _ = _ := by
        rw [intervalIntegral.integral_add hAi intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [L]
        ring
  exact ⟨hL, hFi, hAi, hDi, hAbound, hacenter, by linarith only [hfinal, hacenter, hAbound]⟩

end RicciFlow.Bamler.Structure


namespace RicciFlow.Bamler.Structure

private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

private theorem transformation_original_clipped_band_bounds :
  ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ η : ℝ, η ∈ Ioo (0 : ℝ) (1 / 10) →
    ∀ Tlarge : ℝ, 2 * η⁻¹ < Tlarge →
    ∃ b0 : ℝ, 0 < b0 ∧ b0 ≤ min (η / 2) ((2 * Tlarge)⁻¹) ∧
      ∀ γ : ℝ, γ ∈ Ioc (0 : ℝ) (1 / 10) →
      ∀ b : ℝ, 0 < b → b ≤ min b0 η →
      ∀ (E H M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [CompactSpace M] [I.Boundaryless],
      Module.finrank ℝ E = n →
      ∀ {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J),
      IsSolutionOn S → ∀ K : KernelFunction M,
      IsEvolvingHeatKernel S.base.metric (-(b⁻¹)) 0 K →
      MetricFamilyLocallySmoothOn S.base.metric (-(b⁻¹)) 0 →
      Ioo (-(b⁻¹)) 0 ⊆ J.regular → Icc (-(b⁻¹)) 0 ⊆ J.carrier →
      ∀ (p : M) (m : ℕ), m ≤ n →
      ∀ y : Fin (m + 1) → ℝ → M → ℝ,
      (∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i))
        (Icc (-(b⁻¹)) (-b) ×ˢ univ)) →
      (∀ i t, t ∈ Icc (-(b⁻¹)) (-b) → ∀ x,
        HasDerivWithinAt (fun r => y i r x) (sliceLaplacian S.base.metric t (y i t) x)
          (Icc (-(b⁻¹)) (-b)) t) →
      IsStrongSplittingMap S.base.metric K 0 b 1 p (fun i : Fin m => y i.castSucc) →
      (∀ t ∈ Icc (-(b⁻¹)) (-1),
        (∫ x, normGradSqFun (S.base.metric t) (y (Fin.last m) t) x
          ∂conjugateKernelMeasure S.base.metric K 0 p t) ≤ 10 * |t| ^ γ) →
      let g := S.base.metric
      let L := η⁻¹ - η
      let ν := fun t => conjugateKernelMeasure g K 0 p t
      let G := fun t x (i j : Fin (m + 1)) => (g t).inner x
        (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x)
      let w := fun t x => Real.sqrt (Matrix.det (G t x))
      let a := L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, w t x ∂ν t
      let hW := fun t x => w t x - a
      let hMix := fun (i : Fin m) t x => G t x i.castSucc (Fin.last m)
      let Eband := fun h : ℝ → M → ℝ =>
        ∫ t in (-(η⁻¹))..(-η),
          ∫ x, |h t x - kernelEvolution g K (-Tlarge) (h (-Tlarge)) t x| ∂ν t
      let Z := Tlarge ^ (γ / 2 + 1 / 3)
      let R := (C + Real.sqrt (2 / η)) * Tlarge ^ (γ / 2 - 1 / 6)
      (∀ i : Fin (m + 1),
        (L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, G t x i (Fin.last m) ∂ν t) =
          if i = Fin.last m then 1 else 0) →
      0 < Z ∧
      (∫ t in (-(η⁻¹))..(-η), ∫ x, hW t x ∂ν t) = 0 ∧
      (∀ i : Fin m,
        (∫ t in (-(η⁻¹))..(-η), ∫ x, hMix i t x ∂ν t) = 0) ∧
      (∫ t in (-(η⁻¹))..(-η), ∫ x, |hW t x| ∂ν t) ≤
        2 * Eband hW + 2 * L * R ∧
      (∀ i : Fin m,
        Eband (hMix i) ≤
          2 * L * Real.sqrt (10 * b / η) * Tlarge ^ (γ / 2) ∧
        (∫ t in (-(η⁻¹))..(-η), ∫ x, |hMix i t x| ∂ν t) ≤
          4 * L * Real.sqrt (10 * b / η) * Tlarge ^ (γ / 2) + 2 * L * R) := by
  intro n
  obtain ⟨C, hC, hmoment⟩ := transformation_initial_mixed_moment n
  refine ⟨C, hC, ?_⟩
  intro η hη Tlarge hT
  obtain ⟨old, hold, hmoment⟩ := hmoment η hη Tlarge hT
  have hηpos : 0 < η := hη.1
  have hη1 : η < 1 := hη.2.trans (by norm_num)
  have hi1 : 1 < η⁻¹ := (one_lt_inv₀ hη.1).mpr hη1
  have hi : η < η⁻¹ := hη1.trans hi1
  have hT1 : 1 < Tlarge := by linarith only [hT, hi1]
  have hT0 : 0 < Tlarge := zero_lt_one.trans hT1
  let b0 := min old (min (η / 2) ((2 * Tlarge)⁻¹))
  refine ⟨b0, lt_min hold (lt_min (by positivity) (by positivity)), min_le_right _ _, ?_⟩
  intro γ hγ b hb hsmall E H M _ _ _ _ I _ _ _ _ _ _ hn J S hS K hK hg hflow hcarrier
    p m hmn y hy hheat hsplit henergy
  classical
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let g := S.base.metric
  let L := η⁻¹ - η
  let ν := fun t => conjugateKernelMeasure g K 0 p t
  let G := fun t x (i j : Fin (m + 1)) => (g t).inner x
    (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x)
  let w := fun t x => Real.sqrt (Matrix.det (G t x))
  let a := L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, w t x ∂ν t
  let hW := fun t x => w t x - a
  let hMix := fun (i : Fin m) t x => G t x i.castSucc (Fin.last m)
  let Eband := fun h : ℝ → M → ℝ => ∫ t in (-(η⁻¹))..(-η),
    ∫ x, |h t x - kernelEvolution g K (-Tlarge) (h (-Tlarge)) t x| ∂ν t
  let Z := Tlarge ^ (γ / 2 + 1 / 3)
  let R := (C + Real.sqrt (2 / η)) * Tlarge ^ (γ / 2 - 1 / 6)
  change (∀ i : Fin (m + 1), (L⁻¹ * ∫ t in (-(η⁻¹))..(-η),
    ∫ x, G t x i (Fin.last m) ∂ν t) = if i = Fin.last m then 1 else 0) →
    0 < Z ∧ (∫ t in (-(η⁻¹))..(-η), ∫ x, hW t x ∂ν t) = 0 ∧
    (∀ i : Fin m, (∫ t in (-(η⁻¹))..(-η), ∫ x, hMix i t x ∂ν t) = 0) ∧
    (∫ t in (-(η⁻¹))..(-η), ∫ x, |hW t x| ∂ν t) ≤ 2 * Eband hW + 2 * L * R ∧
    (∀ i : Fin m, Eband (hMix i) ≤ 2 * L * Real.sqrt (10 * b / η) * Tlarge ^ (γ / 2) ∧
      (∫ t in (-(η⁻¹))..(-η), ∫ x, |hMix i t x| ∂ν t) ≤
        4 * L * Real.sqrt (10 * b / η) * Tlarge ^ (γ / 2) + 2 * L * R)
  intro hrow
  have hbb0 : b ≤ b0 := hsmall.trans (min_le_left _ _)
  have hbη : b ≤ η := hsmall.trans (min_le_right _ _)
  have hbhalf : b ≤ η / 2 := hbb0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbT : b ≤ (2 * Tlarge)⁻¹ :=
    hbb0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hb1 : b < 1 := hbη.trans_lt hη1
  have hbηlt : b < η := by linarith only [hbhalf, hη.1]
  have hTb : 2 * Tlarge ≤ b⁻¹ := by simpa only [inv_inv] using inv_anti₀ hb hbT
  have has : -(b⁻¹) < -Tlarge := by linarith only [hTb, hT0]
  have hsd : -Tlarge < -η := by linarith only [hT, hi1, hη1]
  have hd0 : -η < 0 := neg_neg_of_pos hη.1
  have hsub : Icc (-Tlarge) (-η) ⊆ Icc (-(b⁻¹)) (-b) :=
    Icc_subset_Icc has.le (neg_le_neg hbη)
  have hsubi : Ioo (-Tlarge) (-η) ⊆ Ioo (-(b⁻¹)) (-b) :=
    Ioo_subset_Ioo has.le (neg_le_neg hbη)
  have hphysical : Icc (-Tlarge) (-η) ⊆ Icc (-(b⁻¹)) 0 :=
    Icc_subset_Icc has.le hd0.le
  have hsubη : Icc (-(η⁻¹)) (-η) ⊆ Icc (-Tlarge) (-η) :=
    Icc_subset_Icc (by linarith only [hT, inv_pos.mpr hη.1]) le_rfl
  have hL : 0 < L := sub_pos.mpr hi
  have hZ : 0 < Z := Real.rpow_pos_of_pos hT0 _
  have hmean : (L⁻¹ * ∫ t in (-(η⁻¹))..(-η),
      ∫ x, G t x (Fin.last m) (Fin.last m) ∂ν t) = 1 := by
    simpa using hrow (Fin.last m)
  have hmom := hmoment γ hγ b hb
    (le_min (hbb0.trans (min_le_left _ _)) hbη) E H M I hn S hS K hK hg hflow hcarrier
    p m hmn y hy hheat hsplit henergy hmean
  have hys (i : Fin (m + 1)) := (hy i).mono (prod_mono hsub Subset.rfl)
  have hmetric := hg.contMDiffOn.mono (prod_mono hphysical Subset.rfl)
  have hpair (i j : Fin (m + 1)) : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => G z.1 z.2 i j) (Icc (-Tlarge) (-η) ×ˢ univ) :=
    gradient_pairing_contMDiffOn_family g hmetric (y i) (y j) (hys i) (hys j)
  have hGc : ContinuousOn (fun z : ℝ × M => G z.1 z.2)
      (Icc (-Tlarge) (-η) ×ˢ univ) :=
    continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (fun j => (hpair i j).continuousOn))
  have hwc : ContinuousOn (Function.uncurry w) (Icc (-Tlarge) (-η) ×ˢ univ) :=
    (continuous_id.matrix_det.comp_continuousOn hGc).sqrt
  have hWc : ContinuousOn (Function.uncurry hW) (Icc (-Tlarge) (-η) ×ˢ univ) :=
    hwc.sub continuousOn_const
  have hMixc (i : Fin m) : ContinuousOn (Function.uncurry (hMix i))
      (Icc (-Tlarge) (-η) ×ˢ univ) := (hpair i.castSucc (Fin.last m)).continuousOn
  have hprob (t : ℝ) (ht : t ∈ Icc (-Tlarge) (-η)) : IsProbabilityMeasure (ν t) :=
    hK.isProbabilityMeasure_conjugate (hphysical ht).1 (hphysical ht).2 le_rfl p
  have hwi (t : ℝ) (ht : t ∈ Icc (-Tlarge) (-η)) : Integrable (w t) (ν t) := by
    let := hprob t ht
    exact (hwc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨ht, mem_univ x⟩)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hwtime : IntervalIntegrable (fun t => ∫ x, w t x ∂ν t)
      volume (-(η⁻¹)) (-η) :=
    ((hK.continuousOn_conjugate_moving_integral hg (has.trans hsd |>.trans hd0)
      le_rfl p hphysical w hwc).mono hsubη).intervalIntegrable_of_Icc (neg_le_neg hi.le)
  have hWzero : (∫ t in (-(η⁻¹))..(-η), ∫ x, hW t x ∂ν t) = 0 := by
    have he (t : ℝ) (ht : t ∈ Icc (-(η⁻¹)) (-η)) :
        (∫ x, hW t x ∂ν t) = (∫ x, w t x ∂ν t) - a := by
      let := hprob t (hsubη ht)
      change (∫ x, w t x - a ∂ν t) = _
      rw [integral_sub (hwi t (hsubη ht)) (integrable_const a)]
      simp
    rw [intervalIntegral.integral_congr (fun t ht =>
      he t (by simpa only [uIcc_of_le (neg_le_neg hi.le)] using ht)),
      intervalIntegral.integral_sub hwtime intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    change _ - (-η - -(η⁻¹)) * (L⁻¹ * _) = 0
    have heL : -η - -(η⁻¹) = L := by dsimp only [L]; ring
    rw [heL, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul, sub_self]
  have hMixzero (i : Fin m) : (∫ t in (-(η⁻¹))..(-η), ∫ x, hMix i t x ∂ν t) = 0 := by
    have hh := hrow i.castSucc
    simp only [Fin.castSucc_ne_last, ite_false] at hh
    exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero hL.ne')
  have hSR (q : ℝ) (hq : q ∈ Ioo (-Tlarge) 0) (x : M) (V : TangentSpace I x) :
      -2 * ricciTensor (g q) x V V ≤ deriv (fun r => (g r).inner x V V) q := by
    have hm := metricDerivAt S hS ⟨q, hflow ⟨has.trans hq.1, hq.2⟩⟩ x V V
    change HasDerivAt _ (-2 * metricRicciAt (g q) x (vec2 V V)) q at hm
    simpa only [SolutionOn.family_metric, metricRicciAt_apply_eq_ricciTensor] using hm.deriv.ge
  have htail {h : ℝ → M → ℝ}
      (hm : (∫ x, |h (-Tlarge) x| ^ (3 / 2 : ℝ) ∂ν (-Tlarge)) ≤
        C * Tlarge ^ (3 * γ / 4)) :
      (Real.sqrt Z)⁻¹ * (∫ x, |h (-Tlarge) x| ^ (3 / 2 : ℝ) ∂ν (-Tlarge)) +
        Z * Real.sqrt (2 / η) * Tlarge ^ (-(1 / 2 : ℝ)) ≤ R := by
    have he : (Real.sqrt Z)⁻¹ * Tlarge ^ (3 * γ / 4) = Tlarge ^ (γ / 2 - 1 / 6) := by
      dsimp only [Z]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le, ← Real.rpow_neg_one,
        ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0]
      congr 1
      ring
    have he' : Z * Tlarge ^ (-(1 / 2 : ℝ)) = Tlarge ^ (γ / 2 - 1 / 6) := by
      dsimp only [Z]
      rw [← Real.rpow_add hT0]
      congr 1
      ring
    calc
      _ ≤ (Real.sqrt Z)⁻¹ * (C * Tlarge ^ (3 * γ / 4)) +
          Z * Real.sqrt (2 / η) * Tlarge ^ (-(1 / 2 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (Real.sqrt_nonneg _))) le_rfl
      _ = R := by
        calc
          _ = C * ((Real.sqrt Z)⁻¹ * Tlarge ^ (3 * γ / 4)) +
              Real.sqrt (2 / η) * (Z * Tlarge ^ (-(1 / 2 : ℝ))) := by ring
          _ = R := by rw [he, he']; dsimp only [R]; ring
  have hWbound := (transformation_actual_clipped_band_estimate hK hg hη hT has.le le_rfl hZ
    hSR p hW hWc hWzero).2.2.2.2.2.2
  have hWfinal : (∫ t in (-(η⁻¹))..(-η), ∫ x, |hW t x| ∂ν t) ≤
      2 * Eband hW + 2 * L * R := by
    exact hWbound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (htail (h := hW) hmom.1) (by positivity : 0 ≤ 2 * L)))
  refine ⟨hZ, hWzero, hMixzero, hWfinal, ?_⟩
  intro i
  have hheati (j : Fin (m + 1)) (t : ℝ) (ht : t ∈ Ioo (-Tlarge) (-η)) (x : M) :
      HasDerivAt (fun r => y j r x) (sliceLaplacian g t (y j t) x) t :=
    (hheat j t (hsub (Ioo_subset_Icc_self ht)) x).hasDerivAt
      (Icc_mem_nhds (hsubi ht).1 (hsubi ht).2)
  have hflowshort : Ioo (-Tlarge) (-η) ⊆ J.regular := by
    intro t ht
    exact hflow ⟨has.trans ht.1, ht.2.trans hd0⟩
  have hcarriershort : Icc (-Tlarge) (-η) ⊆ J.carrier := hphysical.trans hcarrier
  have henergyId := conjugate_heat_gradient_energy S hS hK hg has.le hsd.le hd0 le_rfl
    hflowshort hcarriershort p (y (Fin.last m)) (hys _) (hheati _)
  have hlastNonneg : 0 ≤ ∫ x, normGradSqFun (g (-η)) (y (Fin.last m) (-η)) x ∂ν (-η) :=
    integral_nonneg (fun x => normGradSqFun_nonneg _ _ _)
  have hlastEarly := henergy (-Tlarge) ⟨has.le, by linarith only [hT1]⟩
  rw [abs_neg, abs_of_pos hT0] at hlastEarly
  have hlast : (∫ t in (-Tlarge)..(-η), ∫ x,
      normSq0S (g t) x 2 (hessTensorAt (g t) (y (Fin.last m) t) x) ∂ν t) ≤
      5 * Tlarge ^ γ := by linarith only [henergyId, hlastNonneg, hlastEarly]
  have hstart : splittingStart 0 b 1 = -(b⁻¹) := by simp [splittingStart]
  have hend : splittingEnd 0 b 1 = -b := by simp [splittingEnd]
  have hprefix := hsplit.hessian_energy_le hS hK hg (by rw [hstart]) le_rfl
    (by rw [hstart, hend]; exact (Ioo_subset_Ioo le_rfl (neg_nonpos.mpr hb.le)).trans hflow)
    (by rw [hstart, hend]; exact (Icc_subset_Icc le_rfl (neg_nonpos.mpr hb.le)).trans hcarrier)
    ⟨hb, hb1⟩ (by norm_num) (by rw [hstart]; exact has) hsd.le
    (by rw [hend]; exact neg_lt_neg hbηlt) i
  rw [hstart, hend] at hprefix
  simp only [one_pow, mul_one] at hprefix
  have hleft : b / (-Tlarge - -(b⁻¹)) ≤ 2 * b ^ 2 := by
    have hh : (2 * b)⁻¹ ≤ b⁻¹ - Tlarge := by
      rw [mul_inv_rev]
      have hbmul : b⁻¹ * (1 / 2 : ℝ) = b⁻¹ / 2 := by ring
      rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, hbmul]
      linarith only [hTb]
    have hz : 0 < (2 * b)⁻¹ := by positivity
    have hd := div_le_div_of_nonneg_left hb.le hz hh
    convert hd using 1 <;> field_simp
    ring
  have hright : b / (-b - -η) ≤ 2 * b / η := by
    have hd := div_le_div_of_nonneg_left hb.le (by positivity : 0 < η / 2)
      (by linarith only [hbhalf] : η / 2 ≤ η - b)
    convert hd using 1 <;> field_simp
    ring
  have hbηprod : b * η ≤ 1 := (mul_le_of_le_one_right hb.le hη1.le).trans hb1.le
  have hbsq : b ^ 2 ≤ b / η := by
    apply (le_div_iff₀ hη.1).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hbηprod hb.le]
  have hpref : (∫ t in (-Tlarge)..(-η), ∫ x,
      normSq0S (g t) x 2 (hessTensorAt (g t) (y i.castSucc t) x) ∂ν t) ≤ 2 * b / η := by
    calc
      _ ≤ (b / (-Tlarge - -(b⁻¹)) + b / (-b - -η)) / 2 := hprefix
      _ ≤ 2 * b / η := by
        simp only [div_eq_mul_inv] at hleft hright hbsq ⊢
        nlinarith only [hleft, hright, hbsq]
  have hres := mixed_heatGradient_residual_integral_le S hS hK hg has.le hsd.le hd0 le_rfl
    hflowshort hcarriershort p (y i.castSucc) (y (Fin.last m)) (hys _) (hys _)
    (hheati _) (hheati _)
  have hsqrt : Real.sqrt (2 * b / η) * Real.sqrt (5 * Tlarge ^ γ) =
      Real.sqrt (10 * b / η) * Tlarge ^ (γ / 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    have he : 2 * b / η * (5 * Tlarge ^ γ) = (10 * b / η) * Tlarge ^ γ := by ring
    rw [he, Real.sqrt_mul (by positivity)]
    simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hT0.le]
    congr 2
    ring
  have hresBound : (∫ t in (-Tlarge)..(-η), ∫ x,
      |derivWithin (fun r => hMix i r x) (Icc (-Tlarge) (-η)) t -
        sliceLaplacian g t (hMix i t) x| ∂ν t) ≤
      2 * Real.sqrt (10 * b / η) * Tlarge ^ (γ / 2) := by
    calc
      _ ≤ _ := hres
      _ ≤ 2 * Real.sqrt (2 * b / η) * Real.sqrt (5 * Tlarge ^ γ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpref) (by norm_num))
          (Real.sqrt_le_sqrt hlast) (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by rw [mul_assoc, hsqrt]; ring
  have herror := (transformation_smooth_evolution_error_le hK hg has.le hsd hd0 le_rfl
    p (hMix i) (hpair i.castSucc (Fin.last m))).2.2
      (-(η⁻¹)) (-η) (by linarith only [hT, inv_pos.mpr hη.1]) (neg_le_neg hi.le) le_rfl
  have hE : Eband (hMix i) ≤ 2 * L * Real.sqrt (10 * b / η) * Tlarge ^ (γ / 2) := by
    calc
      _ ≤ _ := herror
      _ ≤ L * (2 * Real.sqrt (10 * b / η) * Tlarge ^ (γ / 2)) := by
        have he : -η - -(η⁻¹) = L := by dsimp only [L]; ring
        rw [he]
        exact mul_le_mul_of_nonneg_left hresBound hL.le
      _ = _ := by ring
  have hbound := (transformation_actual_clipped_band_estimate hK hg hη hT has.le le_rfl hZ
    hSR p (hMix i) (hMixc i) (hMixzero i)).2.2.2.2.2.2
  refine ⟨hE, ?_⟩
  calc
    _ ≤ 2 * Eband (hMix i) + 2 * L * R := hbound.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (htail (h := hMix i) (hmom.2 i))
        (by positivity : 0 ≤ 2 * L)))
    _ ≤ _ := by linarith only [hE]

end RicciFlow.Bamler.Structure


namespace RicciFlow.Bamler.Structure

private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- Uniform strict mixed rows for the original coordinates on the same target band.
Bamler III, arXiv:2009.03243v2, `Lem_transformation_estimates_i/iii/v`,
`eq_h_u_Psi`, `eq_u_pp_CT_gamma`, and the first mixed-gradient conclusion. -/
theorem transformation_uniform_mixed_gradient_smallness :
  ∀ n : ℕ,
    ∀ η : ℝ, η ∈ Ioo (0 : ℝ) (1 / 10) →
    ∃ bStar : ℝ, 0 < bStar ∧ bStar ≤ η / 2 ∧
      bStar ≤ weakSplittingDimensionThreshold n ∧
      ∀ γ : ℝ, γ ≤ 1 / 10 →
      ∀ b : ℝ, 0 < b → b ≤ bStar →
      ∀ (E H M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [CompactSpace M] [I.Boundaryless],
      Module.finrank ℝ E = n →
      ∀ {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J),
      IsSolutionOn S → ∀ K : KernelFunction M,
      IsEvolvingHeatKernel S.base.metric (-(b⁻¹)) 0 K →
      MetricFamilyLocallySmoothOn S.base.metric (-(b⁻¹)) 0 →
      Ioo (-(b⁻¹)) 0 ⊆ J.regular → Icc (-(b⁻¹)) 0 ⊆ J.carrier →
      ∀ (p : M) (m : ℕ),
      ∀ y : Fin (m + 1) → ℝ → M → ℝ,
      (∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i))
        (Icc (-(b⁻¹)) (-b) ×ˢ univ)) →
      (∀ i t, t ∈ Icc (-(b⁻¹)) (-b) → ∀ x,
        HasDerivWithinAt (fun r => y i r x) (sliceLaplacian S.base.metric t (y i t) x)
          (Icc (-(b⁻¹)) (-b)) t) →
      IsStrongSplittingMap S.base.metric K 0 b 1 p (fun i : Fin m => y i.castSucc) →
      (∀ t ∈ Icc (-(b⁻¹)) (-1),
        (∫ x, normGradSqFun (S.base.metric t) (y (Fin.last m) t) x
          ∂conjugateKernelMeasure S.base.metric K 0 p t) ≤ 10 * |t| ^ γ) →
      let g := S.base.metric
      let L := η⁻¹ - η
      let ν := fun t => conjugateKernelMeasure g K 0 p t
      let G := fun t x (i j : Fin (m + 1)) => (g t).inner x
        (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x)
      (∀ i : Fin (m + 1),
        (L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, G t x i (Fin.last m) ∂ν t) =
          if i = Fin.last m then 1 else 0) →
      ∀ i : Fin m,
        (∫ t in (-(η⁻¹))..(-η),
          ∫ x, |(g t).inner x
            (gradientFun (g t) (y i.castSucc t) x)
            (gradientFun (g t) (y (Fin.last m) t) x)| ∂ν t) < η := by
  intro n
  obtain ⟨C, hC, hC5⟩ := transformation_original_clipped_band_bounds n
  intro η hη
  have hηpos : 0 < η := hη.1
  let L := η⁻¹ - η
  have hη1 : η < 1 := hη.2.trans (by norm_num)
  have hi1 : 1 < η⁻¹ := (one_lt_inv₀ hη.1).mpr hη1
  have hL : 0 < L := by dsimp only [L]; linarith only [hη1, hi1]
  let B := 2 * L * (C + Real.sqrt (2 / η))
  have hB : 0 < B := by dsimp only [B]; positivity
  have hdecay : ∀ᶠ T : ℝ in Filter.atTop, T ^ (-(7 / 60 : ℝ)) < η / (2 * B) :=
    Filter.Tendsto.eventually_lt_const (by positivity)
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 60))
  obtain ⟨R0, hR0⟩ := Filter.eventually_atTop.mp hdecay
  let Tlarge := max R0 (max 1 (2 * η⁻¹)) + 1
  have hTR0 : R0 ≤ Tlarge := by
    dsimp only [Tlarge]
    linarith only [le_max_left R0 (max 1 (2 * η⁻¹))]
  have hT1 : 1 < Tlarge := by
    dsimp only [Tlarge]
    linarith only [(le_max_left 1 (2 * η⁻¹)).trans (le_max_right R0 (max 1 (2 * η⁻¹)))]
  have hT : 2 * η⁻¹ < Tlarge := by
    dsimp only [Tlarge]
    linarith only [(le_max_right 1 (2 * η⁻¹)).trans (le_max_right R0 (max 1 (2 * η⁻¹)))]
  have hT0 : 0 < Tlarge := zero_lt_one.trans hT1
  have htail : B * Tlarge ^ (-(7 / 60 : ℝ)) < η / 2 := by
    have hh := mul_lt_mul_of_pos_left (hR0 Tlarge hTR0) hB
    have he : B * (η / (2 * B)) = η / 2 := by field_simp
    rwa [he] at hh
  obtain ⟨b0, hb0, _hb0cap, hC5⟩ := hC5 η hη Tlarge hT
  let A := 4 * L * Tlarge ^ (1 / 20 : ℝ)
  have hA : 0 < A := by dsimp only [A]; positivity
  let q := η / (4 * A)
  have hq : 0 < q := by dsimp only [q]; positivity
  let beta := (η / 10) * q ^ 2
  have hbeta : 0 < beta := by dsimp only [beta]; positivity
  let bStar := min b0 (min (η / 2) (min (weakSplittingDimensionThreshold n) beta))
  have hbStar : 0 < bStar :=
    lt_min hb0 (lt_min (by positivity) (lt_min (weakSplittingDimensionThreshold_spec n).1 hbeta))
  have hcap0 : bStar ≤ b0 := min_le_left _ _
  have hcapη : bStar ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hcapdim : bStar ≤ weakSplittingDimensionThreshold n :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcapbeta : bStar ≤ beta :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨bStar, hbStar, hcapη, hcapdim, ?_⟩
  intro γ hγ b hb hsmall E H M _ _ _ _ I _ _ _ _ _ _ hn J S hS K hK hg hflow hcarrier
    p m y hy hheat hsplit henergy
  have hbdim : b ≤ weakSplittingDimensionThreshold n := hsmall.trans hcapdim
  have hb1 : b < 1 := hbdim.trans_lt (weakSplittingDimensionThreshold_spec n).2
  have hweak : IsWeaklySplit S.base.metric K 0 b 1 p (m : ℤ) := by
    unfold IsWeaklySplit
    simp only [Int.toNat_natCast]
    exact ⟨(fun i : Fin m => y i.castSucc),
      hsplit.isWeakSplittingMap hb hb1 (by norm_num)⟩
  have hdim := hweak.dimension_le_of_small_epsilon hK hg
    (by simp [splittingStart]) le_rfl hb (by norm_num) (by simpa only [hn] using hbdim)
  have hmn : m ≤ n := by simpa only [hn, Int.ofNat_le] using hdim
  have henergyEff : ∀ t ∈ Icc (-(b⁻¹)) (-1),
      (∫ x, normGradSqFun (S.base.metric t) (y (Fin.last m) t) x
        ∂conjugateKernelMeasure S.base.metric K 0 p t) ≤ 10 * |t| ^ (1 / 10 : ℝ) := by
    intro t ht
    have ht0 : t < 0 := ht.2.trans_lt (by norm_num)
    have habs : 1 ≤ |t| := by rw [abs_of_neg ht0]; linarith only [ht.2]
    exact (henergy t ht).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le habs hγ) (by norm_num))
  have hbη : b ≤ η := by linarith only [hsmall.trans hcapη, hη.1]
  have hC5bound := hC5 (1 / 10) ⟨by norm_num, le_rfl⟩ b hb
    (le_min (hsmall.trans hcap0) hbη) E H M I hn S hS K hK hg hflow hcarrier
    p m hmn y hy hheat hsplit henergyEff
  dsimp only at hC5bound ⊢
  intro hrow i
  have hbound := ((hC5bound hrow).2.2.2.2 i).2
  have hbBeta : b ≤ beta := hsmall.trans hcapbeta
  have hroot : Real.sqrt (10 * b / η) ≤ q := by
    have hh : 10 * b / η ≤ q ^ 2 := by
      apply (div_le_iff₀ hη.1).mpr
      dsimp only [beta] at hbBeta
      nlinarith only [hbBeta]
    exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq hq.le)
  have hres : 4 * L * Real.sqrt (10 * b / η) * Tlarge ^ (1 / 20 : ℝ) ≤ η / 4 := by
    have hh := mul_le_mul_of_nonneg_left hroot hA.le
    have he : A * q = η / 4 := by dsimp only [q]; field_simp
    calc
      _ = A * Real.sqrt (10 * b / η) := by dsimp only [A]; ring
      _ ≤ A * q := hh
      _ = η / 4 := he
  have hexp : (1 / 10 : ℝ) / 2 = 1 / 20 := by norm_num
  have hexp' : (1 / 10 : ℝ) / 2 - 1 / 6 = -(7 / 60 : ℝ) := by norm_num
  rw [hexp', hexp] at hbound
  have htail' : 2 * L * ((C + Real.sqrt (2 / η)) * Tlarge ^ (-(7 / 60 : ℝ))) < η / 2 := by
    convert htail using 1
    dsimp only [B]
    ring
  exact hbound.trans_lt (by linarith only [hres, htail', hη.1])

end RicciFlow.Bamler.Structure

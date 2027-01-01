/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.SqrtBound
import RicciFlow.Geometry.Operator.Hessian.NormBound
import RicciFlow.MeasureTheory.Integral.ConcentrationLowerBound
import RicciFlow.Analysis.Integral.Persistence
import RicciFlow.Geometry.Metric.ExplicitPathLength
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Nonnegative deficit persistence on an actual metric family

ER-PDE-nonnegative-deficit-persistence, iteration136. The sharp constants,
closed time slab, actual Hessian tensor, actual probability integrals, and
A=0 case are retained. The proof needs only slice smoothness and time regularity
at the center; it assumes no heat-kernel construction or pseudolocality.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace DifferentialGeometry.Analysis
private lemma quarter_le_of_sqrt_sub_bound {A F G L b r : ℝ}
    (hA : 0 ≤ A) (hG : 0 ≤ G) (hF : 3 * A / 4 ≤ F)
    (hr : r ≤ b * Real.sqrt A)
    (hb : b * Real.sqrt (L / 2) ≤ (Real.sqrt 3 - 1) / 2)
    (hd : |Real.sqrt G - Real.sqrt F| ≤ Real.sqrt (L / 2) * r) : A / 4 ≤ G := by
  have hFp : 0 ≤ F := by linarith
  have hsqF := Real.sq_sqrt hFp
  have hsqG := Real.sq_sqrt hG
  have hsqA := Real.sq_sqrt hA
  have hsq3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsF : Real.sqrt 3 / 2 * Real.sqrt A ≤ Real.sqrt F := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg F)).mp
    rw [mul_pow, div_pow, hsq3, hsqA, hsqF]
    linarith
  have h1 := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg (L / 2))
  have h2 := mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg A)
  have h3 := (abs_le.mp hd).1
  have hsG : Real.sqrt A / 2 ≤ Real.sqrt G := by nlinarith
  nlinarith [Real.sqrt_nonneg A, Real.sqrt_nonneg G]

private lemma persistence_scale_bounds {N L A a b Λ u : ℝ}
    (hN : 0 < N) (hL : 0 < L) (hA : A ∈ Icc 0 N)
    (ha : 0 < a) (hb : 0 < b) (hΛ : 0 < Λ)
    (haN : a ≤ (4 * N)⁻¹) (haL : a ≤ (4 * L)⁻¹)
    (hab : a ≤ b ^ 2 / Λ ^ 2) (hbn : b * Real.sqrt N ≤ 1 / 2)
    (hu : u ∈ Icc 0 (a * A)) :
    a * A ≤ 1 / 4 ∧ L * u ≤ A / 4 ∧ b * Real.sqrt A ≤ 1 / 2 ∧
      Λ * Real.sqrt u ≤ b * Real.sqrt A := by
  have hn := (le_div_iff₀ (by positivity : 0 < 4 * N)).mp (show a ≤ 1 / (4 * N) by simpa using haN)
  have hl := (le_div_iff₀ (by positivity : 0 < 4 * L)).mp (show a ≤ 1 / (4 * L) by simpa using haL)
  have hab' := (le_div_iff₀ (sq_pos_of_pos hΛ)).mp hab
  have h1 := mul_le_mul_of_nonneg_left hA.2 ha.le
  have h2 := mul_le_mul_of_nonneg_left hu.2 hL.le
  have h3 := mul_le_mul_of_nonneg_right hl hA.1
  have h4 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA.2) hb.le
  refine ⟨by nlinarith, by nlinarith, h4.trans hbn, ?_⟩
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hu.1, Real.sq_sqrt hA.1]
  have h5 := mul_le_mul_of_nonneg_left hu.2 (sq_nonneg Λ)
  have h6 := mul_le_mul_of_nonneg_right hab' hA.1
  nlinarith
end DifferentialGeometry.Analysis
namespace DifferentialGeometry.Analysis.Parabolic
open Bundle Manifold Set MeasureTheory
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

lemma deficit_pointwise_persistence
    (g : ℝ → SmoothRiemannianMetric I M) (d : ℝ → M → ℝ) (x : M)
    {N L a b Λ : ℝ} (hN : 0 < N) (hL : 8 * N < L)
    (hds : ∀ r ∈ Icc (-1 / 4 : ℝ) 0, ContMDiff I 𝓘(ℝ, ℝ) ∞ (d r))
    (hdc : ContinuousOn (fun r => d r x) (Icc (-1 / 4 : ℝ) 0))
    (hdt : DifferentiableOn ℝ (fun r => d r x) (Ioo (-1 / 4 : ℝ) 0))
    (hdtime : ∀ r ∈ Ioo (-1 / 4 : ℝ) 0, deriv (fun s => d s x) r ≤ L)
    (hdval : ∀ r ∈ Icc (-1 / 4 : ℝ) 0, ∀ p, d r p ∈ Icc 0 N)
    (hdhess : ∀ r ∈ Icc (-1 / 4 : ℝ) 0, ∀ p,
      riemannianEDistOf (g r) x p < ENNReal.ofReal (2 : ℝ) →
      ∀ v : TangentSpace I p, hessFun (g r) (d r) p v v ≤ L * (g r).inner p v v)
    (ha : 0 < a) (hb : 0 < b) (hΛ : 0 < Λ)
    (haN : a ≤ (4 * N)⁻¹) (haL : a ≤ (4 * L)⁻¹) (hab : a ≤ b ^ 2 / Λ ^ 2)
    (hbn : b * Real.sqrt N ≤ 1 / 2) (hbL : b * Real.sqrt (L / 2) ≤ (Real.sqrt 3 - 1) / 2)
    {u : ℝ} (hu : u ∈ Icc 0 (a * d 0 x)) {y : M}
    (hy : riemannianEDistOf (g (-u)) x y ≤ ENNReal.ofReal (Λ * Real.sqrt u)) :
    d 0 x / 4 ≤ d (-u) y := by
  have hLp : 0 < L := by linarith
  have hzero : (0 : ℝ) ∈ Icc (-1 / 4 : ℝ) 0 := by norm_num
  obtain ⟨haA, hLu, hball, hcontain⟩ := DifferentialGeometry.Analysis.persistence_scale_bounds
    hN hLp (hdval 0 hzero x) ha hb hΛ haN haL hab hbn hu
  have htime : -u ∈ Icc (-1 / 4 : ℝ) 0 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hbnd : d 0 x - d (-u) x ≤ L * u := by
    have hh := (convex_Icc (-1 / 4 : ℝ) 0).image_sub_le_mul_sub_of_deriv_le hdc
      (by simpa only [interior_Icc] using hdt)
      (by simpa only [interior_Icc] using hdtime) (-u) htime 0 hzero (by linarith [hu.1])
    simpa using hh
  have hclose : riemannianEDistOf (g (-u)) x y ≤ ENNReal.ofReal (1 / 2 : ℝ) :=
    hy.trans (ENNReal.ofReal_le_ofReal (hcontain.trans hball))
  have hsqrt := sqrt_sub_le_of_local_hessian_bound (g (-u)) (hds (-u) htime)
    hN.le hL (hdval (-u) htime) x y hclose (hdhess (-u) htime)
  apply DifferentialGeometry.Analysis.quarter_le_of_sqrt_sub_bound (hdval 0 hzero x).1
    (hdval (-u) htime y).1 (by linarith) (r := (riemannianEDistOf (g (-u)) x y).toReal)
    _ hbL hsqrt
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy
  have hh := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hy
  rw [ENNReal.toReal_ofReal (by positivity)] at hh
  exact hh.trans hcontain
end DifferentialGeometry.Analysis.Parabolic
namespace DifferentialGeometry.Analysis.Parabolic
open Bundle Manifold Set MeasureTheory
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

private lemma deficit_integral_persistence
    (g : ℝ → SmoothRiemannianMetric I M) (d : ℝ → M → ℝ) (x : M)
    {N L a b Λ m : ℝ} (hN : 0 < N) (hL : 8 * N < L)
    (hds : ∀ r ∈ Icc (-1 / 4 : ℝ) 0, ContMDiff I 𝓘(ℝ, ℝ) ∞ (d r))
    (hdc : ContinuousOn (fun r => d r x) (Icc (-1 / 4 : ℝ) 0))
    (hdt : DifferentiableOn ℝ (fun r => d r x) (Ioo (-1 / 4 : ℝ) 0))
    (hdval : ∀ r ∈ Icc (-1 / 4 : ℝ) 0, ∀ p, d r p ∈ Icc 0 N)
    (hdjet : ∀ r (hr : r ∈ Icc (-1 / 4 : ℝ) 0), ∀ p,
      riemannianEDistOf (g r) x p < ENNReal.ofReal (2 : ℝ) →
      |derivWithin (fun s => d s p) (Icc (-1 / 4 : ℝ) 0) r| +
        Real.sqrt (normSq0S (g r) p 2
          (hessianSec (metricCov (g r)) (metricCov_smooth (g r)) (d r) (hds r hr) p)) ≤ L)
    (ha : 0 < a) (hb : 0 < b) (hΛ : 0 < Λ) (hm : 0 ≤ m)
    (haN : a ≤ (4 * N)⁻¹) (haL : a ≤ (4 * L)⁻¹) (hab : a ≤ b ^ 2 / Λ ^ 2)
    (hbn : b * Real.sqrt N ≤ 1 / 2) (hbL : b * Real.sqrt (L / 2) ≤ (Real.sqrt 3 - 1) / 2)
    {u : ℝ} (hu : u ∈ Ioc 0 (a * d 0 x)) (μ : Measure M) [IsProbabilityMeasure μ]
    (hmass : ENNReal.ofReal m ≤ μ {y | riemannianEDistOf (g (-u)) x y <
      ENNReal.ofReal (Λ * Real.sqrt u)}) : m * d 0 x / 4 ≤ ∫ y, d (-u) y ∂μ := by
  have hLp : 0 < L := by linarith
  have hzero : (0 : ℝ) ∈ Icc (-1 / 4 : ℝ) 0 := by norm_num
  have htime : -u ∈ Icc (-1 / 4 : ℝ) 0 := by
    have hh := DifferentialGeometry.Analysis.persistence_scale_bounds hN hLp (hdval 0 hzero x)
      ha hb hΛ haN haL hab hbn ⟨hu.1.le, hu.2⟩
    exact ⟨by linarith [hh.1, hu.2], by linarith [hu.1]⟩
  have htimebound : ∀ r ∈ Ioo (-1 / 4 : ℝ) 0, deriv (fun s => d s x) r ≤ L := by
    intro r hr
    have hj := hdjet r ⟨hr.1.le, hr.2.le⟩ x (by
      rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr (by norm_num))
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)] at hj
    linarith [Real.sqrt_nonneg (normSq0S (g r) x 2
      (hessianSec (metricCov (g r)) (metricCov_smooth (g r)) (d r)
        (hds r ⟨hr.1.le, hr.2.le⟩) x)), le_abs_self (deriv (fun s => d s x) r)]
  have hhess : ∀ r ∈ Icc (-1 / 4 : ℝ) 0, ∀ p,
      riemannianEDistOf (g r) x p < ENNReal.ofReal (2 : ℝ) →
      ∀ v : TangentSpace I p, hessFun (g r) (d r) p v v ≤ L * (g r).inner p v v := by
    intro r hr p hp v
    have hj := hdjet r hr p hp
    have hn : Real.sqrt (normSq0S (g r) p 2
        (hessianSec (metricCov (g r)) (metricCov_smooth (g r)) (d r) (hds r hr) p)) ≤ L :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans hj
    exact (le_abs_self _).trans ((abs_hessFun_apply_self_le_norm (g r) (hds r hr) p v).trans
      (mul_le_mul_of_nonneg_right hn (Exponential.gInner_self_nonneg (g r) p v)))
  let S := {y | riemannianEDistOf (g (-u)) x y < ENNReal.ofReal (Λ * Real.sqrt u)}
  have hS : MeasurableSet S := (isOpen_lt (continuous_riemannianEDistOf (g (-u)) x)
    continuous_const).measurableSet
  have hi : Integrable (d (-u)) μ := (hds (-u) htime).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hpoint : ∀ y ∈ S, d 0 x / 4 ≤ d (-u) y := by
    intro y hy
    exact deficit_pointwise_persistence g d x hN hL hds hdc hdt htimebound hdval hhess
      ha hb hΛ haN haL hab hbn hbL ⟨hu.1.le, hu.2⟩ (le_of_lt hy)
  have hmeas : m ≤ (μ S).toReal := by
    have hh := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top μ S)).mpr hmass
    simpa only [ENNReal.toReal_ofReal hm] using hh
  have hlow := mul_measure_le_integral_of_lower_bound hi (fun y => (hdval (-u) htime y).1) hS hpoint
  have hA : 0 ≤ d 0 x := (hdval 0 hzero x).1
  have hh := mul_le_mul_of_nonneg_left hmeas (by positivity : 0 ≤ d 0 x / 4)
  nlinarith [hdval 0 hzero x |>.1]
end DifferentialGeometry.Analysis.Parabolic
namespace DifferentialGeometry.Analysis.Parabolic
open Bundle Manifold Set MeasureTheory
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem nonnegative_deficit_persistence
    (g : ℝ → SmoothRiemannianMetric I M) (d : ℝ → M → ℝ) (x : M)
    {N L a b Λ m : ℝ} (hN : 0 < N) (hL : 8 * N < L)
    (hds : ∀ r ∈ Icc (-1 / 4 : ℝ) 0, ContMDiff I 𝓘(ℝ, ℝ) ∞ (d r))
    (hdc : ContinuousOn (fun r => d r x) (Icc (-1 / 4 : ℝ) 0))
    (hdt : DifferentiableOn ℝ (fun r => d r x) (Ioo (-1 / 4 : ℝ) 0))
    (hdval : ∀ r ∈ Icc (-1 / 4 : ℝ) 0, ∀ p, d r p ∈ Icc 0 N)
    (hdjet : ∀ r (hr : r ∈ Icc (-1 / 4 : ℝ) 0), ∀ p,
      riemannianEDistOf (g r) x p < ENNReal.ofReal (2 : ℝ) →
      |derivWithin (fun s => d s p) (Icc (-1 / 4 : ℝ) 0) r| +
        Real.sqrt (normSq0S (g r) p 2
          (hessianSec (metricCov (g r)) (metricCov_smooth (g r)) (d r) (hds r hr) p)) ≤ L)
    (ha : 0 < a) (hb : 0 < b) (hΛ : 0 < Λ) (hm : 0 < m)
    (haN : a ≤ (4 * N)⁻¹) (haL : a ≤ (4 * L)⁻¹) (hab : a ≤ b ^ 2 / Λ ^ 2)
    (hbn : b * Real.sqrt N ≤ 1 / 2) (hbL : b * Real.sqrt (L / 2) ≤ (Real.sqrt 3 - 1) / 2)
    (μ : ℝ → Measure M)
    (hprob : ∀ u ∈ Ioc (0 : ℝ) (1 / 4), IsProbabilityMeasure (μ u))
    (hmass : ∀ u ∈ Ioc (0 : ℝ) (1 / 4), ENNReal.ofReal m ≤
      μ u {y | riemannianEDistOf (g (-u)) x y < ENNReal.ofReal (Λ * Real.sqrt u)}) :
    (∀ u ∈ Ioc 0 (a * d 0 x), m * d 0 x / 4 ≤ ∫ y, d (-u) y ∂μ u) ∧
    ∀ E : ℝ, 0 ≤ E →
      AEStronglyMeasurable (fun u => 1 / (1 - u) * (∫ y, d (-u) y ∂μ u))
        (volume.restrict (Ioc 0 (a * d 0 x))) →
      1 / 2 * (∫ u in (0 : ℝ)..a * d 0 x, 1 / (1 - u) * (∫ y, d (-u) y ∂μ u)) ≤ E →
      (d 0 x) ^ 2 ≤ 8 * E / (a * m) := by
  have hLp : 0 < L := by linarith
  have hzero : (0 : ℝ) ∈ Icc (-1 / 4 : ℝ) 0 := by norm_num
  have hA := hdval 0 hzero x
  have hT : a * d 0 x ≤ 1 / 4 :=
    (DifferentialGeometry.Analysis.persistence_scale_bounds hN hLp hA ha hb hΛ haN haL hab hbn
      (u := 0) ⟨le_rfl, mul_nonneg ha.le hA.1⟩).1
  have huT {u : ℝ} (hu : u ∈ Ioc 0 (a * d 0 x)) : u ∈ Ioc (0 : ℝ) (1 / 4) :=
    ⟨hu.1, hu.2.trans hT⟩
  have hlow : ∀ u ∈ Ioc 0 (a * d 0 x), m * d 0 x / 4 ≤ ∫ y, d (-u) y ∂μ u := by
    intro u hu
    have : IsProbabilityMeasure (μ u) := hprob u (huT hu)
    exact deficit_integral_persistence g d x hN hL hds hdc hdt hdval hdjet
      ha hb hΛ hm.le haN haL hab hbn hbL hu (μ u) (hmass u (huT hu))
  refine ⟨hlow, ?_⟩
  intro E hE hmeas henergy
  apply DifferentialGeometry.Analysis.sq_le_energy_of_persistent_integral hA.1 ha hm hN.le hT hE
    _ hlow hmeas henergy
  intro u hu
  have : IsProbabilityMeasure (μ u) := hprob u (huT hu)
  have ht : -u ∈ Icc (-1 / 4 : ℝ) 0 := ⟨by linarith [(huT hu).2], by linarith [hu.1]⟩
  have hi : Integrable (d (-u)) (μ u) := (hds (-u) ht).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine ⟨integral_nonneg (fun y => (hdval (-u) ht y).1), ?_⟩
  have hh := integral_mono hi (integrable_const N) (fun y => (hdval (-u) ht y).2)
  simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using hh
end DifferentialGeometry.Analysis.Parabolic

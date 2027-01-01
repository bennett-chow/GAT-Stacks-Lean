/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakSmoothComposition
import RicciFlow.Analysis.Sobolev.VanishingEnergyCutoffDensity
import RicciFlow.Analysis.Sobolev.ScalarLyapunovCutoff
import DifferentialGeometry.Analysis.Calculus.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Native H¹ realization of original finite-energy weak pairs

Bounded smooth flattenings followed by actual geometric cutoffs produce a compact
approximation of the original raw scalar and metric gradient. No native preimage
or global bound on the scalar is assumed.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral DifferentialGeometry.Integral.L2

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

private lemma raw_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma eLpNorm_tendsto_of_integral_sq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ)
    (hlim : Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun n => ‖(hf n).toLp (f n)‖) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
    simpa only [Function.comp_def, ← raw_norm_sq (hf _), Real.sqrt_sq_eq_abs,
      abs_norm, Real.sqrt_zero] using h
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
  simpa only [Function.comp_def, Lp.norm_toLp,
    ENNReal.ofReal_toReal (hf _).eLpNorm_ne_top, ENNReal.ofReal_zero] using h

private lemma integral_sq_tendsto_of_eLpNorm {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : ℕ → X → ℝ} (hf : ∀ n, MemLp (f n) 2 μ)
    (hl : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 0) := by
  have hr := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))).comp hl
  have hn : Tendsto (fun n => ‖(hf n).toLp (f n)‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Lp.norm_toLp, Function.comp_def, ENNReal.toReal_zero] using hr
  simpa only [raw_norm_sq, zero_pow (by decide : 2 ≠ 0)] using hn.pow 2

private def saturation (C η t : ℝ) : ℝ :=
  (Real.smoothAbs (η / 4) (t + (C + η / 2)) -
    Real.smoothAbs (η / 4) (t - (C + η / 2))) / 2

private lemma saturation_smooth (C η : ℝ) : ContDiff ℝ ∞ (saturation C η) :=
  (((Real.smoothAbs.contDiff _).comp (contDiff_id.add contDiff_const)).sub
    ((Real.smoothAbs.contDiff _).comp (contDiff_id.sub contDiff_const))).div_const 2

private lemma saturation_zero (C η : ℝ) (hη : 0 < η) : saturation C η 0 = 0 := by
  dsimp [saturation]
  rw [zero_add, zero_sub, Real.smoothAbs.neg (by positivity)]
  simp

private lemma saturation_identity {C η t : ℝ} (hη : 0 < η)
    (ht : |t| ≤ C + η / 4) : saturation C η t = t := by
  obtain ⟨htl, htr⟩ := abs_le.mp ht
  have hplus : η / 4 ≤ t + (C + η / 2) := by linarith
  have hminus : t - (C + η / 2) ≤ -(η / 4) := by linarith
  dsimp [saturation]
  rw [Real.smoothAbs.eq_self_of_le (by positivity) hplus,
    Real.smoothAbs.eq_neg_of_le (by positivity) hminus]
  ring

private lemma saturation_lipschitz (C η : ℝ) : LipschitzWith 1 (saturation C η) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  have hp := (Real.smoothAbs.lipschitzWith (η / 4)).dist_le_mul
    (t + (C + η / 2)) (s + (C + η / 2))
  have hm := (Real.smoothAbs.lipschitzWith (η / 4)).dist_le_mul
    (t - (C + η / 2)) (s - (C + η / 2))
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_add_right_eq_sub,
    sub_sub_sub_cancel_right] at hp hm
  rw [Real.dist_eq]
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have heq : saturation C η t - saturation C η s =
      ((Real.smoothAbs (η / 4) (t + (C + η / 2)) -
        Real.smoothAbs (η / 4) (s + (C + η / 2))) -
       (Real.smoothAbs (η / 4) (t - (C + η / 2)) -
        Real.smoothAbs (η / 4) (s - (C + η / 2)))) / 2 := by
    dsimp [saturation]
    ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_sub
    (Real.smoothAbs (η / 4) (t + (C + η / 2)) -
      Real.smoothAbs (η / 4) (s + (C + η / 2)))
    (Real.smoothAbs (η / 4) (t - (C + η / 2)) -
      Real.smoothAbs (η / 4) (s - (C + η / 2)))
  linarith

private lemma saturation_bound (C η t : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    |saturation C η t| ≤ C + η := by
  have h := (Real.smoothAbs.lipschitzWith (η / 4)).dist_le_mul
    (t + (C + η / 2)) (t - (C + η / 2))
  have heq : t + (C + η / 2) - (t - (C + η / 2)) = 2 * (C + η / 2) := by ring
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, heq] at h
  rw [abs_of_nonneg (show 0 ≤ 2 * (C + η / 2) by positivity)] at h
  dsimp [saturation]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma saturation_deriv_one {C η t : ℝ} (hη : 0 < η)
    (ht : |t| < C + η / 4) : deriv (saturation C η) t = 1 := by
  have heq : saturation C η =ᶠ[𝓝 t] id := by
    filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds ht] with s hs
    exact saturation_identity hη hs.le
  simpa using heq.deriv_eq


private def flatten (n : ℕ) : ℝ → ℝ := saturation (n + 1) 4
private lemma flatten_smooth (n : ℕ) : ContDiff ℝ ∞ (flatten n) := saturation_smooth _ _
private lemma flatten_zero (n : ℕ) : flatten n 0 = 0 := saturation_zero _ _ (by norm_num)
private lemma flatten_bounds (n : ℕ) (t : ℝ) :
    |flatten n t| ≤ (n : ℝ) + 5 ∧ |flatten n t| ≤ |t| ∧ |deriv (flatten n) t| ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [flatten, add_assoc, show (1 : ℝ) + 4 = 5 by norm_num] using
      saturation_bound ((n : ℝ) + 1) 4 t (by positivity) (by norm_num)
  · have h := (saturation_lipschitz ((n : ℝ) + 1) 4).dist_le_mul t 0
    change dist (flatten n t) (flatten n 0) ≤ (1 : ℝ) * dist t 0 at h
    simpa only [flatten_zero, dist_zero_right, one_mul, Real.norm_eq_abs] using h
  · simpa only [Real.norm_eq_abs, NNReal.coe_one, flatten] using
      norm_deriv_le_of_lipschitz (x₀ := t) (saturation_lipschitz ((n : ℝ) + 1) 4)

private lemma flatten_eventually (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, flatten n t = t ∧ deriv (flatten n) t = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt |t|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have ht : |t| < (n : ℝ) + 1 + 4 / 4 := by linarith
  exact ⟨saturation_identity (by norm_num) ht.le, saturation_deriv_one (by norm_num) ht⟩

private lemma dominated_L2_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {N : X → ℝ} (hN : MemLp N 2 μ)
    (hpos : ∀ x, 0 ≤ N x) (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hb : ∀ n x, ‖f n x‖ ≤ N x)
    (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    (∀ n, MemLp (f n) 2 μ) ∧
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have hm n : MemLp (f n) 2 μ := hN.mono' (hf n) (ae_of_all _ (hb n))
  refine ⟨hm, eLpNorm_tendsto_of_integral_sq hm ?_⟩
  have hb' n : ∀ᵐ x ∂μ, ‖f n x ^ 2‖ ≤ N x ^ 2 := by
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hh := (sq_le_sq₀ (norm_nonneg _) (hpos x)).mpr (hb n x)
    simpa only [Real.norm_eq_abs, sq_abs] using hh
  have hp : ∀ᵐ x ∂μ, Tendsto (fun n => f n x ^ 2) atTop (𝓝 (0 : ℝ)) :=
    ae_of_all _ (fun x => by simpa using (hl x).pow 2)
  have hh := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => f n x ^ 2) (f := fun _ => (0 : ℝ)) (fun x => N x ^ 2)
    (fun n => (hf n).pow 2) hN.integrable_sq hb' hp
  simpa only [integral_zero] using hh

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private lemma flatten_scalar_tendsto {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g)) :
    Tendsto (fun n => eLpNorm (fun x => flatten n (u x) - u x) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  refine (dominated_L2_zero (hu.norm.const_mul 2) (fun x => by positivity)
    (fun n => ((flatten_smooth n).continuous.comp_aestronglyMeasurable
      hu.aestronglyMeasurable).sub hu.aestronglyMeasurable) ?_ ?_).2
  · intro n x
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by
      change |flatten n (u x)| + |u x| ≤ 2 * ‖u x‖
      rw [Real.norm_eq_abs]
      linarith [(flatten_bounds n (u x)).2.1])
  · intro x
    apply tendsto_const_nhds.congr'
    exact (flatten_eventually (u x)).mono (fun n hn => by
      change 0 = flatten n (u x) - u x
      rw [hn.1, sub_self])

omit [I.Boundaryless] in
private lemma flatten_metric_tendsto {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g)) :
    Tendsto (fun n => eLpNorm (fun x => Real.sqrt
      (g.inner x (deriv (flatten n) (u x) • G x - G x)
        (deriv (flatten n) (u x) • G x - G x))) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  let N := fun x => Real.sqrt (g.inner x (G x) (G x))
  have hid (n : ℕ) (x : M) : Real.sqrt
      (g.inner x (deriv (flatten n) (u x) • G x - G x)
        (deriv (flatten n) (u x) • G x - G x)) =
      |deriv (flatten n) (u x) - 1| * N x := by
    rw [show deriv (flatten n) (u x) • G x - G x =
      (deriv (flatten n) (u x) - 1) • G x by module, sqrt_inner_smul]
  simp_rw [hid]
  refine (dominated_L2_zero (hGn.const_mul 2) (fun x => by change 0 ≤ 2 * Real.sqrt _; positivity)
    (fun n => ?_) ?_ ?_).2
  · have hm := (((flatten_smooth n).continuous_deriv (by simp)).comp_aestronglyMeasurable
      hu.aestronglyMeasurable).sub (aestronglyMeasurable_const (b := (1 : ℝ)))
    have hh := hm.norm.mul hGn.aestronglyMeasurable
    simpa only [Real.norm_eq_abs, Pi.mul_def, Pi.sub_def, N] using hh
  · intro n x
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have ht := abs_sub (deriv (flatten n) (u x)) 1
    norm_num only [abs_one] at ht
    linarith [(flatten_bounds n (u x)).2.2]
  · intro x
    apply tendsto_const_nhds.congr'
    exact (flatten_eventually (u x)).mono (fun n hn => by
      change 0 = |deriv (flatten n) (u x) - 1| * N x
      rw [hn.2, sub_self, abs_zero, zero_mul])

omit [I.Boundaryless] in
private lemma smooth_memLp (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    MemLp f 2 (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  exact hf.continuous.memLp_of_hasCompactSupport hfc

private lemma smooth_metric_length_memLp (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    MemLp (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
      (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  let Z := gradG g ⟨f, hf⟩
  have hcont : Continuous (fun x => Real.sqrt (g.inner x (Z x) (Z x))) :=
    Real.continuous_sqrt.comp (TangentBundle.continuous_g_inner_of_smooth_sections g Z Z)
  apply hcont.memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hfc
  intro x hx
  by_contra hxnot
  have hzero : gradFun g f x = 0 := by
    by_contra hne
    exact hxnot (support_gradFun_subset g f hne)
  apply hx
  change Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) = 0
  rw [hzero]
  simp only [map_zero, Real.sqrt_zero]

private lemma metric_error_memLp
    {g : SmoothRiemannianMetric I M} {u f : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    MemLp (fun x => Real.sqrt (g.inner x (gradFun g f x - G x)
      (gradFun g f x - G x))) 2 (riemannianVolumeMeasure I M g) := by
  let Z := gradG g ⟨f, hf⟩
  have hZself : Continuous (fun x => g.inner x (Z x) (Z x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g Z Z
  have hGself : AEStronglyMeasurable (fun x => g.inner x (G x) (G x))
      (riemannianVolumeMeasure I M g) := by
    refine (hGn.aestronglyMeasurable.pow 2).congr (Eventually.of_forall fun x => ?_)
    exact Real.sq_sqrt (metric_inner_self_nonneg g x (G x))
  have hself : AEStronglyMeasurable (fun x => g.inner x (Z x - G x) (Z x - G x))
      (riemannianVolumeMeasure I M g) := by
    refine ((hZself.aestronglyMeasurable.add hGself).sub
      ((hG.pairing_aestronglyMeasurable Z).const_mul 2)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, map_sub, sub_apply]
    rw [g.symm x (Z x) (G x)]
    ring
  have hmeas := Real.continuous_sqrt.comp_aestronglyMeasurable hself
  apply ((smooth_metric_length_memLp g hf hfc).add hGn).mono' hmeas
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt (g.inner x (gradFun g f x - G x) (gradFun g f x - G x)) ≤ _
  have h := sqrt_inner_add_le g x (gradFun g f x) (-G x)
  simpa only [sub_eq_add_neg, map_neg, neg_apply, neg_neg, Pi.add_apply] using h


/-- Vanishing-energy cutoffs approximate arbitrary finite-energy raw weak pairs;
no scalar boundedness or caller-supplied approximation is required. -/
theorem HasWeakRiemannianGradLp.exists_metricL2_approx_of_vanishing_cutoffs
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (χ : ℕ → M → ℝ) (hχ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k))
    (hχc : ∀ k, HasCompactSupport (χ k))
    (hχb : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun k => χ k x) atTop (𝓝 1))
    (hχenergy : Tendsto (fun k => eLpNorm
      (fun x => Real.sqrt (g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x))) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0)) :
    ∃ v : ℕ → M → ℝ,
      (∀ n, ContMDiff I 𝓘(ℝ) ∞ (v n) ∧ HasCompactSupport (v n)) ∧
      Tendsto (fun n => eLpNorm (fun x => v n x - u x) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => Real.sqrt
        (g.inner x (gradFun g (v n) x - G x) (gradFun g (v n) x - G x))) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let f := fun n x => flatten n (u x)
  let W := fun n x => deriv (flatten n) (u x) • G x
  have hbounded (n : ℕ) := smooth_comp_metricL2 g hu hGn (flatten n) (flatten_smooth n)
    (flatten_zero n) 1 (fun t => (flatten_bounds n t).2.2)
  choose hf hW _ using hbounded
  have hp (n : ℕ) := hG.smooth_comp hu hGn (flatten n) (flatten_smooth n)
    (flatten_zero n) 1 (fun t => (flatten_bounds n t).2.2)
  have hv (n : ℕ) := (hp n).exists_smooth_compactSupport_metricL2_approx_of_cutoffs
    (hf n) (hW n) ⟨(n : ℝ) + 5, fun x => (flatten_bounds n (u x)).1⟩
    χ hχ hχc hχb hχlim hχenergy
  choose v hv hvs hvG using hv
  let ε : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hev n : ∀ᶠ k in atTop,
      eLpNorm (fun x => v n k x - f n x) 2 μ ≤ ε n ∧
      eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g (v n k) x - W n x)
        (gradFun g (v n k) x - W n x))) 2 μ ≤ ε n := by
    have heps : (0 : ℝ≥0∞) < ε n := ENNReal.ofReal_pos.mpr (by positivity)
    exact ((hvs n).eventually (gt_mem_nhds heps)).and
      ((hvG n).eventually (gt_mem_nhds heps)) |>.mono (fun _ h => ⟨h.1.le, h.2.le⟩)
  obtain ⟨k, _, hk⟩ := extraction_forall_of_eventually hev
  have hs n : eLpNorm (fun x => v n (k n) x - u x) 2 μ ≤
      ε n + eLpNorm (fun x => f n x - u x) 2 μ := by
    have heq : (fun x => v n (k n) x - u x) =
        (fun x => v n (k n) x - f n x) + (fun x => f n x - u x) := by
      funext x
      simp only [Pi.add_apply]
      ring
    rw [heq]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (hk n).1 le_rfl)
  have hg n : eLpNorm (fun x => Real.sqrt (g.inner x
      (gradFun g (v n (k n)) x - G x) (gradFun g (v n (k n)) x - G x))) 2 μ ≤
      ε n + eLpNorm (fun x => Real.sqrt (g.inner x (W n x - G x) (W n x - G x))) 2 μ := by
    let A := fun x => Real.sqrt (g.inner x (gradFun g (v n (k n)) x - W n x)
      (gradFun g (v n (k n)) x - W n x))
    let B := fun x => Real.sqrt (g.inner x (W n x - G x) (W n x - G x))
    calc
      _ ≤ eLpNorm (A + B) 2 μ := by
        apply eLpNorm_mono_ae_real
          (metric_error_memLp hG hGn (hv n (k n)).1 (hv n (k n)).2).aestronglyMeasurable
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        have heq : gradFun g (v n (k n)) x - G x =
            (gradFun g (v n (k n)) x - W n x) + (W n x - G x) := by module
        rw [heq]
        exact sqrt_inner_add_le g x _ _
      _ ≤ eLpNorm A 2 μ + eLpNorm B 2 μ := eLpNorm_add_le (by norm_num)
      _ ≤ _ := add_le_add (hk n).2 le_rfl
  exact ⟨fun n => v n (k n), fun n => hv n (k n),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hε.add (flatten_scalar_tendsto hu))
      (fun _ => zero_le) hs,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hε.add (flatten_metric_tendsto hu hGn))
      (fun _ => zero_le) hg⟩

omit [I.Boundaryless] in
private lemma weak_congr {g : SmoothRiemannianMetric I M} {u v : M → ℝ}
    {G Z : ∀ x : M, TangentSpace I x} (hG : HasWeakRiemannianGradLp g u G)
    (hu : v =ᵐ[riemannianVolumeMeasure I M g] u)
    (hz : (fun x => (Z x : E)) =ᵐ[riemannianVolumeMeasure I M g] (fun x => (G x : E))) :
    HasWeakRiemannianGradLp g v Z := by
  have hp (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      (fun x => g.inner x (Z x) (X x)) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => g.inner x (G x) (X x)) := by
    filter_upwards [hz] with x hx
    rw [hx]
  refine ⟨fun X => (hG.1 X).congr (hp X).symm, ?_⟩
  intro X hX
  have hr : (fun x => v x * divergenceG g X x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => u x * divergenceG g X x) := by
    filter_upwards [hu] with x hx
    rw [hx]
  rw [integral_congr_ae (hp X), integral_congr_ae hr]
  exact hG.2 X hX


/-- An arbitrary original finite-energy weak pair has a unique native H¹ realization
under a smooth proper finite-energy exhaustion, with a constructed physical approximation. -/
theorem HasWeakRiemannianGradLp.exists_unique_nativeH1_of_finite_energy_proper
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell)
    (hpos : ∀ x, 1 ≤ ell x) (hproper : IsProperMap ell)
    (henergy : Integrable (fun x => g.inner x (gradFun g ell x) (gradFun g ell x))
      (riemannianVolumeMeasure I M g)) :
  let μ := riemannianVolumeMeasure I M g
  Integrable (fun x => (u x) ^ 2) μ ∧
  Integrable (fun x => g.inner x (G x) (G x)) μ ∧
  (∀ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
    HasCompactSupport (fun x : M => (X x : E)) →
    Integrable (fun x => g.inner x (G x) (X x)) μ ∧
    Integrable (fun x => u x * divergenceG g X x) μ) ∧
  ∃ (v : ℕ → M → ℝ)
    (hv : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (v n) ∧ HasCompactSupport (v n))
    (a : TensorH1Compl g 0 0),
    (∀ n, Integrable (fun x => (v n x - u x) ^ 2) μ ∧
      Integrable (fun x => g.inner x (gradFun g (v n) x - G x)
        (gradFun g (v n) x - G x)) μ) ∧
    Tendsto (fun n => eLpNorm (fun x => v n x - u x) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => Real.sqrt
      (g.inner x (gradFun g (v n) x - G x) (gradFun g (v n) x - G x))) 2 μ)
      atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, (v n x - u x) ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, g.inner x (gradFun g (v n) x - G x)
      (gradFun g (v n) x - G x) ∂μ) atTop (𝓝 0) ∧
    scalarH1ToL2 g a = hu.toLp u ∧
    (fun x => scalarH1ToL2 g a x) =ᵐ[μ] u ∧
    (fun x => (scalarGlobalGradient g a x : E)) =ᵐ[μ] (fun x => (G x : E)) ∧
    (∀ b : TensorH1Compl g 0 0, (fun x => scalarH1ToL2 g b x) =ᵐ[μ] u → b = a) ∧
    ‖a‖ ^ 2 = (∫ x, (u x) ^ 2 ∂μ) + ∫ x, g.inner x (G x) (G x) ∂μ ∧
    Tendsto (fun n => smoothToTensorH1Compl g 0 0
      ⟨SmoothCcTensor.ofScalar g (v n) (hv n).1 (hv n).2⟩) atTop (𝓝 a) ∧
    (∀ (w : M → ℝ) (Z : ∀ x : M, TangentSpace I x),
      w =ᵐ[μ] u → (fun x => (Z x : E)) =ᵐ[μ] (fun x => (G x : E)) →
      ∃ (hw : MemLp w 2 μ)
        (hZn : MemLp (fun x => Real.sqrt (g.inner x (Z x) (Z x))) 2 μ),
        HasWeakRiemannianGradLp g w Z ∧
        scalarH1ToL2 g a = hw.toLp w ∧
        (fun x => (scalarGlobalGradient g a x : E)) =ᵐ[μ] (fun x => (Z x : E)) ∧
        ‖a‖ ^ 2 = (∫ x, (w x) ^ 2 ∂μ) + ∫ x, g.inner x (Z x) (Z x) ∂μ ∧
        (∀ n, eLpNorm (fun x => v n x - w x) 2 μ =
            eLpNorm (fun x => v n x - u x) 2 μ ∧
          eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g (v n) x - Z x)
            (gradFun g (v n) x - Z x))) 2 μ =
          eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g (v n) x - G x)
            (gradFun g (v n) x - G x))) 2 μ) ∧
        ‖hZn.toLp (fun x => Real.sqrt (g.inner x (Z x) (Z x)))‖ =
          ‖hGn.toLp (fun x => Real.sqrt (g.inner x (G x) (G x)))‖) := by
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨_, χ, _, hχ, hl, _, he⟩ :=
    exists_scalar_cutoffs_of_finite_energy_proper g ell hell hpos hproper henergy
  obtain ⟨v, hv, hscalar, hmetric⟩ := hG.exists_metricL2_approx_of_vanishing_cutoffs
    hu hGn χ (fun n => (hχ n).1) (fun n => (hχ n).2.1) (fun n => (hχ n).2.2.1)
    (ae_of_all _ hl) he
  obtain ⟨a, ha, hJa, hGi, hnorm⟩ :=
    hG.exists_tendsto_tensorH1Compl_of_metricL2_approx hu hGn v hv hscalar hmetric
  change scalarH1ToL2 g a = hu.toLp u at hJa
  have hraw : (fun x => scalarH1ToL2 g a x) =ᵐ[μ] u := by
    rw [hJa]
    exact hu.coeFn_toLp
  have hfield : (fun x => (scalarGlobalGradient g a x : E)) =ᵐ[μ]
      (fun x => (G x : E)) := by
    have hh := (scalarGlobalGradient_hasWeakRiemannianGradLp g a).ae_eq_on_open hG
      (Lp.memLp _) hu (scalarGlobalGradient_energy g a).2.1 hGn isOpen_univ
      (by simpa only [Measure.restrict_univ] using hraw)
    simpa only [Measure.restrict_univ] using hh
  have his n : MemLp (fun x => v n x - u x) 2 μ :=
    (smooth_memLp g (hv n).1 (hv n).2).sub hu
  have hig n := metric_error_memLp hG hGn (hv n).1 (hv n).2
  have hn : ‖a‖ ^ 2 = (∫ x, u x ^ 2 ∂μ) + ∫ x, g.inner x (G x) (G x) ∂μ := by
    rw [hnorm, raw_norm_sq hu]
  refine ⟨hu.integrable_sq, hGi, ?_, v, hv, a, ?_, hscalar, hmetric,
    integral_sq_tendsto_of_eLpNorm his hscalar, ?_, hJa, hraw, hfield, ?_, hn, ha, ?_⟩
  · intro X hX
    have hh := hG.smooth_comp_test hu hGn id contDiff_id rfl 1
      (fun t => by simp) X hX
    simp only [deriv_id, id_eq, one_smul] at hh
    exact ⟨hh.1, hh.2.1⟩
  · intro n
    refine ⟨(his n).integrable_sq, ?_⟩
    simpa only [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] using (hig n).integrable_sq
  · simpa only [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] using
      integral_sq_tendsto_of_eLpNorm hig hmetric
  · intro b hb
    apply scalarH1ToL2_injective g
    exact Lp.ext (hb.trans hraw.symm)
  · intro w Z hw hZ
    have hwL := hu.ae_eq hw.symm
    have hNeq : (fun x => Real.sqrt (g.inner x (Z x) (Z x))) =ᵐ[μ]
        (fun x => Real.sqrt (g.inner x (G x) (G x))) := by
      filter_upwards [hZ] with x hx
      rw [hx]
    have hZL := hGn.ae_eq hNeq.symm
    refine ⟨hwL, hZL, weak_congr hG hw hZ, ?_, hfield.trans hZ.symm, ?_, ?_, ?_⟩
    · rw [hJa]
      exact hu.toLp_congr hwL hw.symm
    · rw [hn]
      congr 1
      · apply integral_congr_ae
        filter_upwards [hw] with x hx
        rw [hx]
      · apply integral_congr_ae
        filter_upwards [hZ] with x hx
        rw [hx]
    · intro n
      constructor <;> apply eLpNorm_congr_ae
      · filter_upwards [hw] with x hx
        rw [hx]
      · filter_upwards [hZ] with x hx
        rw [hx]
    · exact congrArg norm (hZL.toLp_congr hGn hNeq)

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1SmoothComposition
import DifferentialGeometry.Analysis.Calculus.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bounded native scalar H¹ truncation

Symmetric smooth-absolute-value approximations construct clipping with its
explicit half-boundary gradient coefficient and whole native recovery.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure

/-- Scalar clipping at the symmetric levels minus R and R. -/
def scalarClip (R t : ℝ) : ℝ := max (-R) (min R t)

/-- Symmetric clipping coefficient, equal to one half at either clipping level. -/
def scalarClipCoeff (R t : ℝ) : ℝ :=
  if |t| < R then 1 else if R < |t| then 0 else 1 / 2

/-- The actual pinned smooth-absolute-value regularization of scalar clipping. -/
def scalarClipRegularization (R ε t : ℝ) : ℝ :=
  (Real.smoothAbs ε (t + R) - Real.smoothAbs ε (t - R)) / 2

private lemma clip_left {R t : ℝ} (h : t ≤ -R) : scalarClip R t = -R :=
  max_eq_left ((min_le_right R t).trans h)

private lemma clip_middle {R t : ℝ} (hl : -R ≤ t) (hr : t ≤ R) : scalarClip R t = t := by
  rw [scalarClip, min_eq_right hr, max_eq_right hl]

private lemma clip_right {R t : ℝ} (hR : 0 ≤ R) (h : R ≤ t) : scalarClip R t = R := by
  rw [scalarClip, min_eq_left h, max_eq_right (by linarith)]

private lemma clip_bounds (R : ℝ) (hR : 0 < R) (t : ℝ) :
    |scalarClip R t| ≤ R ∧ |scalarClip R t| ≤ |t| := by
  by_cases hl : t ≤ -R
  · rw [clip_left hl, abs_neg, abs_of_pos hR]
    exact ⟨le_rfl, by rw [abs_of_neg (by linarith : t < 0)]; linarith⟩
  by_cases hr : R ≤ t
  · rw [clip_right hR.le hr, abs_of_pos hR, abs_of_pos (lt_of_lt_of_le hR hr)]
    exact ⟨le_rfl, hr⟩
  rw [clip_middle (by linarith) (by linarith)]
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, le_rfl⟩

private lemma clip_abs_formula (R : ℝ) (hR : 0 < R) (t : ℝ) :
    scalarClip R t = (|t + R| - |t - R|) / 2 := by
  by_cases hl : t ≤ -R
  · rw [clip_left hl, abs_of_nonpos (by linarith : t + R ≤ 0),
      abs_of_nonpos (by linarith : t - R ≤ 0)]
    ring
  by_cases hr : R ≤ t
  · rw [clip_right hR.le hr, abs_of_nonneg (by linarith : 0 ≤ t + R),
      abs_of_nonneg (by linarith : 0 ≤ t - R)]
    ring
  rw [clip_middle (by linarith) (by linarith), abs_of_nonneg (by linarith : 0 ≤ t + R),
    abs_of_nonpos (by linarith : t - R ≤ 0)]
  ring

private lemma clip_odd (R : ℝ) (hR : 0 < R) (t : ℝ) : scalarClip R (-t) = -scalarClip R t := by
  rw [clip_abs_formula R hR, clip_abs_formula R hR]
  rw [show -t + R = -(t - R) by ring, show -t - R = -(t + R) by ring, abs_neg, abs_neg]
  ring

private lemma coefficient_bounds (R t : ℝ) : 0 ≤ scalarClipCoeff R t ∧ scalarClipCoeff R t ≤ 1 := by
  unfold scalarClipCoeff
  split_ifs <;> norm_num

private lemma coefficient_formula (R : ℝ) (hR : 0 < R) (t : ℝ) :
    scalarClipCoeff R t = (Real.sign (t + R) - Real.sign (t - R)) / 2 := by
  by_cases hi : |t| < R
  · obtain ⟨hl, hr⟩ := abs_lt.mp hi
    rw [scalarClipCoeff, ite_eq_left hi, Real.sign_of_pos (by linarith : 0 < t + R),
      Real.sign_of_neg (by linarith : t - R < 0)]
    norm_num
  by_cases ho : R < |t|
  · rw [scalarClipCoeff, ite_eq_right hi, ite_eq_left ho]
    rcases lt_abs.mp ho with hn | hp
    · rw [Real.sign_of_pos (by linarith : 0 < t + R),
        Real.sign_of_pos (by linarith : 0 < t - R)]
      norm_num
    · rw [Real.sign_of_neg (by linarith : t + R < 0),
        Real.sign_of_neg (by linarith : t - R < 0)]
      norm_num
  have he : |t| = R := le_antisymm (le_of_not_gt ho) (le_of_not_gt hi)
  rw [scalarClipCoeff, ite_eq_right hi, ite_eq_right ho]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at he
    subst t
    rw [sub_self, Real.sign_zero, Real.sign_of_pos (by linarith : 0 < R + R)]
    norm_num
  · rw [abs_of_nonpos ht] at he
    have ht' : t = -R := by linarith
    rw [ht', neg_add_cancel, Real.sign_zero, Real.sign_of_neg (by linarith : -R - R < 0)]
    norm_num

private lemma regularization_smooth (R ε : ℝ) : ContDiff ℝ ∞ (scalarClipRegularization R ε) :=
  (((Real.smoothAbs.contDiff _).comp (contDiff_id.add contDiff_const)).sub
    ((Real.smoothAbs.contDiff _).comp (contDiff_id.sub contDiff_const))).div_const 2

private lemma regularization_zero (R ε : ℝ) (hε : 0 < ε) : scalarClipRegularization R ε 0 = 0 := by
  dsimp [scalarClipRegularization]
  rw [zero_add, zero_sub, Real.smoothAbs.neg hε.ne']
  simp

private lemma regularization_lipschitz (R ε : ℝ) :
    LipschitzWith 1 (scalarClipRegularization R ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  have hp := (Real.smoothAbs.lipschitzWith ε).dist_le_mul (t + R) (s + R)
  have hm := (Real.smoothAbs.lipschitzWith ε).dist_le_mul (t - R) (s - R)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_add_right_eq_sub,
    sub_sub_sub_cancel_right] at hp hm
  rw [Real.dist_eq]
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have heq : scalarClipRegularization R ε t - scalarClipRegularization R ε s =
      ((Real.smoothAbs ε (t + R) - Real.smoothAbs ε (s + R)) -
        (Real.smoothAbs ε (t - R) - Real.smoothAbs ε (s - R))) / 2 := by
    dsimp [scalarClipRegularization]
    ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_sub (Real.smoothAbs ε (t + R) - Real.smoothAbs ε (s + R))
    (Real.smoothAbs ε (t - R) - Real.smoothAbs ε (s - R))
  linarith

private lemma regularization_bounds (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) (t : ℝ) :
    |scalarClipRegularization R ε t| ≤ R ∧ |scalarClipRegularization R ε t| ≤ |t| := by
  constructor
  · have h := (Real.smoothAbs.lipschitzWith ε).dist_le_mul (t + R) (t - R)
    have he : t + R - (t - R) = 2 * R := by ring
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, he,
      abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hR)] at h
    dsimp only [scalarClipRegularization]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · have h := (regularization_lipschitz R ε).dist_le_mul t 0
    simpa only [regularization_zero R ε hε, dist_zero_right, NNReal.coe_one,
      one_mul, Real.norm_eq_abs] using h

private lemma regularization_deriv_bound (R ε t : ℝ) :
    |deriv (scalarClipRegularization R ε) t| ≤ 1 := by
  simpa only [Real.norm_eq_abs, NNReal.coe_one] using
    norm_deriv_le_of_lipschitz (x₀ := t) (regularization_lipschitz R ε)

private def clipEpsilon (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma clipEpsilon_pos (n : ℕ) : 0 < clipEpsilon n := by
  dsimp only [clipEpsilon]
  positivity

private lemma clipEpsilon_tendsto : Tendsto clipEpsilon atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma smoothAbs_tendsto (t : ℝ) :
    Tendsto (fun n => Real.smoothAbs (clipEpsilon n) t) atTop (𝓝 |t|) := by
  have h : Tendsto (fun n => Real.smoothAbs (clipEpsilon n) t - |t|) atTop (𝓝 0) :=
    squeeze_zero (fun n => (Real.smoothAbs.sub_abs_mem_Icc (clipEpsilon_pos n) t).1)
      (fun n => (Real.smoothAbs.sub_abs_mem_Icc (clipEpsilon_pos n) t).2)
      (by simpa using clipEpsilon_tendsto.const_mul 2)
  simpa only [sub_add_cancel, zero_add] using h.add_const |t|

private lemma smoothAbs_deriv_tendsto (t : ℝ) :
    Tendsto (fun n => deriv (Real.smoothAbs (clipEpsilon n)) t) atTop (𝓝 (Real.sign t)) := by
  rcases lt_trichotomy t 0 with hn | hz | hp
  · rw [Real.sign_of_neg hn]
    apply Tendsto.congr' _ (tendsto_const_nhds (x := (-1 : ℝ)))
    filter_upwards [clipEpsilon_tendsto.eventually (gt_mem_nhds (by linarith : 0 < -t))]
      with n hε
    rw [Real.smoothAbs.deriv, Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (mul_pos (by norm_num) (clipEpsilon_pos n))).mpr (by linarith))]
    norm_num
  · subst t
    simpa only [Real.sign_zero, (Real.smoothAbs.deriv_eq_zero_iff
      (clipEpsilon_pos _).ne' 0).mpr rfl] using (tendsto_const_nhds (x := (0 : ℝ)))
  · rw [Real.sign_of_pos hp]
    apply Tendsto.congr' _ (tendsto_const_nhds (x := (1 : ℝ)))
    filter_upwards [clipEpsilon_tendsto.eventually (gt_mem_nhds hp)] with n hε
    rw [Real.smoothAbs.deriv, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (mul_nonneg (by norm_num) (clipEpsilon_pos n).le))]
    norm_num

private lemma regularization_deriv (R ε t : ℝ) :
    deriv (scalarClipRegularization R ε) t =
      (deriv (Real.smoothAbs ε) (t + R) - deriv (Real.smoothAbs ε) (t - R)) / 2 := by
  have hp := (Real.smoothAbs.hasDerivAt ε (t + R)).comp t ((hasDerivAt_id t).add_const R)
  have hm := (Real.smoothAbs.hasDerivAt ε (t - R)).comp t ((hasDerivAt_id t).sub_const R)
  have hh : HasDerivAt (scalarClipRegularization R ε)
      ((deriv (Real.smoothAbs ε) (t + R) - deriv (Real.smoothAbs ε) (t - R)) / 2) t := by
    simpa only [scalarClipRegularization, Real.smoothAbs.deriv, mul_one,
      Function.comp_def, id_eq] using! (hp.sub hm).div_const 2
  exact hh.deriv

private lemma regularization_tendsto (R : ℝ) (hR : 0 < R) (t : ℝ) :
    Tendsto (fun n => scalarClipRegularization R (clipEpsilon n) t)
      atTop (𝓝 (scalarClip R t)) := by
  rw [clip_abs_formula R hR]
  exact ((smoothAbs_tendsto (t + R)).sub (smoothAbs_tendsto (t - R))).div_const 2

private lemma regularization_deriv_tendsto (R : ℝ) (hR : 0 < R) (t : ℝ) :
    Tendsto (fun n => deriv (scalarClipRegularization R (clipEpsilon n)) t)
      atTop (𝓝 (scalarClipCoeff R t)) := by
  simp_rw [regularization_deriv, coefficient_formula R hR]
  exact ((smoothAbs_deriv_tendsto (t + R)).sub (smoothAbs_deriv_tendsto (t - R))).div_const 2

private lemma continuous_clip (R : ℝ) : Continuous (scalarClip R) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma measurable_coefficient (R : ℝ) : Measurable (scalarClipCoeff R) :=
  Measurable.ite (measurableSet_lt measurable_abs measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_abs)
      measurable_const measurable_const)

/-- The actual smooth clipping approximations, including both whole pointwise limits. -/
theorem scalarClipRegularization_data (R : ℝ) (hR : 0 < R) :
    (∀ t, |scalarClip R t| ≤ R ∧ |scalarClip R t| ≤ |t|) ∧
    (∀ ε : ℝ, 0 < ε → ContDiff ℝ ∞ (scalarClipRegularization R ε) ∧
      scalarClipRegularization R ε 0 = 0 ∧ ∀ t,
      |deriv (scalarClipRegularization R ε) t| ≤ 1 ∧
      |scalarClipRegularization R ε t| ≤ R ∧ |scalarClipRegularization R ε t| ≤ |t|) ∧
    ∀ t, Tendsto (fun n : ℕ => scalarClipRegularization R (1 / ((n : ℝ) + 1)) t)
      atTop (𝓝 (scalarClip R t)) ∧
      Tendsto (fun n : ℕ => deriv (scalarClipRegularization R (1 / ((n : ℝ) + 1))) t)
        atTop (𝓝 (scalarClipCoeff R t)) := by
  refine ⟨clip_bounds R hR, ?_, fun t =>
    ⟨regularization_tendsto R hR t, regularization_deriv_tendsto R hR t⟩⟩
  exact fun ε hε => ⟨regularization_smooth R ε, regularization_zero R ε hε,
    fun t => ⟨regularization_deriv_bound R ε t, regularization_bounds R ε hR hε t⟩⟩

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

private lemma dominated_l2_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ} {N : X → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hN : MemLp N 2 μ) (hNpos : ∀ x, 0 ≤ N x)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ N x)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    (∀ n, MemLp (f n) 2 μ) ∧ Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have hm n : MemLp (f n) 2 μ := hN.mono' (hf n) (hbound n)
  refine ⟨hm, eLpNorm_tendsto_of_integral_sq hm ?_⟩
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => f n x ^ 2) (f := fun _ => (0 : ℝ)) (fun x => N x ^ 2)
    (fun n => (hf n).pow 2) hN.integrable_sq (fun n => ?_) ?_
  · simpa only [integral_zero] using h
  · filter_upwards [hbound n] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [Real.norm_eq_abs] at hx
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (hNpos x)).mpr hx
  · filter_upwards [hpoint] with x hx
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hx.pow 2

private lemma clip_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (hu : MemLp u 2 μ) (R : ℝ) (hR : 0 < R) :
    MemLp (fun x => scalarClip R (u x)) 2 μ := by
  apply hu.norm.mono' ((continuous_clip R).comp_aestronglyMeasurable hu.aestronglyMeasurable)
  filter_upwards with x
  simpa only [Real.norm_eq_abs] using (clip_bounds R hR (u x)).2

private lemma regularization_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (hu : MemLp u 2 μ) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    MemLp (fun x => scalarClipRegularization R ε (u x)) 2 μ := by
  apply hu.norm.mono'
    ((regularization_smooth R ε).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  filter_upwards with x
  simpa only [Real.norm_eq_abs] using (regularization_bounds R ε hR hε (u x)).2

private lemma regularization_scalar_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (hu : MemLp u 2 μ) (R : ℝ) (hR : 0 < R) :
    Tendsto (fun n => eLpNorm
      (fun x => scalarClipRegularization R (clipEpsilon n) (u x) - scalarClip R (u x))
      2 μ) atTop (𝓝 0) := by
  apply (dominated_l2_zero (N := fun x => 2 * ‖u x‖)
    (fun n => ((regularization_memLp hu R _ hR (clipEpsilon_pos n)).sub
      (clip_memLp hu R hR)).aestronglyMeasurable)
    (hu.norm.const_mul 2) (fun _ => by positivity) ?_ ?_).2
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [(regularization_bounds R _ hR
      (clipEpsilon_pos n) (u x)).2, (clip_bounds R hR (u x)).2])
  · filter_upwards with x
    simpa only [sub_self, Pi.sub_apply] using
      (regularization_tendsto R hR (u x)).sub_const (scalarClip R (u x))

private lemma regularization_weight_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u N : X → ℝ} (hu : AEStronglyMeasurable u μ) (hN : MemLp N 2 μ)
    (hNpos : ∀ x, 0 ≤ N x) (R : ℝ) (hR : 0 < R) :
    (∀ n, MemLp (fun x => |deriv (scalarClipRegularization R (clipEpsilon n)) (u x) -
      scalarClipCoeff R (u x)| * N x) 2 μ) ∧
    Tendsto (fun n => eLpNorm (fun x =>
      |deriv (scalarClipRegularization R (clipEpsilon n)) (u x) - scalarClipCoeff R (u x)| * N x)
      2 μ) atTop (𝓝 0) := by
  have hs : AEStronglyMeasurable (fun x => scalarClipCoeff R (u x)) μ :=
    ((measurable_coefficient R).comp_aemeasurable hu.aemeasurable).aestronglyMeasurable
  have hc n : AEStronglyMeasurable
      (fun x => deriv (scalarClipRegularization R (clipEpsilon n)) (u x)) μ :=
    Continuous.comp_aestronglyMeasurable
      ((regularization_smooth R _).continuous_deriv (by simp)) hu
  apply dominated_l2_zero (N := fun x => 2 * N x)
    (fun n => (continuous_abs.comp_aestronglyMeasurable ((hc n).sub hs)).mul
      hN.aestronglyMeasurable)
    (hN.const_mul 2) (fun x => mul_nonneg (by norm_num) (hNpos x))
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs, Pi.mul_apply, Pi.sub_apply, abs_mul, abs_abs,
      abs_of_nonneg (hNpos x)]
    apply mul_le_mul_of_nonneg_right _ (hNpos x)
    have hd := regularization_deriv_bound R (clipEpsilon n) (u x)
    have hk : |scalarClipCoeff R (u x)| ≤ 1 := by
      rw [abs_of_nonneg (coefficient_bounds R (u x)).1]
      exact (coefficient_bounds R (u x)).2
    exact (abs_sub _ _).trans (by linarith)
  · filter_upwards with x
    have h := ((regularization_deriv_tendsto R hR (u x)).sub_const
      (scalarClipCoeff R (u x))).abs.mul_const (N x)
    simpa only [sub_self, abs_zero, zero_mul, Pi.mul_apply, Pi.sub_apply] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Actual scalar integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The selected measurable structure is Borel by definition. -/
private local instance : BorelSpace M := ⟨rfl⟩

private lemma weighted_error_memLp (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (c : M → ℝ)
    (hc : AEStronglyMeasurable c (riemannianVolumeMeasure I M g))
    (K : ℝ≥0) (hK : ∀ x, |c x| ≤ (K : ℝ)) :
    MemLp (fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g a x - c x • scalarGlobalGradient g b x)
      (scalarGlobalGradient g a x - c x • scalarGlobalGradient g b x)))
      2 (riemannianVolumeMeasure I M g) := by
  have ha := scalarGlobalGradient_energy g a
  have hb := scalarGlobalGradient_energy g b
  have hab := scalarGlobalGradient_pairing g a b
  have hq : AEStronglyMeasurable (fun x => g.inner x
      (scalarGlobalGradient g a x - c x • scalarGlobalGradient g b x)
      (scalarGlobalGradient g a x - c x • scalarGlobalGradient g b x))
      (riemannianVolumeMeasure I M g) := by
    refine ((ha.1.aestronglyMeasurable.add ((hc.pow 2).mul hb.1.aestronglyMeasurable)).sub
      ((hc.mul hab.1.aestronglyMeasurable).const_mul 2)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, map_sub, sub_apply,
      map_smul, smul_apply, smul_eq_mul]
    rw [g.symm x (scalarGlobalGradient g b x) (scalarGlobalGradient g a x)]
    ring
  apply (ha.2.1.add (hb.2.1.const_mul (K : ℝ))).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hq)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := sqrt_inner_add_le g x (scalarGlobalGradient g a x)
    ((-c x) • scalarGlobalGradient g b x)
  rw [sqrt_inner_smul] at h
  simp only [abs_neg] at h
  have he : scalarGlobalGradient g a x - c x • scalarGlobalGradient g b x =
      scalarGlobalGradient g a x + (-c x) • scalarGlobalGradient g b x := by module
  rw [he]
  simpa only [Pi.add_apply] using
    h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hK x) (Real.sqrt_nonneg _)))

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_sub_triangle (g : SmoothRiemannianMetric I M)
    (x : M) (V W Z : TangentSpace I x) :
    Real.sqrt (g.inner x (V - W) (V - W)) ≤
      Real.sqrt (g.inner x (V - Z) (V - Z)) + Real.sqrt (g.inner x (W - Z) (W - Z)) := by
  have h := sqrt_inner_add_le g x (V - Z) (-(W - Z))
  have heq : (V - Z) + -(W - Z) = V - W := by abel
  rw [heq] at h
  simpa only [map_neg, neg_apply, neg_neg] using h

private lemma native_sequence_cauchy (g : SmoothRiemannianMetric I M)
    (A : ℕ → TensorH1Compl g 0 0)
    (U : Lp ℝ 2 (riemannianVolumeMeasure I M g)) (W : ∀ x : M, TangentSpace I x)
    (hm : ∀ n, MemLp (fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g (A n) x - W x)
      (scalarGlobalGradient g (A n) x - W x)))
      2 (riemannianVolumeMeasure I M g))
    (hu : Tendsto (fun n => scalarH1ToL2 g (A n))
      atTop (𝓝 U))
    (hmetric : Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g (A n) x - W x)
      (scalarGlobalGradient g (A n) x - W x)))
      2 (riemannianVolumeMeasure I M g)) atTop (𝓝 0)) :
    CauchySeq (fun n => A n) := by
  let μ := riemannianVolumeMeasure I M g
  let D := fun n x => Real.sqrt (g.inner x
    (scalarGlobalGradient g (A n) x - W x)
    (scalarGlobalGradient g (A n) x - W x))
  let s := fun n => ‖scalarH1ToL2 g (A n) - U‖
  let e := fun n => (eLpNorm (D n) 2 μ).toReal
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [s, sub_self, norm_zero] using (hu.sub (tendsto_const_nhds (x := U))).norm
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, D, μ, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hmetric
  have hbound n m : ‖A n - A m‖ ≤ s n + s m + e n + e m := by
    let Q := fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g (A n) x - scalarGlobalGradient g (A m) x)
      (scalarGlobalGradient g (A n) x - scalarGlobalGradient g (A m) x))
    have hq : MemLp Q 2 μ := (scalarGlobalGradient_sub_energy g (A n) (A m)).2.1
    have henergy : ‖A n - A m‖ ^ 2 =
        ‖scalarH1ToL2 g (A n) - scalarH1ToL2 g (A m)‖ ^ 2 + ‖hq.toLp Q‖ ^ 2 := by
      have h := (scalarGlobalGradient_sub_energy g (A n) (A m)).2.2
      rw [map_sub] at h
      rw [raw_norm_sq hq]
      convert h using 1
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => Real.sq_sqrt (metric_inner_self_nonneg g x _)
    have hscalar : ‖scalarH1ToL2 g (A n) - scalarH1ToL2 g (A m)‖ ≤ s n + s m := by
      have hd : scalarH1ToL2 g (A n) - scalarH1ToL2 g (A m) =
          (scalarH1ToL2 g (A n) - U) - (scalarH1ToL2 g (A m) - U) := by abel
      rw [hd]
      exact norm_sub_le _ _
    have hgrad : ‖hq.toLp Q‖ ≤ e n + e m := by
      calc
        _ ≤ ‖((hm n).add (hm m)).toLp (D n + D m)‖ := by
          apply Lp.norm_le_norm_of_ae_le
          filter_upwards [hq.coeFn_toLp, ((hm n).add (hm m)).coeFn_toLp]
            with x hx hy
          rw [hx, hy, Real.norm_eq_abs, Real.norm_eq_abs]
          change |Q x| ≤ |D n x + D m x|
          rw [abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
          exact metric_sub_triangle g x _ _ (W x)
        _ = ‖(hm n).toLp (D n) + (hm m).toLp (D m)‖ := by rw [(hm n).toLp_add (hm m)]
        _ ≤ ‖(hm n).toLp (D n)‖ + ‖(hm m).toLp (D m)‖ := norm_add_le _ _
        _ = e n + e m := by rw [Lp.norm_toLp, Lp.norm_toLp]
    have hs0 : 0 ≤ s n + s m := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have he0 : 0 ≤ e n + e m := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hssq := (sq_le_sq₀ (norm_nonneg _) hs0).mpr hscalar
    have hesq := (sq_le_sq₀ (norm_nonneg _) he0).mpr hgrad
    apply (sq_le_sq₀ (norm_nonneg _) (by dsimp only [s, e]; positivity)).mp
    nlinarith [mul_nonneg hs0 he0]
  have hzero : Tendsto (fun n => s n + e n) atTop (𝓝 0) := by simpa using hs.add he
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hzero.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, ?_⟩
  intro n hn m hm'
  rw [dist_eq_norm]
  exact (hbound n m).trans_lt (by linarith [hN n hn, hN m hm'])

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Module.Finite ℝ E] in
private lemma metric_length_sub_comm (g : SmoothRiemannianMetric I M)
    (x : M) (V W : TangentSpace I x) :
    Real.sqrt (g.inner x (V - W) (V - W)) = Real.sqrt (g.inner x (W - V) (W - V)) := by
  have he : V - W = -(W - V) := by abel
  simp only [he, map_neg, neg_apply, neg_neg]

private lemma native_metric_tendsto (g : SmoothRiemannianMetric I M)
    (B : ℕ → TensorH1Compl g 0 0) (b : TensorH1Compl g 0 0)
    (hB : Tendsto B atTop (𝓝 b)) :
    Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)
      (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)))
      2 (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  let μ := riemannianVolumeMeasure I M g
  let q := fun n x => g.inner x
    (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)
    (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)
  have hm n := (scalarGlobalGradient_sub_energy g (B n) b).2.1
  apply eLpNorm_tendsto_of_integral_sq hm
  have hn : Tendsto (fun n => ‖B n - b‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using (hB.sub_const b).norm.pow 2
  have hi : Tendsto (fun n => ∫ x, q n x ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg (fun x => metric_inner_self_nonneg g x _)) _ hn
    intro n
    have h := (scalarGlobalGradient_sub_energy g (B n) b).2.2
    change ‖B n - b‖ ^ 2 = _ + ∫ x, q n x ∂μ at h
    linarith [sq_nonneg ‖scalarH1ToL2 g (B n - b)‖]
  simpa only [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] using hi

private lemma chain_of_native_limit (g : SmoothRiemannianMetric I M)
    (R : ℝ) (a b : TensorH1Compl g 0 0) (B : ℕ → TensorH1Compl g 0 0)
    (hB : Tendsto B atTop (𝓝 b))
    (herr : Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g (B n) x -
        scalarClipCoeff R (scalarH1ToL2 g a x) • scalarGlobalGradient g a x)
      (scalarGlobalGradient g (B n) x -
        scalarClipCoeff R (scalarH1ToL2 g a x) • scalarGlobalGradient g a x)))
      2 (riemannianVolumeMeasure I M g)) atTop (𝓝 0)) :
    (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (scalarClipCoeff R (scalarH1ToL2 g a x) • scalarGlobalGradient g a x : E)) := by
  let μ := riemannianVolumeMeasure I M g
  let W := fun x => scalarClipCoeff R (scalarH1ToL2 g a x) • scalarGlobalGradient g a x
  let D := fun x => Real.sqrt (g.inner x (scalarGlobalGradient g b x - W x)
    (scalarGlobalGradient g b x - W x))
  have hm : MemLp D 2 μ := weighted_error_memLp g b a
    (fun x => scalarClipCoeff R (scalarH1ToL2 g a x))
    (((measurable_coefficient R).comp_aemeasurable (Lp.aestronglyMeasurable
      (scalarH1ToL2 g a)).aemeasurable).aestronglyMeasurable) 1 (fun x => by
      rw [abs_of_nonneg (coefficient_bounds R _).1]
      exact (coefficient_bounds R _).2)
  let A := fun n x => Real.sqrt (g.inner x
    (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)
    (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x))
  let C := fun n x => Real.sqrt (g.inner x
    (scalarGlobalGradient g (B n) x - W x) (scalarGlobalGradient g (B n) x - W x))
  have hb n : eLpNorm D 2 μ ≤ eLpNorm (A n) 2 μ + eLpNorm (C n) 2 μ := by
    apply le_trans (b := eLpNorm (A n + C n) 2 μ) _ (eLpNorm_add_le (by norm_num))
    apply eLpNorm_mono_ae_real hm.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    change D x ≤ A n x + C n x
    have h := metric_sub_triangle g x (scalarGlobalGradient g b x) (W x)
      (scalarGlobalGradient g (B n) x)
    rw [metric_length_sub_comm g x (scalarGlobalGradient g b x) (scalarGlobalGradient g (B n) x),
      metric_length_sub_comm g x (W x) (scalarGlobalGradient g (B n) x)] at h
    exact h
  have hz : Tendsto (fun _ : ℕ => eLpNorm D 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using (native_metric_tendsto g B b hB).add herr)
      (fun _ => zero_le) hb
  have he : eLpNorm D 2 μ = 0 := tendsto_nhds_unique tendsto_const_nhds hz
  filter_upwards [(eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp he] with x hx
  have hq : g.inner x (scalarGlobalGradient g b x - W x)
      (scalarGlobalGradient g b x - W x) = 0 := by
    have hs := Real.sq_sqrt (metric_inner_self_nonneg g x (scalarGlobalGradient g b x - W x))
    change D x = 0 at hx
    change D x ^ 2 = _ at hs
    rw [hx, zero_pow (by decide : 2 ≠ 0)] at hs
    exact hs.symm
  have hv : scalarGlobalGradient g b x - W x = 0 := by
    by_contra hne
    exact (g.pos x _ hne).ne' hq
  exact sub_eq_zero.mp hv

private lemma exists_regularized_sequence (g : SmoothRiemannianMetric I M)
    (R : ℝ) (hR : 0 < R) (a : TensorH1Compl g 0 0) :
    ∃ B : ℕ → TensorH1Compl g 0 0, ∀ n,
      scalarH1ToL2 g (B n) =
        (regularization_memLp (Lp.memLp (scalarH1ToL2 g a)) R _ hR (clipEpsilon_pos n)).toLp
          (fun x => scalarClipRegularization R (clipEpsilon n) (scalarH1ToL2 g a x)) ∧
      (fun x => (scalarGlobalGradient g (B n) x : E)) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => (deriv (scalarClipRegularization R (clipEpsilon n)) (scalarH1ToL2 g a x) •
          scalarGlobalGradient g a x : E)) ∧ ‖B n‖ ≤ ‖a‖ := by
  classical
  have hn n : ∃ b : TensorH1Compl g 0 0,
      scalarH1ToL2 g b =
        (regularization_memLp (Lp.memLp (scalarH1ToL2 g a)) R _ hR (clipEpsilon_pos n)).toLp
          (fun x => scalarClipRegularization R (clipEpsilon n) (scalarH1ToL2 g a x)) ∧
      (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => (deriv (scalarClipRegularization R (clipEpsilon n)) (scalarH1ToL2 g a x) •
          scalarGlobalGradient g a x : E)) ∧ ‖b‖ ≤ ‖a‖ := by
    have hd := (scalarClipRegularization_data R hR).2.1 _ (clipEpsilon_pos n)
    obtain ⟨_, b, hb, _, hchain, _, _, _, _, hnorm, _, _⟩ :=
      exists_scalarH1_smooth_comp g _ hd.1 hd.2.1 1 (fun t => (hd.2.2 t).1) a
    refine ⟨b, hb, hchain, ?_⟩
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [NNReal.coe_one, one_pow, one_mul] using hnorm
  exact ⟨fun n => (hn n).choose, fun n => (hn n).choose_spec⟩

private lemma regularized_sequence_limit (g : SmoothRiemannianMetric I M)
    (R : ℝ) (hR : 0 < R) (a : TensorH1Compl g 0 0) (B : ℕ → TensorH1Compl g 0 0)
    (hclass : ∀ n, scalarH1ToL2 g (B n) =
      (regularization_memLp (Lp.memLp (scalarH1ToL2 g a)) R _ hR (clipEpsilon_pos n)).toLp
        (fun x => scalarClipRegularization R (clipEpsilon n) (scalarH1ToL2 g a x)))
    (hchain : ∀ n, (fun x => (scalarGlobalGradient g (B n) x : E))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (deriv (scalarClipRegularization R (clipEpsilon n)) (scalarH1ToL2 g a x) •
        scalarGlobalGradient g a x : E))) :
    ∃ b : TensorH1Compl g 0 0, Tendsto B atTop (𝓝 b) ∧
      scalarH1ToL2 g b = (clip_memLp (Lp.memLp (scalarH1ToL2 g a)) R hR).toLp
        (fun x => scalarClip R (scalarH1ToL2 g a x)) ∧
      (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => (scalarClipCoeff R (scalarH1ToL2 g a x) • scalarGlobalGradient g a x : E)) := by
  let μ := riemannianVolumeMeasure I M g
  let u := scalarH1ToL2 g a
  let U := (clip_memLp (Lp.memLp u) R hR).toLp (fun x => scalarClip R (u x))
  let W := fun x => scalarClipCoeff R (u x) • scalarGlobalGradient g a x
  let D := fun n x => Real.sqrt (g.inner x (scalarGlobalGradient g (B n) x - W x)
    (scalarGlobalGradient g (B n) x - W x))
  let d := fun n x =>
    |deriv (scalarClipRegularization R (clipEpsilon n)) (u x) - scalarClipCoeff R (u x)| *
    Real.sqrt (g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x))
  have hd := regularization_weight_tendsto (Lp.aestronglyMeasurable u)
    (scalarGlobalGradient_energy g a).2.1 (fun _ => Real.sqrt_nonneg _) R hR
  have he n : D n =ᵐ[μ] d n := by
    filter_upwards [hchain n] with x hx
    dsimp only [D, W, d, u]
    rw [hx, ← sub_smul, sqrt_inner_smul]
  have hm n : MemLp (D n) 2 μ := (hd.1 n).ae_eq (he n).symm
  have hmetric : Tendsto (fun n => eLpNorm (D n) 2 μ) atTop (𝓝 0) := by
    have hn n := eLpNorm_congr_ae (p := (2 : ℝ≥0∞)) (he n)
    simpa only [hn] using hd.2
  have hu : Tendsto (fun n => scalarH1ToL2 g (B n)) atTop (𝓝 U) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    change Tendsto (fun n => eLpNorm (fun x => scalarH1ToL2 g (B n) x - U x) 2 μ)
      atTop (𝓝 0)
    have he' n : (fun x => scalarH1ToL2 g (B n) x - U x) =ᵐ[μ]
        (fun x => scalarClipRegularization R (clipEpsilon n) (u x) - scalarClip R (u x)) := by
      rw [hclass n]
      exact ((regularization_memLp (Lp.memLp u) R _ hR (clipEpsilon_pos n)).coeFn_toLp).sub
        (clip_memLp (Lp.memLp u) R hR).coeFn_toLp
    have hn n := eLpNorm_congr_ae (p := (2 : ℝ≥0∞)) (he' n)
    simpa only [hn] using regularization_scalar_tendsto (Lp.memLp u) R hR
  have hc := native_sequence_cauchy g B U W hm hu hmetric
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨b, hb, tendsto_nhds_unique
    ((scalarH1ToL2 g).continuous.continuousAt.tendsto.comp hb) hu,
    chain_of_native_limit g R a b B hb hmetric⟩

private lemma clip_energy (g : SmoothRiemannianMetric I M)
    (R : ℝ) (hR : 0 < R) (a b : TensorH1Compl g 0 0)
    (hclass : scalarH1ToL2 g b = (clip_memLp (Lp.memLp (scalarH1ToL2 g a)) R hR).toLp
      (fun x => scalarClip R (scalarH1ToL2 g a x)))
    (hchain : (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (scalarClipCoeff R (scalarH1ToL2 g a x) • scalarGlobalGradient g a x : E))) :
    let μ := riemannianVolumeMeasure I M g
    let u := scalarH1ToL2 g a
    let G := scalarGlobalGradient g a
    let W := fun x => scalarClipCoeff R (u x) • G x
    Integrable (fun x => g.inner x (W x) (W x)) μ ∧
    (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ) =
      ∫ x, (scalarClipCoeff R (u x)) ^ 2 * g.inner x (G x) (G x) ∂μ ∧
    ‖b‖ ^ 2 = ‖(clip_memLp (Lp.memLp u) R hR).toLp (fun x => scalarClip R (u x))‖ ^ 2 +
      ∫ x, (scalarClipCoeff R (u x)) ^ 2 * g.inner x (G x) (G x) ∂μ ∧
    (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ) ≤
      ∫ x, g.inner x (G x) (G x) ∂μ := by
  let μ := riemannianVolumeMeasure I M g
  let W := fun x => scalarClipCoeff R (scalarH1ToL2 g a x) • scalarGlobalGradient g a x
  have hb := scalarGlobalGradient_energy g b
  have ha := scalarGlobalGradient_energy g a
  have he : (fun x => g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x))
      =ᵐ[μ] (fun x => g.inner x (W x) (W x)) := by
    filter_upwards [hchain] with x hx
    rw [hx]
  have hw := hb.1.congr he
  have hpoint x : g.inner x (W x) (W x) = (scalarClipCoeff R (scalarH1ToL2 g a x)) ^ 2 *
      g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x) := by
    simp only [W, map_smul, smul_apply, smul_eq_mul]
    ring
  have hi : (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ) =
      ∫ x, (scalarClipCoeff R (scalarH1ToL2 g a x)) ^ 2 *
        g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x) ∂μ := by
    rw [integral_congr_ae he]
    simp only [hpoint]
  refine ⟨hw, hi, ?_, ?_⟩
  · rw [hb.2.2, hclass, hi]
  · rw [integral_congr_ae he]
    apply integral_mono hw ha.1
    intro x
    change g.inner x (W x) (W x) ≤
      g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
    rw [hpoint]
    have hk := coefficient_bounds R (scalarH1ToL2 g a x)
    have hk2 : (scalarClipCoeff R (scalarH1ToL2 g a x)) ^ 2 ≤ 1 := by nlinarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk2
      (metric_inner_self_nonneg g x (scalarGlobalGradient g a x))

private lemma exists_clip (g : SmoothRiemannianMetric I M)
    (R : {R : ℝ // 0 < R}) (a : TensorH1Compl g 0 0) :
  ∃ b : TensorH1Compl g 0 0,
  let μ := riemannianVolumeMeasure I M g
  let u : M → ℝ := scalarH1ToL2 g a
  let G := scalarGlobalGradient g a
  let W := fun x => scalarClipCoeff R (u x) • G x
  ∃ (hClip : MemLp (fun x => scalarClip R (u x)) 2 μ)
    (B : ℕ → TensorH1Compl g 0 0)
    (hReg : ∀ n : ℕ, MemLp (fun x => scalarClipRegularization R (clipEpsilon n) (u x)) 2 μ),
    scalarH1ToL2 g b = hClip.toLp (fun x => scalarClip R (u x)) ∧
    (∀ c : TensorH1Compl g 0 0,
      scalarH1ToL2 g c = hClip.toLp (fun x => scalarClip R (u x)) → c = b) ∧
    (∀ᵐ x ∂μ, |scalarH1ToL2 g b x| ≤ R) ∧
    (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[μ] (fun x => (W x : E)) ∧
    Integrable (fun x => g.inner x (W x) (W x)) μ ∧
    Integrable (fun x => g.inner x (scalarGlobalGradient g b x)
      (scalarGlobalGradient g b x)) μ ∧
    (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ) =
      ∫ x, (scalarClipCoeff R (u x)) ^ 2 * g.inner x (G x) (G x) ∂μ ∧
    ‖b‖ ^ 2 = ‖hClip.toLp (fun x => scalarClip R (u x))‖ ^ 2 +
      ∫ x, (scalarClipCoeff R (u x)) ^ 2 * g.inner x (G x) (G x) ∂μ ∧
    ‖b‖ ≤ ‖a‖ ∧
    (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ) ≤
      ∫ x, g.inner x (G x) (G x) ∂μ ∧
    (∀ n, 0 < clipEpsilon n ∧
      scalarH1ToL2 g (B n) =
        (hReg n).toLp (fun x => scalarClipRegularization R (clipEpsilon n) (u x)) ∧
      (fun x => (scalarGlobalGradient g (B n) x : E)) =ᵐ[μ]
        (fun x => (deriv (scalarClipRegularization R (clipEpsilon n)) (u x) • G x : E)) ∧
      Integrable (fun x => g.inner x (scalarGlobalGradient g (B n) x)
        (scalarGlobalGradient g (B n) x)) μ ∧
      MemLp (fun x => Real.sqrt (g.inner x
        (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)
        (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x))) 2 μ) ∧
    Tendsto B atTop (𝓝 b) ∧
    Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)
      (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x))) 2 μ) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := exists_regularized_sequence g R R.property a
  obtain ⟨b, hb, hclass, hchain⟩ := regularized_sequence_limit g R R.property a B
    (fun n => (hB n).1) (fun n => (hB n).2.1)
  have hnorm : ‖b‖ ≤ ‖a‖ :=
    le_of_tendsto hb.norm (Eventually.of_forall (fun n => (hB n).2.2))
  have he := clip_energy g R R.property a b hclass hchain
  refine ⟨b, clip_memLp (Lp.memLp (scalarH1ToL2 g a)) R R.property, B,
    fun n => regularization_memLp (Lp.memLp (scalarH1ToL2 g a)) R _ R.property
      (clipEpsilon_pos n), hclass, ?_, ?_, hchain, he.1,
    (scalarGlobalGradient_energy g b).1, he.2.1, he.2.2.1, hnorm, he.2.2.2, ?_, hb,
    native_metric_tendsto g B b hb⟩
  · intro c hc
    exact scalarH1ToL2_injective g (hc.trans hclass.symm)
  · rw [hclass]
    filter_upwards [(clip_memLp (Lp.memLp (scalarH1ToL2 g a)) R R.property).coeFn_toLp]
      with x hx
    rw [hx]
    exact (clip_bounds R R.property _).1
  · intro n
    exact ⟨clipEpsilon_pos n, (hB n).1, (hB n).2.1,
      (scalarGlobalGradient_energy g (B n)).1,
      (scalarGlobalGradient_sub_energy g (B n) b).2.1⟩

/-- Canonical native scalar H¹ clipping at a positive radius. -/
def scalarH1Truncation (g : SmoothRiemannianMetric I M)
    (R : {R : ℝ // 0 < R}) (a : TensorH1Compl g 0 0) : TensorH1Compl g 0 0 :=
  (exists_clip g R a).choose

/-- Native clipping, exact physical energy, and its whole smooth regularization sequence. -/
theorem scalarH1Truncation_spec (g : SmoothRiemannianMetric I M)
    (R : {R : ℝ // 0 < R}) (a : TensorH1Compl g 0 0) :
  let b := scalarH1Truncation g R a
  let μ := riemannianVolumeMeasure I M g
  let u : M → ℝ := scalarH1ToL2 g a
  let G := scalarGlobalGradient g a
  let W := fun x => scalarClipCoeff R (u x) • G x
  ∃ (hClip : MemLp (fun x => scalarClip R (u x)) 2 μ)
    (B : ℕ → TensorH1Compl g 0 0)
    (hReg : ∀ n : ℕ, MemLp (fun x => scalarClipRegularization R (1 / ((n : ℝ) + 1)) (u x)) 2 μ),
    scalarH1ToL2 g b = hClip.toLp (fun x => scalarClip R (u x)) ∧
    (∀ c : TensorH1Compl g 0 0,
      scalarH1ToL2 g c = hClip.toLp (fun x => scalarClip R (u x)) → c = b) ∧
    (∀ᵐ x ∂μ, |scalarH1ToL2 g b x| ≤ R) ∧
    (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[μ] (fun x => (W x : E)) ∧
    Integrable (fun x => g.inner x (W x) (W x)) μ ∧
    Integrable (fun x => g.inner x (scalarGlobalGradient g b x)
      (scalarGlobalGradient g b x)) μ ∧
    (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ) =
      ∫ x, (scalarClipCoeff R (u x)) ^ 2 * g.inner x (G x) (G x) ∂μ ∧
    ‖b‖ ^ 2 = ‖hClip.toLp (fun x => scalarClip R (u x))‖ ^ 2 +
      ∫ x, (scalarClipCoeff R (u x)) ^ 2 * g.inner x (G x) (G x) ∂μ ∧
    ‖b‖ ≤ ‖a‖ ∧
    (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ) ≤
      ∫ x, g.inner x (G x) (G x) ∂μ ∧
    (∀ n : ℕ, 0 < (1 / ((n : ℝ) + 1)) ∧
      scalarH1ToL2 g (B n) =
        (hReg n).toLp (fun x => scalarClipRegularization R (1 / ((n : ℝ) + 1)) (u x)) ∧
      (fun x => (scalarGlobalGradient g (B n) x : E)) =ᵐ[μ]
        (fun x => (deriv (scalarClipRegularization R (1 / ((n : ℝ) + 1))) (u x) • G x : E)) ∧
      Integrable (fun x => g.inner x (scalarGlobalGradient g (B n) x)
        (scalarGlobalGradient g (B n) x)) μ ∧
      MemLp (fun x => Real.sqrt (g.inner x
        (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)
        (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x))) 2 μ) ∧
    Tendsto B atTop (𝓝 b) ∧
    Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)
      (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x))) 2 μ) atTop (𝓝 0) :=
  (exists_clip g R a).choose_spec

private lemma truncation_class (g : SmoothRiemannianMetric I M)
    (R : {R : ℝ // 0 < R}) (a : TensorH1Compl g 0 0) :
    (fun x => scalarH1ToL2 g (scalarH1Truncation g R a) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => scalarClip R (scalarH1ToL2 g a x)) := by
  obtain ⟨h, _, _, hc, _⟩ := scalarH1Truncation_spec g R a
  rw [hc]
  exact h.coeFn_toLp

private lemma truncation_chain (g : SmoothRiemannianMetric I M)
    (R : {R : ℝ // 0 < R}) (a : TensorH1Compl g 0 0) :
    (fun x => (scalarGlobalGradient g (scalarH1Truncation g R a) x : E))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (scalarClipCoeff R (scalarH1ToL2 g a x) • scalarGlobalGradient g a x : E)) := by
  obtain ⟨_, _, _, _, _, _, hc, _⟩ := scalarH1Truncation_spec g R a
  exact hc

/-- Native clipping is odd. -/
theorem scalarH1Truncation_neg (g : SmoothRiemannianMetric I M)
    (R : {R : ℝ // 0 < R}) (a : TensorH1Compl g 0 0) :
    scalarH1Truncation g R (-a) = -scalarH1Truncation g R a := by
  apply scalarH1ToL2_injective g
  rw [map_neg]
  apply Lp.ext
  have hn := Lp.coeFn_neg (scalarH1ToL2 g a)
  have ht := Lp.coeFn_neg (scalarH1ToL2 g (scalarH1Truncation g R a))
  filter_upwards [truncation_class g R (-a), truncation_class g R a, hn, ht]
    with x hx hy hz hw
  rw [hx, hw, Pi.neg_apply, hy]
  have hxx : scalarH1ToL2 g (-a) x = -scalarH1ToL2 g a x := by
    rw [map_neg]
    simpa only [Pi.neg_apply] using hz
  rw [hxx, clip_odd R R.property]

/-- Clipping fixes every native scalar class already bounded by its radius. -/
theorem scalarH1Truncation_eq_self (g : SmoothRiemannianMetric I M)
    (R : {R : ℝ // 0 < R}) (a : TensorH1Compl g 0 0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ R) :
    scalarH1Truncation g R a = a := by
  apply scalarH1ToL2_injective g
  apply Lp.ext
  filter_upwards [truncation_class g R a, ha] with x hx hy
  rw [hx]
  exact clip_middle (abs_le.mp hy).1 (abs_le.mp hy).2

private def clipRadius (n : ℕ) : {R : ℝ // 0 < R} := ⟨(n : ℝ) + 1, by positivity⟩

private lemma radius_eventually (t : ℝ) : ∀ᶠ n in atTop, |t| < (clipRadius n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt |t|
  apply eventually_atTop.2 ⟨N, ?_⟩
  intro n hn
  have hnn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  dsimp only [clipRadius]
  linarith

private lemma radius_scalar_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (hu : MemLp u 2 μ) :
    Tendsto (fun n => eLpNorm (fun x => scalarClip (clipRadius n) (u x) - u x) 2 μ)
      atTop (𝓝 0) := by
  apply (dominated_l2_zero (N := fun x => 2 * ‖u x‖)
    (fun n => ((clip_memLp hu (clipRadius n) (clipRadius n).property).sub hu).aestronglyMeasurable)
    (hu.norm.const_mul 2) (fun _ => by positivity) ?_ ?_).2
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [(clip_bounds (clipRadius n)
      (clipRadius n).property (u x)).2])
  · filter_upwards with x
    apply Tendsto.congr' _ (tendsto_const_nhds (x := (0 : ℝ)))
    filter_upwards [radius_eventually (u x)] with n hn
    have hb := abs_lt.mp hn
    simp only [Pi.sub_apply, clip_middle hb.1.le hb.2.le, sub_self]

private lemma radius_weight_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u N : X → ℝ} (hu : AEStronglyMeasurable u μ) (hN : MemLp N 2 μ)
    (hNpos : ∀ x, 0 ≤ N x) :
    Tendsto (fun n => eLpNorm (fun x =>
      |scalarClipCoeff (clipRadius n) (u x) - 1| * N x) 2 μ) atTop (𝓝 0) := by
  have hc n : AEStronglyMeasurable (fun x => scalarClipCoeff (clipRadius n) (u x)) μ :=
    ((measurable_coefficient _).comp_aemeasurable hu.aemeasurable).aestronglyMeasurable
  apply (dominated_l2_zero (N := N)
    (fun n => (continuous_abs.comp_aestronglyMeasurable ((hc n).sub aestronglyMeasurable_const)).mul
      hN.aestronglyMeasurable) hN hNpos ?_ ?_).2
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs, Pi.mul_apply, Pi.sub_apply, abs_mul, abs_abs, abs_of_nonneg (hNpos x)]
    have hk := coefficient_bounds (clipRadius n) (u x)
    have hk' : |scalarClipCoeff (clipRadius n) (u x) - 1| ≤ 1 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk' (hNpos x)
  · filter_upwards with x
    apply Tendsto.congr' _ (tendsto_const_nhds (x := (0 : ℝ)))
    filter_upwards [radius_eventually (u x)] with n hn
    simp only [Pi.mul_apply, Pi.sub_apply, scalarClipCoeff, ite_eq_left hn, sub_self,
      abs_zero, zero_mul]

/-- The entire clipping sequence at radii n+1 recovers the original native H¹ element
and its actual metric gradient, with finite errors at every index. -/
theorem scalarH1Truncation_tendsto (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
  let R : ℕ → {R : ℝ // 0 < R} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
  let μ := riemannianVolumeMeasure I M g
  (∀ n, Integrable (fun x => g.inner x
    (scalarGlobalGradient g (scalarH1Truncation g (R n) a) x - scalarGlobalGradient g a x)
    (scalarGlobalGradient g (scalarH1Truncation g (R n) a) x - scalarGlobalGradient g a x)) μ ∧
    MemLp (fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g (scalarH1Truncation g (R n) a) x - scalarGlobalGradient g a x)
      (scalarGlobalGradient g (scalarH1Truncation g (R n) a) x - scalarGlobalGradient g a x)))
      2 μ) ∧
  Tendsto (fun n => scalarH1Truncation g (R n) a) atTop (𝓝 a) ∧
  Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
    (scalarGlobalGradient g (scalarH1Truncation g (R n) a) x - scalarGlobalGradient g a x)
    (scalarGlobalGradient g (scalarH1Truncation g (R n) a) x - scalarGlobalGradient g a x)))
    2 μ) atTop (𝓝 0) := by
  let μ := riemannianVolumeMeasure I M g
  let A := fun n => scalarH1Truncation g (clipRadius n) a
  let u := scalarH1ToL2 g a
  let G := scalarGlobalGradient g a
  let D := fun n x => Real.sqrt (g.inner x
    (scalarGlobalGradient g (A n) x - G x) (scalarGlobalGradient g (A n) x - G x))
  have hm n : MemLp (D n) 2 μ := (scalarGlobalGradient_sub_energy g (A n) a).2.1
  have hu : Tendsto (fun n => scalarH1ToL2 g (A n)) atTop (𝓝 u) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    change Tendsto (fun n => eLpNorm (fun x => scalarH1ToL2 g (A n) x - u x) 2 μ)
      atTop (𝓝 0)
    have he n : (fun x => scalarH1ToL2 g (A n) x - u x) =ᵐ[μ]
        (fun x => scalarClip (clipRadius n) (u x) - u x) :=
      (truncation_class g (clipRadius n) a).sub (EventuallyEq.refl _ _)
    have hn n := eLpNorm_congr_ae (p := (2 : ℝ≥0∞)) (he n)
    simpa only [hn] using radius_scalar_tendsto (Lp.memLp u)
  have hmetric : Tendsto (fun n => eLpNorm (D n) 2 μ) atTop (𝓝 0) := by
    have he n : D n =ᵐ[μ] (fun x => |scalarClipCoeff (clipRadius n) (u x) - 1| *
        Real.sqrt (g.inner x (G x) (G x))) := by
      filter_upwards [truncation_chain g (clipRadius n) a] with x hx
      dsimp only [D, A, G, u]
      rw [hx]
      have hs : scalarClipCoeff (clipRadius n) (scalarH1ToL2 g a x) •
          scalarGlobalGradient g a x - scalarGlobalGradient g a x =
          (scalarClipCoeff (clipRadius n) (scalarH1ToL2 g a x) - 1) •
            scalarGlobalGradient g a x := by module
      rw [hs, sqrt_inner_smul]
    have hn n := eLpNorm_congr_ae (p := (2 : ℝ≥0∞)) (he n)
    simpa only [hn] using radius_weight_tendsto (Lp.aestronglyMeasurable u)
      (scalarGlobalGradient_energy g a).2.1 (fun _ => Real.sqrt_nonneg _)
  have hc := native_sequence_cauchy g A u G hm hu hmetric
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
  have he : b = a := scalarH1ToL2_injective g (tendsto_nhds_unique
    ((scalarH1ToL2 g).continuous.continuousAt.tendsto.comp hb) hu)
  subst b
  exact ⟨fun n => ⟨(scalarGlobalGradient_sub_energy g (A n) a).1, hm n⟩, hb, hmetric⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

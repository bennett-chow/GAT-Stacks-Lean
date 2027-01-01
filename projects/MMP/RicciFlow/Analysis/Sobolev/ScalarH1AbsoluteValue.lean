/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1SmoothComposition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Absolute value in the native scalar H¹ completion

The actual smooth square-root regularizations produce absolute value and its
physical metric gradient through a whole native H¹ sequence.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure

/-- Smooth square-root regularization of absolute value, fixing zero for positive epsilon. -/
def scalarAbsRegularization (ε t : ℝ) : ℝ := Real.sqrt (t ^ 2 + ε ^ 2) - ε

private lemma regularization_pos (ε : ℝ) (hε : 0 < ε) (t : ℝ) : 0 < t ^ 2 + ε ^ 2 := by
  positivity

private lemma regularization_deriv (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    deriv (scalarAbsRegularization ε) t = t / Real.sqrt (t ^ 2 + ε ^ 2) := by
  have h := ((((hasDerivAt_id t).pow 2).add_const (ε ^ 2)).sqrt
    (ne_of_gt (regularization_pos ε hε t))).sub_const ε
  have hh : HasDerivAt (scalarAbsRegularization ε)
      ((2 * t) / (2 * Real.sqrt (t ^ 2 + ε ^ 2))) t := by
    simpa only [scalarAbsRegularization, Pi.pow_apply, id_eq, Nat.cast_ofNat,
      show 2 - 1 = 1 by decide, pow_one, mul_one] using! h
  rw [hh.deriv]
  have hs := ne_of_gt (Real.sqrt_pos.2 (regularization_pos ε hε t))
  field_simp


/-- The positive-parameter regularization is smooth, fixes zero,
and has derivative at most one. -/
theorem scalarAbsRegularization_data (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (scalarAbsRegularization ε) ∧ scalarAbsRegularization ε 0 = 0 ∧
    ∀ t : ℝ, deriv (scalarAbsRegularization ε) t = t / Real.sqrt (t ^ 2 + ε ^ 2) ∧
      |deriv (scalarAbsRegularization ε) t| ≤ 1 := by
  refine ⟨((contDiff_id.pow 2).add contDiff_const).sqrt
    (fun t => ne_of_gt (regularization_pos ε hε t)) |>.sub contDiff_const, ?_, ?_⟩
  · simp only [scalarAbsRegularization, zero_pow (by decide : 2 ≠ 0), zero_add,
      Real.sqrt_sq_eq_abs, abs_of_pos hε, sub_self]
  · intro t
    refine ⟨regularization_deriv ε hε t, ?_⟩
    rw [regularization_deriv ε hε t, abs_div, abs_of_pos
      (Real.sqrt_pos.2 (regularization_pos ε hε t))]
    apply (div_le_one (Real.sqrt_pos.2 (regularization_pos ε hε t))).mpr
    have hs := Real.sq_sqrt (regularization_pos ε hε t).le
    nlinarith [sq_abs t, Real.sqrt_nonneg (t ^ 2 + ε ^ 2), abs_nonneg t, sq_nonneg ε]

private lemma regularization_bounds (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    0 ≤ scalarAbsRegularization ε t ∧ scalarAbsRegularization ε t ≤ |t| := by
  have hs := Real.sq_sqrt (regularization_pos ε hε t).le
  have hr := Real.sqrt_nonneg (t ^ 2 + ε ^ 2)
  have ht := abs_nonneg t
  dsimp only [scalarAbsRegularization]
  constructor
  · nlinarith [sq_nonneg t]
  · nlinarith [sq_abs t, mul_nonneg ht hε.le]

private def absEpsilon (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma absEpsilon_pos (n : ℕ) : 0 < absEpsilon n := by
  dsimp only [absEpsilon]
  positivity

private lemma absEpsilon_tendsto : Tendsto absEpsilon atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma regularization_tendsto (t : ℝ) :
    Tendsto (fun n => scalarAbsRegularization (absEpsilon n) t) atTop (𝓝 |t|) := by
  have h := ((tendsto_const_nhds (x := t ^ 2)).add (absEpsilon_tendsto.pow 2)).sqrt
  have h' := h.sub absEpsilon_tendsto
  simpa only [scalarAbsRegularization, zero_pow (by decide : 2 ≠ 0), add_zero,
    sub_zero, Real.sqrt_sq_eq_abs] using h'

private lemma sign_bound (t : ℝ) : |Real.sign t| ≤ 1 := by
  rcases Real.sign_apply_eq t with h | h | h <;> rw [h] <;> norm_num

private lemma measurable_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

private lemma regularization_deriv_tendsto (t : ℝ) :
    Tendsto (fun n => deriv (scalarAbsRegularization (absEpsilon n)) t)
      atTop (𝓝 (Real.sign t)) := by
  simp_rw [regularization_deriv _ (absEpsilon_pos _)]
  by_cases ht : t = 0
  · subst t
    simpa only [zero_div, Real.sign_zero] using (tendsto_const_nhds (x := (0 : ℝ)))
  have hd := ((tendsto_const_nhds (x := t ^ 2)).add (absEpsilon_tendsto.pow 2)).sqrt
  have h := (tendsto_const_nhds (x := t)).div hd (by
    simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
      using abs_ne_zero.mpr ht)
  change Tendsto (fun n => t / Real.sqrt (t ^ 2 + absEpsilon n ^ 2))
    atTop (𝓝 (t / Real.sqrt (t ^ 2 + 0 ^ 2))) at h
  have he : t / |t| = Real.sign t := by
    rcases lt_trichotomy t 0 with hn | hz | hp
    · rw [Real.sign_of_neg hn, abs_of_neg hn, div_neg, div_self ht]
    · exact (ht hz).elim
    · rw [Real.sign_of_pos hp, abs_of_pos hp, div_self ht]
  simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, he] using h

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

private lemma absolute_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (hu : MemLp u 2 μ) : MemLp (fun x => |u x|) 2 μ := by
  simpa only [Real.norm_eq_abs] using hu.norm

private lemma regularization_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (hu : MemLp u 2 μ) (ε : ℝ) (hε : 0 < ε) :
    MemLp (fun x => scalarAbsRegularization ε (u x)) 2 μ := by
  apply (absolute_memLp hu).mono'
    ((scalarAbsRegularization_data ε hε).1.continuous.comp_aestronglyMeasurable
      hu.aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (regularization_bounds ε hε _).1]
  exact (regularization_bounds ε hε _).2

private lemma regularization_scalar_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (hu : MemLp u 2 μ) :
    Tendsto (fun n => eLpNorm (fun x => scalarAbsRegularization (absEpsilon n) (u x) - |u x|)
      2 μ) atTop (𝓝 0) := by
  apply (dominated_l2_zero (N := fun x => |u x|)
    (fun n => ((regularization_memLp hu _ (absEpsilon_pos n)).sub
      (absolute_memLp hu)).aestronglyMeasurable)
    (absolute_memLp hu) (fun _ => abs_nonneg _) ?_ ?_).2
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs, Pi.sub_apply]
    have h := regularization_bounds (absEpsilon n) (absEpsilon_pos n) (u x)
    exact abs_le.2 ⟨by linarith, by linarith [abs_nonneg (u x)]⟩
  · filter_upwards with x
    simpa only [sub_self, Pi.sub_apply] using (regularization_tendsto (u x)).sub_const |u x|

private lemma regularization_weight_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u N : X → ℝ} (hu : AEStronglyMeasurable u μ) (hN : MemLp N 2 μ)
    (hNpos : ∀ x, 0 ≤ N x) :
    (∀ n, MemLp (fun x => |deriv (scalarAbsRegularization (absEpsilon n)) (u x) -
      Real.sign (u x)| * N x) 2 μ) ∧
    Tendsto (fun n => eLpNorm (fun x =>
      |deriv (scalarAbsRegularization (absEpsilon n)) (u x) - Real.sign (u x)| * N x)
      2 μ) atTop (𝓝 0) := by
  have hs : AEStronglyMeasurable (fun x => Real.sign (u x)) μ :=
    (measurable_sign.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable
  have hc n : AEStronglyMeasurable
      (fun x => deriv (scalarAbsRegularization (absEpsilon n)) (u x)) μ :=
    Continuous.comp_aestronglyMeasurable
      ((scalarAbsRegularization_data _ (absEpsilon_pos n)).1.continuous_deriv (by simp)) hu
  apply dominated_l2_zero (N := fun x => 2 * N x)
    (fun n => (continuous_abs.comp_aestronglyMeasurable ((hc n).sub hs)).mul
      hN.aestronglyMeasurable)
    (hN.const_mul 2) (fun x => mul_nonneg (by norm_num) (hNpos x))
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs, Pi.mul_apply, Pi.sub_apply, abs_mul, abs_abs,
      abs_of_nonneg (hNpos x)]
    apply mul_le_mul_of_nonneg_right _ (hNpos x)
    have hd := ((scalarAbsRegularization_data _ (absEpsilon_pos n)).2.2 (u x)).2
    exact (abs_sub _ _).trans (by linarith [sign_bound (u x)])
  · filter_upwards with x
    have h := ((regularization_deriv_tendsto (u x)).sub_const (Real.sign (u x))).abs.mul_const (N x)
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
    (a b : TensorH1Compl g 0 0) (B : ℕ → TensorH1Compl g 0 0)
    (hB : Tendsto B atTop (𝓝 b))
    (herr : Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g (B n) x -
        Real.sign (scalarH1ToL2 g a x) • scalarGlobalGradient g a x)
      (scalarGlobalGradient g (B n) x -
        Real.sign (scalarH1ToL2 g a x) • scalarGlobalGradient g a x)))
      2 (riemannianVolumeMeasure I M g)) atTop (𝓝 0)) :
    (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (Real.sign (scalarH1ToL2 g a x) • scalarGlobalGradient g a x : E)) := by
  let μ := riemannianVolumeMeasure I M g
  let W := fun x => Real.sign (scalarH1ToL2 g a x) • scalarGlobalGradient g a x
  let D := fun x => Real.sqrt (g.inner x (scalarGlobalGradient g b x - W x)
    (scalarGlobalGradient g b x - W x))
  have hm : MemLp D 2 μ := weighted_error_memLp g b a
    (fun x => Real.sign (scalarH1ToL2 g a x))
    ((measurable_sign.comp_aemeasurable (Lp.aestronglyMeasurable
      (scalarH1ToL2 g a)).aemeasurable).aestronglyMeasurable) 1 (fun x => sign_bound _)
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
    (a : TensorH1Compl g 0 0) :
    ∃ B : ℕ → TensorH1Compl g 0 0, ∀ n,
      scalarH1ToL2 g (B n) =
        (regularization_memLp (Lp.memLp (scalarH1ToL2 g a)) _ (absEpsilon_pos n)).toLp
          (fun x => scalarAbsRegularization (absEpsilon n) (scalarH1ToL2 g a x)) ∧
      (fun x => (scalarGlobalGradient g (B n) x : E)) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => (deriv (scalarAbsRegularization (absEpsilon n)) (scalarH1ToL2 g a x) •
          scalarGlobalGradient g a x : E)) ∧ ‖B n‖ ≤ ‖a‖ := by
  classical
  have hn n : ∃ b : TensorH1Compl g 0 0,
      scalarH1ToL2 g b =
        (regularization_memLp (Lp.memLp (scalarH1ToL2 g a)) _ (absEpsilon_pos n)).toLp
          (fun x => scalarAbsRegularization (absEpsilon n) (scalarH1ToL2 g a x)) ∧
      (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => (deriv (scalarAbsRegularization (absEpsilon n)) (scalarH1ToL2 g a x) •
          scalarGlobalGradient g a x : E)) ∧ ‖b‖ ≤ ‖a‖ := by
    have hd := scalarAbsRegularization_data _ (absEpsilon_pos n)
    obtain ⟨_, b, hb, _, hchain, _, _, _, _, hnorm, _, _⟩ :=
      exists_scalarH1_smooth_comp g _ hd.1 hd.2.1 1 (fun t => (hd.2.2 t).2) a
    refine ⟨b, hb, hchain, ?_⟩
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [NNReal.coe_one, one_pow, one_mul] using hnorm
  exact ⟨fun n => (hn n).choose, fun n => (hn n).choose_spec⟩

private lemma regularized_sequence_limit (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (B : ℕ → TensorH1Compl g 0 0)
    (hclass : ∀ n, scalarH1ToL2 g (B n) =
      (regularization_memLp (Lp.memLp (scalarH1ToL2 g a)) _ (absEpsilon_pos n)).toLp
        (fun x => scalarAbsRegularization (absEpsilon n) (scalarH1ToL2 g a x)))
    (hchain : ∀ n, (fun x => (scalarGlobalGradient g (B n) x : E))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (deriv (scalarAbsRegularization (absEpsilon n)) (scalarH1ToL2 g a x) •
        scalarGlobalGradient g a x : E))) :
    ∃ b : TensorH1Compl g 0 0, Tendsto B atTop (𝓝 b) ∧
      scalarH1ToL2 g b = (absolute_memLp (Lp.memLp (scalarH1ToL2 g a))).toLp
        (fun x => |scalarH1ToL2 g a x|) ∧
      (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => (Real.sign (scalarH1ToL2 g a x) • scalarGlobalGradient g a x : E)) := by
  let μ := riemannianVolumeMeasure I M g
  let u := scalarH1ToL2 g a
  let U := (absolute_memLp (Lp.memLp u)).toLp (fun x => |u x|)
  let W := fun x => Real.sign (u x) • scalarGlobalGradient g a x
  let D := fun n x => Real.sqrt (g.inner x (scalarGlobalGradient g (B n) x - W x)
    (scalarGlobalGradient g (B n) x - W x))
  let d := fun n x => |deriv (scalarAbsRegularization (absEpsilon n)) (u x) - Real.sign (u x)| *
    Real.sqrt (g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x))
  have hd := regularization_weight_tendsto (Lp.aestronglyMeasurable u)
    (scalarGlobalGradient_energy g a).2.1 (fun _ => Real.sqrt_nonneg _)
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
        (fun x => scalarAbsRegularization (absEpsilon n) (u x) - |u x|) := by
      rw [hclass n]
      exact ((regularization_memLp (Lp.memLp u) _ (absEpsilon_pos n)).coeFn_toLp).sub
        (absolute_memLp (Lp.memLp u)).coeFn_toLp
    have hn n := eLpNorm_congr_ae (p := (2 : ℝ≥0∞)) (he' n)
    simpa only [hn] using regularization_scalar_tendsto (Lp.memLp u)
  have hc := native_sequence_cauchy g B U W hm hu hmetric
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨b, hb, tendsto_nhds_unique
    ((scalarH1ToL2 g).continuous.continuousAt.tendsto.comp hb) hu,
    chain_of_native_limit g a b B hb hmetric⟩

private lemma absolute_norm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℝ 2 μ) : ‖(absolute_memLp (Lp.memLp u)).toLp (fun x => |u x|)‖ = ‖u‖ := by
  apply le_antisymm <;> apply Lp.norm_le_norm_of_ae_le
  · filter_upwards [(absolute_memLp (Lp.memLp u)).coeFn_toLp] with x hx
    simp only [hx, Real.norm_eq_abs, abs_abs, le_refl]
  · filter_upwards [(absolute_memLp (Lp.memLp u)).coeFn_toLp] with x hx
    simp only [hx, Real.norm_eq_abs, abs_abs, le_refl]

private lemma absolute_energy (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0)
    (hclass : scalarH1ToL2 g b = (absolute_memLp (Lp.memLp (scalarH1ToL2 g a))).toLp
      (fun x => |scalarH1ToL2 g a x|))
    (hchain : (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (Real.sign (scalarH1ToL2 g a x) • scalarGlobalGradient g a x : E)))
    (hnorm : ‖b‖ ≤ ‖a‖) :
    let μ := riemannianVolumeMeasure I M g
    let u := scalarH1ToL2 g a
    let G := scalarGlobalGradient g a
    let W := fun x => Real.sign (u x) • G x
    Integrable (fun x => g.inner x (W x) (W x)) μ ∧
    (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ) =
      ∫ x, (Real.sign (u x)) ^ 2 * g.inner x (G x) (G x) ∂μ ∧
    ‖b‖ ^ 2 = ‖scalarH1ToL2 g a‖ ^ 2 +
      ∫ x, (Real.sign (u x)) ^ 2 * g.inner x (G x) (G x) ∂μ ∧
    (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ) ≤
      ∫ x, g.inner x (G x) (G x) ∂μ := by
  let μ := riemannianVolumeMeasure I M g
  let W := fun x => Real.sign (scalarH1ToL2 g a x) • scalarGlobalGradient g a x
  have hb := scalarGlobalGradient_energy g b
  have ha := scalarGlobalGradient_energy g a
  have he : (fun x => g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x))
      =ᵐ[μ] (fun x => g.inner x (W x) (W x)) := by
    filter_upwards [hchain] with x hx
    rw [hx]
  have hw := hb.1.congr he
  have hpoint x : g.inner x (W x) (W x) = (Real.sign (scalarH1ToL2 g a x)) ^ 2 *
      g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x) := by
    simp only [W, map_smul, smul_apply, smul_eq_mul]
    ring
  have hi : (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ) =
      ∫ x, (Real.sign (scalarH1ToL2 g a x)) ^ 2 *
        g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x) ∂μ := by
    rw [integral_congr_ae he]
    simp only [hpoint]
  have hn : ‖scalarH1ToL2 g b‖ = ‖scalarH1ToL2 g a‖ := by rw [hclass, absolute_norm]
  refine ⟨hw, hi, ?_, ?_⟩
  · rw [hb.2.2, hn, hi]
  · have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
    rw [hb.2.2, ha.2.2, hn] at hs
    linarith

/-- Complete native absolute-value construction and whole actual regularization limit. -/
theorem exists_scalarH1_abs (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let μ := riemannianVolumeMeasure I M g
  let u : M → ℝ := scalarH1ToL2 g a
  let G := scalarGlobalGradient g a
  let W := fun x => Real.sign (u x) • G x
  (∀ ε : ℝ, 0 < ε →
    ContDiff ℝ ∞ (scalarAbsRegularization ε) ∧ scalarAbsRegularization ε 0 = 0 ∧
      ∀ t : ℝ, deriv (scalarAbsRegularization ε) t = t / Real.sqrt (t ^ 2 + ε ^ 2) ∧
        |deriv (scalarAbsRegularization ε) t| ≤ 1) ∧
  ∃ (hAbs : MemLp (fun x => |u x|) 2 μ) (b : TensorH1Compl g 0 0)
    (B : ℕ → TensorH1Compl g 0 0)
    (hReg : ∀ n, MemLp (fun x => scalarAbsRegularization (ε n) (u x)) 2 μ),
    scalarH1ToL2 g b = hAbs.toLp (fun x => |u x|) ∧
    (∀ c : TensorH1Compl g 0 0, scalarH1ToL2 g c = hAbs.toLp (fun x => |u x|) → c = b) ∧
    (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[μ] (fun x => (W x : E)) ∧
    Integrable (fun x => g.inner x (W x) (W x)) μ ∧
    Integrable (fun x => g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) μ ∧
    (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ) =
      ∫ x, (Real.sign (u x)) ^ 2 * g.inner x (G x) (G x) ∂μ ∧
    ‖hAbs.toLp (fun x => |u x|)‖ = ‖scalarH1ToL2 g a‖ ∧
    ‖b‖ ^ 2 = ‖scalarH1ToL2 g a‖ ^ 2 +
      ∫ x, (Real.sign (u x)) ^ 2 * g.inner x (G x) (G x) ∂μ ∧
    ‖b‖ ≤ ‖a‖ ∧
    (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ) ≤
      ∫ x, g.inner x (G x) (G x) ∂μ ∧
    (∀ n, 0 < ε n ∧
      scalarH1ToL2 g (B n) = (hReg n).toLp (fun x => scalarAbsRegularization (ε n) (u x)) ∧
      (fun x => (scalarGlobalGradient g (B n) x : E)) =ᵐ[μ]
        (fun x => ((u x / Real.sqrt ((u x) ^ 2 + (ε n) ^ 2)) • G x : E)) ∧
      Integrable (fun x => g.inner x (scalarGlobalGradient g (B n) x)
        (scalarGlobalGradient g (B n) x)) μ ∧
      MemLp (fun x => Real.sqrt (g.inner x
        (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)
        (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x))) 2 μ) ∧
    Tendsto B atTop (𝓝 b) ∧
    Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)
      (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x))) 2 μ) atTop (𝓝 0)
 := by
  refine ⟨scalarAbsRegularization_data, ?_⟩
  obtain ⟨B, hB⟩ := exists_regularized_sequence g a
  obtain ⟨b, hb, hclass, hchain⟩ := regularized_sequence_limit g a B
    (fun n => (hB n).1) (fun n => (hB n).2.1)
  have hnorm : ‖b‖ ≤ ‖a‖ :=
    le_of_tendsto hb.norm (Eventually.of_forall (fun n => (hB n).2.2))
  have he := absolute_energy g a b hclass hchain hnorm
  refine ⟨absolute_memLp (Lp.memLp (scalarH1ToL2 g a)), b, B,
    fun n => regularization_memLp (Lp.memLp (scalarH1ToL2 g a)) _ (absEpsilon_pos n),
    hclass, ?_, hchain, he.1, (scalarGlobalGradient_energy g b).1, he.2.1,
    absolute_norm _, he.2.2.1, hnorm, he.2.2.2, ?_, hb, native_metric_tendsto g B b hb⟩
  · intro c hc
    exact scalarH1ToL2_injective g (hc.trans hclass.symm)
  · intro n
    refine ⟨absEpsilon_pos n, (hB n).1, ?_, (scalarGlobalGradient_energy g (B n)).1,
      (scalarGlobalGradient_sub_energy g (B n) b).2.1⟩
    have hh := (hB n).2.1
    simp only [regularization_deriv _ (absEpsilon_pos n)] at hh
    simpa only [absEpsilon] using hh

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

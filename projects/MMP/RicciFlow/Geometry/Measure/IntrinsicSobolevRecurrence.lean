/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Sobolev.ScalarDistanceDomain
import RicciFlow.Analysis.Sobolev.ScalarApproximationEnergy
import DifferentialGeometry.Geometry.Metric.Distance.Lipschitz
import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Intrinsic Sobolev inequalities and physical ball recurrence

Smooth compact core Sobolev inequalities extend to bounded intrinsic Lipschitz
scalars using the supplied vanishing-energy cutoffs. The literal distance tent
then yields the coefficient-five physical dyadic recurrence on a possibly
incomplete connected manifold.
-/
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The literal slope `2/r` tent of finite intrinsic distance. No compact support
or completeness of the metric is asserted. -/
def intrinsicDistanceTent (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) : M → ℝ :=
  fun x => max 0 (min 1 (2 - (2 / r) * (riemannianEDistOf g p x).toReal))

private lemma tent_profile_lipschitz {r : ℝ} (hr : 0 < r) :
    LipschitzWith (Real.toNNReal (2 / r))
      (fun s : ℝ => max 0 (min 1 (2 - (2 / r) * s))) := by
  apply LipschitzWith.const_max
  apply LipschitzWith.const_min
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  rw [show 2 - 2 / r * x - (2 - 2 / r * y) = -(2 / r) * (x - y) by ring,
    abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 / r)]
  simp only [Real.coe_toNNReal _ (by positivity : 0 ≤ 2 / r)]
  exact le_rfl

/-- Sharp intrinsic Lipschitz control of the literal tent. -/
theorem intrinsicDistanceTent_lipschitz [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ} (hr : 0 < r) :
    ∀ x y, edist (intrinsicDistanceTent g p r x) (intrinsicDistanceTent g p r y) ≤
      ENNReal.ofReal (2 / r) * riemannianEDistOf g x y := by
  intro x y
  apply (tent_profile_lipschitz hr _ _).trans
  change ENNReal.ofReal (2 / r) * _ ≤ _
  gcongr
  exact Geometry.Metric.riemannianDistance_toReal_lipschitz g p x y

/-- Values of the tent lie in the unit interval. -/
theorem intrinsicDistanceTent_mem_Icc
    (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) (x : M) :
    intrinsicDistanceTent g p r x ∈ Icc (0 : ℝ) 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The inner half-ball is the tent's unit plateau. -/
theorem intrinsicDistanceTent_eq_one [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ} (hr : 0 < r)
    (x : M) (hx : riemannianEDistOf g p x ≤ ENNReal.ofReal (r / 2)) :
    intrinsicDistanceTent g p r x = 1 := by
  have hd : (riemannianEDistOf g p x).toReal ≤ r / 2 :=
    (ENNReal.toReal_le_toReal (riemannianEDistOf_ne_top g p x)
      ENNReal.ofReal_ne_top).mpr hx |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
  have he : 1 ≤ 2 - (2 / r) * (riemannianEDistOf g p x).toReal := by
    have := (div_le_div_iff_of_pos_right hr).mpr hd
    nlinarith [show (2 / r) * (r / 2) = 1 by field_simp]
  simp only [intrinsicDistanceTent, min_eq_left he, max_eq_right zero_le_one]

/-- The tent is zero outside the open radius ball, including its boundary. -/
theorem intrinsicDistanceTent_eq_zero [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ} (hr : 0 < r)
    (x : M) (hx : ENNReal.ofReal r ≤ riemannianEDistOf g p x) :
    intrinsicDistanceTent g p r x = 0 := by
  have hd : r ≤ (riemannianEDistOf g p x).toReal := by
    simpa only [ENNReal.toReal_ofReal hr.le] using
      (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
        (riemannianEDistOf_ne_top g p x)).mpr hx
  have he : 2 - (2 / r) * (riemannianEDistOf g p x).toReal ≤ 0 := by
    have := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 / r)
    have hc : (2 / r) * r = 2 := by field_simp
    linarith
  exact max_eq_left ((min_le_right _ _).trans he)

/-- The raw nonzero support is exactly the open intrinsic ball. -/
theorem support_intrinsicDistanceTent [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ} (hr : 0 < r) :
    Function.support (intrinsicDistanceTent g p r) =
      {x | riemannianEDistOf g p x < ENNReal.ofReal r} := by
  ext x
  constructor
  · intro hx
    by_contra hn
    exact hx (intrinsicDistanceTent_eq_zero g p hr x (not_lt.mp hn))
  · intro hx
    have hd : (riemannianEDistOf g p x).toReal < r := by
      simpa only [ENNReal.toReal_ofReal hr.le] using
        (ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top g p x)
          ENNReal.ofReal_ne_top).mpr hx
    have he : 0 < 2 - (2 / r) * (riemannianEDistOf g p x).toReal := by
      have := mul_lt_mul_of_pos_left hd (by positivity : 0 < 2 / r)
      have hc : (2 / r) * r = 2 := by field_simp
      linarith
    exact ne_of_gt (lt_max_of_lt_right (lt_min zero_lt_one he))

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- Its totalized gradient vanishes on both level boundaries as well as off the
strict transition annulus; no null-measure sphere assumption is needed. -/
theorem support_grad_intrinsicDistanceTent [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ} (hr : 0 < r) :
    Function.support (fun x => gradFun g (intrinsicDistanceTent g p r) x) ⊆
      {x | ENNReal.ofReal (r / 2) < riemannianEDistOf g p x ∧
        riemannianEDistOf g p x < ENNReal.ofReal r} := by
  intro x hx
  have hd : MDifferentiableAt I 𝓘(ℝ) (intrinsicDistanceTent g p r) x := by
    by_contra hn
    exact hx (gradFun_eq_zero_of_mfderiv_eq_zero g _
      (mfderiv_zero_of_not_mdifferentiableAt hn))
  constructor
  · by_contra hn
    have he := intrinsicDistanceTent_eq_one g p hr x (not_lt.mp hn)
    have hm : IsLocalMax (intrinsicDistanceTent g p r) x :=
      Eventually.of_forall fun y => by rw [he]; exact (intrinsicDistanceTent_mem_Icc g p r y).2
    exact hx (gradientFun_eq_zero_of_isLocalMax g hm hd)
  · by_contra hn
    have he := intrinsicDistanceTent_eq_zero g p hr x (not_lt.mp hn)
    have hm : IsLocalMin (intrinsicDistanceTent g p r) x :=
      Eventually.of_forall fun y => by rw [he]; exact (intrinsicDistanceTent_mem_Icc g p r y).1
    exact hx (gradientFun_eq_zero_of_isLocalMin g hm hd)

variable [T2Space M] [SigmaCompactSpace M]

private lemma bounded_rpow_integrable {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) [IsFiniteMeasure μ] {u : α → ℝ}
    (hu : AEStronglyMeasurable u μ) {C p : ℝ} (hp : 0 ≤ p)
    (hbound : ∀ x, |u x| ≤ C) :
    Integrable (fun x => Real.rpow |u x| p) μ := by
  apply (integrable_const (Real.rpow C p)).mono'
    ((Real.continuous_rpow_const hp).comp_aestronglyMeasurable hu.norm)
  filter_upwards with x
  change |Real.rpow |u x| p| ≤ Real.rpow C p
  exact (abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) p)).le.trans
    (Real.rpow_le_rpow (abs_nonneg _) (hbound x) hp)

private lemma bounded_rpow_integral_tendsto {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) [IsFiniteMeasure μ] {v : ℕ → α → ℝ} {u : α → ℝ}
    (hv : ∀ n, AEStronglyMeasurable (v n) μ) {C p : ℝ} (hp : 0 ≤ p)
    (hbound : ∀ n x, |v n x| ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (u x))) :
    Tendsto (fun n => ∫ x, Real.rpow |v n x| p ∂μ) atTop
      (𝓝 (∫ x, Real.rpow |u x| p ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => Real.rpow C p)
  · intro n
    exact (Real.continuous_rpow_const hp).comp_aestronglyMeasurable (hv n).norm
  · exact integrable_const _
  · intro n
    filter_upwards with x
    change |Real.rpow |v n x| p| ≤ Real.rpow C p
    exact (abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (v n x)) p)).le.trans
      (Real.rpow_le_rpow (abs_nonneg _) (hbound n x) hp)
  · filter_upwards [hlim] with x hx
    exact (Real.continuous_rpow_const hp).continuousAt.tendsto.comp hx.norm

/-- Compact-core Sobolev extends to every bounded intrinsic Lipschitz raw scalar.
The supplied physical cutoff energies produce its native H¹ realization, and
both the energy and all integrals concern its original canonical gradient. -/
theorem bounded_intrinsic_sobolev_of_cutoffs
    (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure I M g)]
    {S q : ℝ} (hq : 1 < q)
    (χ : ℕ → M → ℝ)
    (hχ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k) ∧ HasCompactSupport (χ k))
    (hχb : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ x, Tendsto (fun k => χ k x) atTop (𝓝 1))
    (hχE : Tendsto (fun k => ∫ x, g.inner x (gradFun g (χ k) x)
      (gradFun g (χ k) x) ∂riemannianVolumeMeasure I M g) atTop (𝓝 0))
    (hSob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → HasCompactSupport f →
      Real.rpow (∫ x, Real.rpow |f x| (2 * q) ∂riemannianVolumeMeasure I M g)
        (1 / q) ≤ S * ((∫ x, g.inner x (gradFun g f x) (gradFun g f x)
          ∂riemannianVolumeMeasure I M g) +
          ∫ x, (f x) ^ 2 ∂riemannianVolumeMeasure I M g))
    {u : M → ℝ} {L C : ℝ≥0}
    (hLip : ∀ x y, edist (u x) (u y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hC : ∀ x, ‖u x‖₊ ≤ C) :
    HasWeakRiemannianGradLp g u (fun x => gradFun g u x) ∧
    Integrable (fun x => (u x) ^ 2) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => Real.rpow |u x| (2 * q)) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => g.inner x (gradFun g u x) (gradFun g u x))
      (riemannianVolumeMeasure I M g) ∧
    (∃ hu : MemLp u 2 (riemannianVolumeMeasure I M g), ∃! a : TensorH1Compl g 0 0,
      scalarH1ToL2 g a = hu.toLp u ∧
      scalarMinimalEnergy g a a = ∫ x, g.inner x (gradFun g u x)
        (gradFun g u x) ∂riemannianVolumeMeasure I M g) ∧
    Real.rpow (∫ x, Real.rpow |u x| (2 * q) ∂riemannianVolumeMeasure I M g)
      (1 / q) ≤ S * ((∫ x, g.inner x (gradFun g u x) (gradFun g u x)
        ∂riemannianVolumeMeasure I M g) + ∫ x, (u x) ^ 2
        ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨hG, hu, hGn, _, hE, v, hv, hvL2, hvG, _⟩ :=
    intrinsic_lipschitz_exists_unique_tensorH1_of_cutoffs g hLip hC χ
      (fun k => (hχ k).1) (fun k => (hχ k).2) hχb hχlim hχE
  have hub (x : M) : |u x| ≤ (C : ℝ) := by
    simpa only [Real.norm_eq_abs] using (show ‖u x‖ ≤ (C : ℝ) by exact_mod_cast hC x)
  obtain ⟨F, _, _, _, _, _, _, _, hFw, hwL2, hwG⟩ :=
    exists_bounded_smooth_saturation_of_metricL2_approx g u (fun x => gradFun g u x)
      hG hu hGn C C.coe_nonneg hub v hv hvL2 hvG 1 zero_lt_one
  let w : ℕ → M → ℝ := fun n x => F (v n x)
  have hw (n : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (w n) ∧ HasCompactSupport (w n) :=
    ⟨(hFw n).1, (hFw n).2.1⟩
  have hwb (n : ℕ) (x : M) : |w n x| ≤ (C : ℝ) + 1 := (hFw n).2.2.2.1 x
  obtain ⟨a, ⟨haL, ha, _, haE⟩, _⟩ :=
    hG.exists_unique_scalarMinimalEnergy_of_metricL2_approx hu hGn w hw hwL2 hwG
  refine ⟨hG, hu.integrable_sq,
    bounded_rpow_integrable μ hu.aestronglyMeasurable (by linarith) hub, hE,
    ⟨hu, a, ⟨haL, haE⟩, fun b hb => scalarH1ToL2_injective g (hb.1.trans haL.symm)⟩, ?_⟩
  have hecont : Continuous (fun a : TensorH1Compl g 0 0 => scalarMinimalEnergy g a a) :=
    (scalarMinimalEnergy g).continuous.clm_apply continuous_id
  have heconv : Tendsto (fun n => ∫ x, g.inner x (gradFun g (w n) x)
      (gradFun g (w n) x) ∂μ) atTop
      (𝓝 (∫ x, g.inner x (gradFun g u x) (gradFun g u x) ∂μ)) := by
    have hh := hecont.continuousAt.tendsto.comp ha
    simp only [Function.comp_def, scalarMinimalEnergy_smoothToTensorH1Compl,
      SmoothCcTensor.scalar0_ofScalar, haE] at hh
    exact hh
  have him : TendstoInMeasure μ w atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hwL2
  obtain ⟨ns, hns, hnae⟩ := him.exists_seq_tendsto_ae
  have hpow : Tendsto (fun n => ∫ x, Real.rpow |w (ns n) x| (2 * q) ∂μ) atTop
      (𝓝 (∫ x, Real.rpow |u x| (2 * q) ∂μ)) :=
    bounded_rpow_integral_tendsto μ (fun n => (hw (ns n)).1.continuous.aestronglyMeasurable)
      (by linarith) (fun n => hwb (ns n)) hnae
  have hsq : Tendsto (fun n => ∫ x, (w (ns n) x) ^ 2 ∂μ) atTop
      (𝓝 (∫ x, (u x) ^ 2 ∂μ)) := by
    have hh := bounded_rpow_integral_tendsto μ
      (fun n => (hw (ns n)).1.continuous.aestronglyMeasurable)
      (p := 2) (by norm_num) (fun n => hwb (ns n)) hnae
    have he (t : ℝ) : Real.rpow |t| 2 = t ^ 2 := (Real.rpow_two _).trans (sq_abs _)
    simpa only [he] using hh
  have hleft := (Real.continuous_rpow_const (show 0 ≤ 1 / q by positivity)).continuousAt.tendsto
    |>.comp hpow
  have hright := ((heconv.comp hns.tendsto_atTop).add hsq).const_mul S
  exact le_of_tendsto_of_tendsto hleft hright
    (Eventually.of_forall fun n => hSob (w (ns n)) (hw (ns n)).1 (hw (ns n)).2)

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- The tent is continuous for the original manifold topology. -/
theorem continuous_intrinsicDistanceTent [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ} (hr : 0 < r) :
    Continuous (intrinsicDistanceTent g p r) :=
  intrinsic_lip_cont g (L := Real.toNNReal (2 / r))
    (intrinsicDistanceTent_lipschitz g p hr)

omit [SigmaCompactSpace M] in
/-- Sharp all-point physical gradient bound, including nondifferentiable points. -/
theorem norm_grad_intrinsicDistanceTent_le [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ} (hr : 0 < r) (x : M) :
    Real.sqrt (g.inner x (gradFun g (intrinsicDistanceTent g p r) x)
      (gradFun g (intrinsicDistanceTent g p r) x)) ≤ 2 / r := by
  have hh := Geometry.Riemannian.grad_norm_le_lip_all g (L := Real.toNNReal (2 / r))
    (intrinsicDistanceTent_lipschitz g p hr) (x := x)
  simpa only [Real.coe_toNNReal _ (by positivity : 0 ≤ 2 / r)] using hh

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma intrinsic_ball_measurable [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ} (hr : 0 < r) :
    MeasurableSet {x | riemannianEDistOf g p x < ENNReal.ofReal r} := by
  have hc : Continuous (fun x => (riemannianEDistOf g p x).toReal) :=
    intrinsic_lip_cont g (L := 1) (by
      simpa only [ENNReal.coe_one, one_mul] using
        Geometry.Metric.riemannianDistance_toReal_lipschitz g p)
  have he : {x | riemannianEDistOf g p x < ENNReal.ofReal r} =
      {x | (riemannianEDistOf g p x).toReal < r} := by
    ext x
    exact (ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top g p x)
      ENNReal.ofReal_ne_top).symm.trans (by
        simp only [ENNReal.toReal_ofReal hr.le, Set.mem_ofPred_eq])
  rw [he]
  exact (isOpen_lt hc continuous_const).measurableSet

private lemma integral_le_bound_volume {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) {s : Set α} (hs : MeasurableSet s) (C : ℝ)
    (hb : ∀ x, f x ≤ C) (hz : ∀ x ∉ s, f x = 0) :
    (∫ x, f x ∂μ) ≤ C * (μ s).toReal := by
  have hh := integral_mono hf ((integrable_const C).indicator hs) (fun x => by
    by_cases hx : x ∈ s
    · simpa only [Set.indicator_of_mem hx] using hb x
    · simp only [Set.indicator_of_notMem hx, hz x hx, le_refl])
  simpa only [integral_indicator_const C hs, smul_eq_mul, MeasureTheory.Measure.real,
    mul_comm] using hh

/-- Actual tent mass and energy bounds use its raw open-ball support. -/
theorem intrinsicDistanceTent_integral_bounds [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure I M g)]
    (p : M) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (hE : Integrable (fun x => g.inner x (gradFun g (intrinsicDistanceTent g p r) x)
      (gradFun g (intrinsicDistanceTent g p r) x)) (riemannianVolumeMeasure I M g)) :
    (∫ x, intrinsicDistanceTent g p r x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
      ((riemannianVolumeMeasure I M g)
        {x | riemannianEDistOf g p x < ENNReal.ofReal r}).toReal ∧
    (∫ x, g.inner x (gradFun g (intrinsicDistanceTent g p r) x)
      (gradFun g (intrinsicDistanceTent g p r) x) ∂riemannianVolumeMeasure I M g) ≤
      (4 / r ^ 2) * ((riemannianVolumeMeasure I M g)
        {x | riemannianEDistOf g p x < ENNReal.ofReal r}).toReal ∧
    Real.rpow (((riemannianVolumeMeasure I M g)
        {x | riemannianEDistOf g p x < ENNReal.ofReal (r / 2)}).toReal) (1 / q) ≤
      Real.rpow (∫ x, Real.rpow |intrinsicDistanceTent g p r x| (2 * q)
        ∂riemannianVolumeMeasure I M g) (1 / q) := by
  let μ := riemannianVolumeMeasure I M g
  let u := intrinsicDistanceTent g p r
  have hub (x : M) : |u x| ≤ 1 := by
    rw [abs_of_nonneg (intrinsicDistanceTent_mem_Icc g p r x).1]
    exact (intrinsicDistanceTent_mem_Icc g p r x).2
  have hcont := continuous_intrinsicDistanceTent g p hr
  have hu2 : Integrable (fun x => u x ^ 2) μ := by
    apply (integrable_const (1 : ℝ)).mono' (hcont.pow 2).aestronglyMeasurable
    filter_upwards with x
    change |u x ^ 2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    dsimp only [u]
    nlinarith [(intrinsicDistanceTent_mem_Icc g p r x).1,
      (intrinsicDistanceTent_mem_Icc g p r x).2]
  have hpow := bounded_rpow_integrable μ hcont.aestronglyMeasurable
    (show 0 ≤ 2 * q by positivity) hub
  refine ⟨?_, ?_, ?_⟩
  · have hh := integral_le_bound_volume μ hu2 (intrinsic_ball_measurable g p hr) 1
      (fun x => by
        have h := intrinsicDistanceTent_mem_Icc g p r x
        dsimp [u]; nlinarith [h.1, h.2])
      (fun x hx => by
        have he := intrinsicDistanceTent_eq_zero g p hr x (not_lt.mp hx)
        simp only [u, he, zero_pow (by decide : 2 ≠ 0)])
    simpa only [one_mul] using hh
  · apply integral_le_bound_volume μ hE (intrinsic_ball_measurable g p hr) (4 / r ^ 2)
    · intro x
      have hb := norm_grad_intrinsicDistanceTent_le g p hr x
      have hn := metric_inner_self_nonneg g x (gradFun g u x)
      have hs := Real.sq_sqrt hn
      have hc : (2 / r) ^ 2 = 4 / r ^ 2 := by ring
      nlinarith [Real.sqrt_nonneg (g.inner x (gradFun g u x) (gradFun g u x))]
    · intro x hx
      have hz : gradFun g u x = 0 := by
        by_contra hn
        exact hx ((support_grad_intrinsicDistanceTent g p hr hn).2)
      change g.inner x (gradFun g u x) (gradFun g u x) = 0
      simp only [hz, map_zero]
  · have hh : (μ {x | riemannianEDistOf g p x < ENNReal.ofReal (r / 2)}).toReal ≤
        ∫ x, Real.rpow |u x| (2 * q) ∂μ := by
      have hs := intrinsic_ball_measurable g p (show 0 < r / 2 by positivity)
      have h := integral_mono ((integrable_const (1 : ℝ)).indicator hs) hpow (fun x => by
        by_cases hx : riemannianEDistOf g p x < ENNReal.ofReal (r / 2)
        · have he := intrinsicDistanceTent_eq_one g p hr x hx.le
          rw [Set.indicator_of_mem (show x ∈ {x | riemannianEDistOf g p x <
            ENNReal.ofReal (r / 2)} from hx)]
          change (1 : ℝ) ≤ Real.rpow |u x| (2 * q)
          have heq : |u x| = 1 := by change |intrinsicDistanceTent g p r x| = 1; rw [he, abs_one]
          rw [heq]
          exact (Real.one_rpow _).ge
        · rw [Set.indicator_of_notMem (show x ∉ {x | riemannianEDistOf g p x <
            ENNReal.ofReal (r / 2)} from hx)]
          exact Real.rpow_nonneg (abs_nonneg (u x)) (2 * q))
      simpa only [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one,
        MeasureTheory.Measure.real] using h
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg hh (by positivity)

/-- The literal coefficient-five one-step physical recurrence, derived from
compact-core Sobolev and supplied vanishing-energy cutoffs. -/
theorem intrinsic_ball_dyadic_recurrence_of_core_sobolev [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure I M g)]
    {S q : ℝ} (hS : 0 < S) (hq : 1 < q)
    (χ : ℕ → M → ℝ)
    (hχ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k) ∧ HasCompactSupport (χ k))
    (hχb : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ x, Tendsto (fun k => χ k x) atTop (𝓝 1))
    (hχE : Tendsto (fun k => ∫ x, g.inner x (gradFun g (χ k) x)
      (gradFun g (χ k) x) ∂riemannianVolumeMeasure I M g) atTop (𝓝 0))
    (hSob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → HasCompactSupport f →
      Real.rpow (∫ x, Real.rpow |f x| (2 * q) ∂riemannianVolumeMeasure I M g)
        (1 / q) ≤ S * ((∫ x, g.inner x (gradFun g f x) (gradFun g f x)
          ∂riemannianVolumeMeasure I M g) +
          ∫ x, (f x) ^ 2 ∂riemannianVolumeMeasure I M g))
    (p : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Real.rpow (((riemannianVolumeMeasure I M g)
      {x | riemannianEDistOf g p x < ENNReal.ofReal (r / 2)}).toReal) (1 / q) ≤
      (5 * S / r ^ 2) * ((riemannianVolumeMeasure I M g)
        {x | riemannianEDistOf g p x < ENNReal.ofReal r}).toReal := by
  let u := intrinsicDistanceTent g p r
  have hu (x : M) : ‖u x‖₊ ≤ (1 : ℝ≥0) := by
    have hh : |u x| ≤ 1 := by
      rw [abs_of_nonneg (intrinsicDistanceTent_mem_Icc g p r x).1]
      exact (intrinsicDistanceTent_mem_Icc g p r x).2
    exact_mod_cast (show ‖u x‖ ≤ (1 : ℝ) by simpa only [Real.norm_eq_abs] using hh)
  obtain ⟨_, _, _, hE, _, hSobU⟩ := bounded_intrinsic_sobolev_of_cutoffs g hq χ
    hχ hχb hχlim hχE hSob (L := Real.toNNReal (2 / r))
    (intrinsicDistanceTent_lipschitz g p hr) hu
  obtain ⟨hm, he, hl⟩ := intrinsicDistanceTent_integral_bounds g p (q := q) hr (by linarith) hE
  let V := ((riemannianVolumeMeasure I M g)
    {x | riemannianEDistOf g p x < ENNReal.ofReal r}).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hmain := hl.trans hSobU
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hcoef : 4 / r ^ 2 + 1 ≤ 5 / r ^ 2 := by
    apply (le_div_iff₀ hr2).mpr
    have hrr : r ^ 2 ≤ 1 := by nlinarith
    have hid : (4 / r ^ 2 + 1) * r ^ 2 = 4 + r ^ 2 := by field_simp
    linarith
  calc
    _ ≤ S * ((∫ x, g.inner x (gradFun g u x) (gradFun g u x)
      ∂riemannianVolumeMeasure I M g) + ∫ x, u x ^ 2
        ∂riemannianVolumeMeasure I M g) := hmain
    _ ≤ S * ((4 / r ^ 2) * V + V) := mul_le_mul_of_nonneg_left (add_le_add he hm) hS.le
    _ = S * (4 / r ^ 2 + 1) * V := by ring
    _ ≤ S * (5 / r ^ 2) * V := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcoef hS.le) hV
    _ = _ := by ring

end DifferentialGeometry.Geometry.Measure

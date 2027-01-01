/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.IntrinsicSobolevRecurrence
import RicciFlow.Analysis.Sobolev.ScalarDistanceDomainAE

/-!
# Original-volume Sobolev and recurrence from almost-everywhere cutoffs

The original IntrinsicSobolevRecurrence arguments of Bennett Chow are reused
with the a.e. domain-admission producer. Its original source and public
pointwise interface are unchanged. The private power-integral calculations
are repeated here because they are not public interfaces. All gradients,
volumes and literal distance tents remain the original native objects.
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


variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]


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
theorem bounded_intrinsic_sobolev_of_ae_cutoffs
    (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure I M g)]
    {S q : ℝ} (hq : 1 < q)
    (χ : ℕ → M → ℝ)
    (hχ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k) ∧ HasCompactSupport (χ k))
    (hχb : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun k => χ k x) atTop (𝓝 1))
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
    intrinsic_lipschitz_exists_unique_tensorH1_of_ae_cutoffs g hLip hC χ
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

/-- The literal coefficient-five one-step physical recurrence, derived from
compact-core Sobolev and supplied vanishing-energy cutoffs. -/
theorem intrinsic_ball_dyadic_recurrence_of_ae_core_sobolev [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure I M g)]
    {S q : ℝ} (hS : 0 < S) (hq : 1 < q)
    (χ : ℕ → M → ℝ)
    (hχ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k) ∧ HasCompactSupport (χ k))
    (hχb : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun k => χ k x) atTop (𝓝 1))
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
  obtain ⟨_, _, _, hE, _, hSobU⟩ := bounded_intrinsic_sobolev_of_ae_cutoffs g hq χ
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

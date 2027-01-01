/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.RiemannianPoincareObservation
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Manifold.SmoothLocalExtension

/-! Buffered local smoothness suffices for the normalized Ricci Poincare estimate.
The same unit-volume factor is retained on the inner and outer balls. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
open Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The local L2 Poincare inequality in an arbitrary common nonnegative volume
normalization. It has the same reference factor on both balls. -/
theorem local_normalized_integral_sub_ball_average_sq_le_gradient_sq
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r ρ : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (h3rρ : 3 * r < ρ)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o ρ))
    {c : ℝ} (hc0 : 0 ≤ c) :
    c * (∫ x in riemannianBallOf g o r,
      (f x - ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤
      (8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r)))) *
      (c * ∫ y in riemannianBallOf g o (3 * r), normGradSqFun g f y
        ∂riemannianVolumeMeasure I M g) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let m := ∫ y, f y ∂μ[|riemannianBallOf g o r]
  have hopen (s : ℝ) : IsOpen (riemannianBallOf g o s) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hclosed : IsClosed (riemannianClosedBallOf g o (3 * r)) :=
    isClosed_le (continuous_riemannianEDist g o) continuous_const
  have hKU : riemannianClosedBallOf g o (3 * r) ⊆ riemannianBallOf g o ρ := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ρ) |>.mpr h3rρ)
  obtain ⟨F, hF, hFu⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn
    hclosed (hopen ρ) hKU hf
  have hval (x : M) (hx : x ∈ riemannianClosedBallOf g o (3 * r)) : F x = f x :=
    (hFu x hx).eq_of_nhds
  have hgradEq (x : M) (hx : x ∈ riemannianClosedBallOf g o (3 * r)) :
      normGradSqFun g F x = normGradSqFun g f x := by
    have hh : gradFun g F x = gradFun g f x := by
      simp only [gradFun_def]
      rw [(hFu x hx).mfderiv_eq]
      rfl
    simp only [normGradSqFun_def, hh]
  have hsub (s : ℝ) : riemannianBallOf g o s ⊆ riemannianClosedBallOf g o s := by
    intro x hx
    exact (show riemannianEDistOf g o x < ENNReal.ofReal s from hx).le
  have hrK : riemannianBallOf g o r ⊆ riemannianClosedBallOf g o (3 * r) := by
    intro x hx
    exact (hsub r hx).trans (ENNReal.ofReal_le_ofReal (by linarith : r ≤ 3 * r))
  have hiF : IntegrableOn (fun x => (F x - m) ^ 2) (riemannianBallOf g o r) μ :=
    ((((hF.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact
      (hg.closedEBall_isCompact o r))).mono_set (hsub r)
  have hi : IntegrableOn (fun x => (f x - m) ^ 2) (riemannianBallOf g o r) μ :=
    hiF.congr_fun (fun x hx => by
      dsimp only
      rw [hval x (hrK hx)]) (hopen r).measurableSet
  have hgradF : IntegrableOn (normGradSqFun g F) (riemannianBallOf g o (3 * r)) μ :=
    ((normGradSqFun_contMDiff g hF).continuous.continuousOn.integrableOn_compact
      (hg.closedEBall_isCompact o (3 * r))).mono_set (hsub (3 * r))
  have hgrad : IntegrableOn (normGradSqFun g f) (riemannianBallOf g o (3 * r)) μ :=
    hgradF.congr_fun (fun x hx => hgradEq x (hsub (3 * r) hx)) (hopen (3 * r)).measurableSet
  have hp := lintegral_enorm_sub_ball_average_sq_le_gradient_sq g hg hn o hq hr hRic
    ((hf.of_le (by simp)).mono (riemannianBallOf_mono g o h3rρ.le))
  have heq (x : M) : ‖f x - m‖ₑ ^ 2 = ENNReal.ofReal ((f x - m) ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  change (∫⁻ x in riemannianBallOf g o r, ‖f x - m‖ₑ ^ 2 ∂μ) ≤
    ENNReal.ofReal (8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
      Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r)))) *
    ∫⁻ y in riemannianBallOf g o (3 * r), ENNReal.ofReal (normGradSqFun g f y) ∂μ at hp
  simp_rw [heq] at hp
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hgrad
      (Eventually.of_forall (normGradSqFun_nonneg g f)),
    ← ENNReal.ofReal_mul (by positivity)] at hp
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun x => normGradSqFun_nonneg g f x))).mp hp
  have hh := mul_le_mul_of_nonneg_left hreal hc0
  simpa only [mul_left_comm c] using hh


variable [NeZero (Module.finrank ℝ E)]

/-- The actual smaller-ball variance in a unit-normalized observation is
controlled by the observed gradient energy on its threefold buffer. -/
theorem local_unit_weighted_ball_variance_le_gradient_energy
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r ρ : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (h3rρ : 3 * r < ρ)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o ρ)) :
    let V := riemannianVolumeMeasure I M g
    let σ : FiniteMeasure (riemannianClosedBallOf g o (3 * r)) :=
      (V (riemannianBallOf g o (3 * r)) / V (riemannianBallOf g o 1)).toNNReal •
        (riemannianBallProbability g hg o (3 * r) (by positivity)).toFiniteMeasure
    let S := {x : riemannianClosedBallOf g o (3 * r) | (x : M) ∈ riemannianBallOf g o r}
    (∫ x in S, (f x - (∫ y in S, f y ∂(σ : Measure _)) / (σ S : ℝ)) ^ 2
      ∂(σ : Measure _)) ≤
      (8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r)))) *
      ∫ x : riemannianClosedBallOf g o (3 * r), normGradSqFun g f x ∂(σ : Measure _) := by
  let V := riemannianVolumeMeasure I M g
  let σ : FiniteMeasure (riemannianClosedBallOf g o (3 * r)) :=
    (V (riemannianBallOf g o (3 * r)) / V (riemannianBallOf g o 1)).toNNReal •
      (riemannianBallProbability g hg o (3 * r) (by positivity)).toFiniteMeasure
  let S := {x : riemannianClosedBallOf g o (3 * r) | (x : M) ∈ riemannianBallOf g o r}
  let a := (V (riemannianBallOf g o 1)).toReal⁻¹
  have hInt (h : M → ℝ) : (∫ x in S, h x ∂(σ : Measure _)) =
      a * ∫ x in riemannianBallOf g o r, h x ∂V :=
    setIntegral_unit_weighted_riemannianBallProbability g hg o (by positivity)
      (by linarith : r ≤ 3 * r) h
  have hmass : (σ S : ℝ) = a * (V (riemannianBallOf g o r)).toReal := by
    have hh := hInt (fun _ => 1)
    simpa only [integral_const, Measure.restrict_apply_univ, smul_eq_mul, mul_one,
      Measure.real, ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ENNReal.coe_toReal] using hh
  have ha : a ≠ 0 := inv_ne_zero (ENNReal.toReal_ne_zero.mpr
    (riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 1)))
  have hm : (∫ y in S, f y ∂(σ : Measure _)) / (σ S : ℝ) =
      ∫ y, f y ∂V[|riemannianBallOf g o r] := by
    rw [hInt, hmass, ProbabilityTheory.cond, integral_smul_measure,
      ENNReal.toReal_inv, smul_eq_mul]
    field_simp
  change (∫ x in S, (f x - (∫ y in S, f y ∂(σ : Measure _)) / (σ S : ℝ)) ^ 2
      ∂(σ : Measure _)) ≤ _
  rw [hm, hInt (fun x => (f x - ∫ y, f y ∂V[|riemannianBallOf g o r]) ^ 2)]
  rw [integral_unit_weighted_riemannianBallProbability g hg o
    (show 0 < 3 * r by positivity) (normGradSqFun g f)]
  exact local_normalized_integral_sub_ball_average_sq_le_gradient_sq
    g hg hn o hq hr hRic h3rρ hf
    (inv_nonneg.mpr ENNReal.toReal_nonneg)


end RicciFlow.Analysis.Estimates

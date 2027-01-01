/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.RealGram
import RicciFlow.Geometry.Comparison.MovingBallAverages

/-! Mean-Gram control on the buffered ball for the original splitting map.
Ricci comparison derives the relative-volume factor, and conditional
averages transfer the actual absolute Gram budget. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open DifferentialGeometry Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.Measure
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace CheegerJiangNaber

/-- Relative-volume loss from B(16R) to B(12R) under κR ≤ 1. -/
def bufferedGramVolumeLoss (n : ℕ) : ℝ :=
  Real.exp (16 * ((n - 1 : ℕ) : ℝ)) * ((4 : ℝ) / 3) ^ n

theorem bufferedGramVolumeLoss_pos (n : ℕ) : 0 < bufferedGramVolumeLoss n := by
  unfold bufferedGramVolumeLoss
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual mean gradient Gram matrix of an original splitting remains
close to the identity on the buffered averaging ball. The loss follows from
Ricci volume comparison, without assuming noncollapse. -/
theorem IsHarmonicSplittingOnBall.buffered_mean_gram_error
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g) (p : M)
    {κ R δ : ℝ} (hκ : 0 ≤ κ) (hR : 0 < R) (hscale : κ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} (h : IsHarmonicSplittingOnBall g u p (16 * R) δ)
    (a b : Fin k) :
    |(∫ x, g.inner x (gradFun g (u a) x) (gradFun g (u b) x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p (12 * R)]) -
        if a = b then 1 else 0| ≤ bufferedGramVolumeLoss (Module.finrank ℝ E) * δ := by
  let μ := riemannianVolumeMeasure I M g
  let A := riemannianBallOf g p (12 * R)
  let B := riemannianBallOf g p (16 * R)
  let D := bufferedGramVolumeLoss (Module.finrank ℝ E)
  have hD : 0 < D := bufferedGramVolumeLoss_pos _
  have hsub : A ⊆ B := riemannianBallOf_mono g p (by linarith)
  have hm := riemannianBall_volume_ne_zero_ne_top g hg p (by positivity : 0 < 12 * R)
  let : IsProbabilityMeasure μ[|A] :=
    isProbabilityMeasure_cond_riemannianBall g hg p (by positivity : 0 < 12 * R)
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hm0 : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := by
    have hn' : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    linarith
  have hncast : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hcoef : Real.exp (κ * ((Module.finrank ℝ E : ℝ) - 1) * (16 * R)) *
      (16 * R / (12 * R)) ^ Module.finrank ℝ E ≤ D := by
    have hr : 16 * R / (12 * R) = (4 : ℝ) / 3 := by field_simp; ring
    rw [hr]
    dsimp only [D, bufferedGramVolumeLoss]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    rw [hncast]
    nlinarith only [mul_le_mul_of_nonneg_right hscale hm0]
  have hmass : μ B ≤ ENNReal.ofReal D * μ A :=
    (ball_volume_le_scaledRicci_power g hg hκ hRic p
      (by positivity : 0 < 12 * R) (by linarith : 12 * R ≤ 16 * R)).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) le_rfl)
  let f := fun x => g.inner x (gradFun g (u a) x) (gradFun g (u b) x) -
    if a = b then 1 else 0
  have hfi : Integrable f μ[|A] :=
    ((h.real_gram_bounds a b).1.smul_measure ENNReal.ofReal_ne_top).mono_measure
      (ProbabilityTheory.cond_le_smul_cond_of_mass_le hsub hm.1 hm.2 h.mass_ne_top hmass)
  have hgram : Integrable
      (fun x => g.inner x (gradFun g (u a) x) (gradFun g (u b) x)) μ[|A] := by
    simpa only [f, Pi.add_def, sub_add_cancel] using
      hfi.add (integrable_const (if a = b then (1 : ℝ) else 0))
  have heq : (∫ x, f x ∂μ[|A]) =
      (∫ x, g.inner x (gradFun g (u a) x) (gradFun g (u b) x) ∂μ[|A]) -
        if a = b then 1 else 0 := by
    rw [integral_sub hgram (integrable_const _)]
    simp
  rw [← heq]
  apply abs_integral_le_integral_abs.trans
  exact ProbabilityTheory.integral_cond_le_of_mass_le hsub hm.1 hm.2 h.mass_ne_top
    hD.le hmass (fun x => |f x|) (fun x => abs_nonneg _) (h.real_gram_bounds a b).1.abs
      (h.real_gram_bounds a b).2.le
end CheegerJiangNaber

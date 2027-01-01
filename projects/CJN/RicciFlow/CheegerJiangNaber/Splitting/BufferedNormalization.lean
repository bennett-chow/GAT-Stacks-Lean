/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.NormalizedSplitting
import RicciFlow.CheegerJiangNaber.Splitting.Restriction
import RicciFlow.Geometry.Comparison.MovingBallAverages

/-! Normalize an original splitting on a smaller averaging ball while retaining
its full splitting control on the original larger ball. The chosen positive
triangular matrix is quantitative and acts on the same original coordinates.
The relative-volume loss is proved from Ricci comparison, with no noncollapse
hypothesis. This supplies the analytic buffer needed by the residual route. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal ProbabilityTheory Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.Measure

/-- Relative-volume loss from B(16R) to B(2R) under κR ≤ 1. -/
def bufferedNormalizationVolumeLoss (n : ℕ) : ℝ :=
  Real.exp (16 * ((n - 1 : ℕ) : ℝ)) * 8 ^ n

/-- Positivity of the explicit buffered normalization volume loss. -/
theorem bufferedNormalizationVolumeLoss_pos (n : ℕ) :
    0 < bufferedNormalizationVolumeLoss n := by
  unfold bufferedNormalizationVolumeLoss
  positivity

/-- Input accuracy that allows normalization on B(2R) while retaining a
prescribed full splitting accuracy on the original B(16R). -/
def bufferedNormalizationTolerance (n k : ℕ) (ε : ℝ) : ℝ :=
  gramNormalizationTolerance k ε / (2 * (bufferedNormalizationVolumeLoss n + 1))

/-- The normalization tolerance is positive for positive output accuracy. -/
theorem bufferedNormalizationTolerance_pos (n k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < bufferedNormalizationTolerance n k ε := by
  exact div_pos (gramNormalizationTolerance_pos k hε)
    (by have h := bufferedNormalizationVolumeLoss_pos n; positivity)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Choose one near-identity positive triangular normalization using the
actual averaged Gram matrix on B(2R). The same matrix transforms the original
map on B(16R), where all full CJN splitting conditions remain controlled.
No caller-supplied exact normalization or relative-volume estimate is used. -/
theorem IsHarmonicSplittingOnBall.exists_buffered_normalized_splitting
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g) (p : M)
    {κ R δ ε : ℝ} (hκ : 0 ≤ κ) (hR : 0 < R) (hscale : κ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} (h : IsHarmonicSplittingOnBall g u p (16 * R) δ)
    (hδ : δ ≤ bufferedNormalizationTolerance (Module.finrank ℝ E) k ε) :
    ∃ A : Matrix (Fin k) (Fin k) ℝ, A.IsLowerTriangular ∧ (∀ a, 0 < A a a) ∧
      0 < A.det ∧ averagedGradientGram g (transformCoordinates A u) p (2 * R) = 1 ∧
      IsHarmonicSplittingOnBall g (transformCoordinates A u) p (16 * R) ε ∧
      ‖A - 1‖ ≤ (2 * gramNormalizationLoss k *
        (bufferedNormalizationVolumeLoss (Module.finrank ℝ E) + 1)) * δ := by
  let n := Module.finrank ℝ E
  let μ := riemannianVolumeMeasure I M g
  let S := riemannianBallOf g p (2 * R)
  let U := riemannianBallOf g p (16 * R)
  let D := bufferedNormalizationVolumeLoss n
  have hD : 0 < D := bufferedNormalizationVolumeLoss_pos n
  let T := 2 * (D + 1) * δ
  have hδ0 := h.tolerance_pos
  have hT0 : 0 < T := by dsimp [T]; positivity
  have hδT : δ ≤ T := by dsimp [T]; nlinarith [mul_pos hD hδ0]
  have hDT : D * δ < T := by dsimp [T]; nlinarith [mul_pos hD hδ0]
  have hT : T ≤ gramNormalizationTolerance k ε := by
    simpa only [T, mul_comm] using
      (le_div_iff₀ (by positivity : 0 < 2 * (D + 1))).mp hδ
  have hsub : S ⊆ U := riemannianBallOf_mono g p (by linarith)
  have hmS := riemannianBall_volume_ne_zero_ne_top g hg p (by positivity : 0 < 2 * R)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hm0 : 0 ≤ (n : ℝ) - 1 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcoef : Real.exp (κ * ((n : ℝ) - 1) * (16 * R)) * (16 * R / (2 * R)) ^ n ≤ D := by
    rw [show 16 * R / (2 * R) = (8 : ℝ) by field_simp; ring]
    dsimp [D, bufferedNormalizationVolumeLoss]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_sub hn, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_right hscale hm0]
  have hmass : μ U ≤ ENNReal.ofReal D * μ S :=
    (ball_volume_le_scaledRicci_power g hg hκ hRic p
      (by positivity : 0 < 2 * R) (by linarith : 2 * R ≤ 16 * R)).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) le_rfl)
  have hinner := h.of_subset_of_mass_le (by positivity : 0 < 2 * R)
    (by linarith : 2 * R ≤ 16 * R) hT0 hδT hD.le hDT hsub hmS.1 hmS.2 hmass
  obtain ⟨A, hAt, hAp, hdet, hnorm, _, hA⟩ := hinner.exists_normalized_splitting hT
  let q := gramNormalizationLoss k * T
  have hL1 := one_le_gramNormalizationLoss k
  have hL0 : 0 < gramNormalizationLoss k := by linarith
  have hTq : T ≤ q := by dsimp [q]; nlinarith
  have hq1 : q ≤ 1 := by
    have ht := hT.trans ((min_le_right _ _).trans (min_le_left _ _))
    simpa only [q, mul_comm] using (le_div_iff₀ hL0).mp ht
  have hbudget : 32 * ((k : ℝ) + 1) * q ≤ ε := by
    have ht := hT.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hb := (le_div_iff₀
      (by positivity : 0 < 32 * ((k : ℝ) + 1) * gramNormalizationLoss k)).mp ht
    dsimp [q]
    nlinarith only [hb]
  have houter := ((h.mono (hδT.trans hTq)).matrix_of_norm_sub_one_le hq1 A hA).mono hbudget
  refine ⟨A, hAt, hAp, hdet, hnorm, houter, ?_⟩
  exact hA.trans_eq (by dsimp [T]; ring)
end CheegerJiangNaber

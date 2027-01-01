/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.Basic
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.ConditionalAverage

/-! Restriction of the same CJN splitting map with explicit relative-volume loss.
This retains absolute Gram error, the joint differential bound and total Hessian
energy. It is useful for a fixed range of coarse scales in nondegeneration. -/

noncomputable section
open Bundle Manifold Set MeasureTheory WithLp
open scoped Manifold ContDiff ENNReal ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Tensor0SBundle Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Restrict the original map to a subball. The linear tolerance loss controls
both the absolute Gram error and the quadratic Hessian budget. -/
theorem IsHarmonicSplittingOnBall.of_subset_of_mass_le
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {o x : M} {r R δ ε D : ℝ} (h : IsHarmonicSplittingOnBall g u o R δ)
    (hr : 0 < r) (hrR : r ≤ R) (hε : 0 < ε) (hδε : δ ≤ ε) (hD : 0 ≤ D)
    (hsmall : D * δ < ε)
    (hsub : riemannianBallOf g x r ⊆ riemannianBallOf g o R)
    (hm0 : riemannianVolumeMeasure I M g (riemannianBallOf g x r) ≠ 0)
    (hmfin : riemannianVolumeMeasure I M g (riemannianBallOf g x r) ≠ ⊤)
    (hmass : riemannianVolumeMeasure I M g (riemannianBallOf g o R) ≤
      ENNReal.ofReal D * riemannianVolumeMeasure I M g (riemannianBallOf g x r)) :
    IsHarmonicSplittingOnBall g u x r ε := by
  have htransfer (F : M → ℝ≥0∞) :
      (∫⁻ y, F y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x r]) ≤
      ENNReal.ofReal D *
        ∫⁻ y, F y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R] :=
    ProbabilityTheory.lintegral_cond_le_of_mass_le hsub hm0 hmfin h.mass_ne_top hmass F le_rfl
  have hgram : ENNReal.ofReal D * ENNReal.ofReal δ < ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_mul hD]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hsmall
  have hsmall₂ : D * δ ^ 2 < ε ^ 2 := by
    calc
      D * δ ^ 2 = (D * δ) * δ := by ring
      _ < ε * δ := mul_lt_mul_of_pos_right hsmall h.tolerance_pos
      _ ≤ ε * ε := mul_le_mul_of_nonneg_left hδε hε.le
      _ = ε ^ 2 := by ring
  have htarget : ENNReal.ofReal D * ENNReal.ofReal (δ ^ 2) < ENNReal.ofReal (ε ^ 2) := by
    rw [← ENNReal.ofReal_mul hD]
    exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).2 hsmall₂
  refine ⟨hr, hε, hm0, hmfin, fun a => (h.smooth a).mono hsub,
    fun a y hy => h.harmonic a y (hsub hy), ?_, ?_, ?_⟩
  · intro a b
    exact (htransfer _).trans_lt
      ((mul_le_mul' le_rfl (h.gram a b).le).trans_lt hgram)
  · intro y hy w
    exact (h.differential y (hsub hy) w).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · have hrad : ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal (R ^ 2) :=
      ENNReal.ofReal_le_ofReal (by nlinarith [h.radius_pos])
    calc
      _ ≤ ENNReal.ofReal (R ^ 2) *
          (ENNReal.ofReal D *
            ∫⁻ y, ∑ a, ENNReal.ofReal (normSq0S g y 2 (hessTensorAt g (u a) y))
              ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) :=
        mul_le_mul' hrad (htransfer _)
      _ = ENNReal.ofReal D * (ENNReal.ofReal (R ^ 2) *
          ∫⁻ y, ∑ a, ENNReal.ofReal (normSq0S g y 2 (hessTensorAt g (u a) y))
            ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) := mul_left_comm _ _ _
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal (δ ^ 2) :=
        mul_le_mul' le_rfl h.hessian.le
      _ < _ := htarget

end CheegerJiangNaber

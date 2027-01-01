/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Splitting.Component
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.ConditionalAverage

/-! Restricting a splitting to a subball under a relative volume bound. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A smaller actual ball inherits the explicit harmonic splitting data with
the loss given by its relative mass. No normalization or integrability is assumed
beyond the stated positive finite ball masses and original splitting data. -/
theorem IsComponentSplittingOnBall.of_subset_of_mass_le
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {o x : M} {r R δ ε D : ℝ} (h : IsComponentSplittingOnBall g u o R δ)
    (hr : 0 < r) (hrR : r ≤ R) (hε : 0 < ε) (hδε : δ ≤ ε) (hD : 0 ≤ D)
    (hsmall : D * δ ^ 2 < ε ^ 2)
    (hsub : riemannianBallOf g x r ⊆ riemannianBallOf g o R)
    (hm0 : riemannianVolumeMeasure I M g (riemannianBallOf g x r) ≠ 0)
    (hmfin : riemannianVolumeMeasure I M g (riemannianBallOf g x r) ≠ ⊤)
    (hmass : riemannianVolumeMeasure I M g (riemannianBallOf g o R) ≤
      ENNReal.ofReal D * riemannianVolumeMeasure I M g (riemannianBallOf g x r)) :
    IsComponentSplittingOnBall g u x r ε := by
  have htransfer (F : M → ℝ≥0∞) :
      (∫⁻ y, F y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x r]) ≤
      ENNReal.ofReal D *
        ∫⁻ y, F y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R] :=
    ProbabilityTheory.lintegral_cond_le_of_mass_le hsub hm0 hmfin h.mass_ne_top hmass F le_rfl
  have htarget : ENNReal.ofReal D * ENNReal.ofReal (δ ^ 2) < ENNReal.ofReal (ε ^ 2) := by
    rw [← ENNReal.ofReal_mul hD]
    exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).2 hsmall
  refine ⟨hr, hε, hm0, hmfin, fun a => (h.smooth a).mono hsub,
    fun a y hy => h.harmonic a y (hsub hy),
    fun a y hy => (h.gradient a y (hsub hy)).trans (by linarith), ?_, ?_⟩
  · intro a b
    exact (htransfer _).trans_lt
      ((mul_le_mul' le_rfl (h.gram a b).le).trans_lt htarget)
  · intro a
    have hrad : ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal (R ^ 2) :=
      ENNReal.ofReal_le_ofReal (by nlinarith [h.radius_pos])
    calc
      _ ≤ ENNReal.ofReal (R ^ 2) *
          (ENNReal.ofReal D *
            ∫⁻ y, ENNReal.ofReal (normSq0S g y 2 (hessTensorAt g (u a) y))
              ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) :=
        mul_le_mul' hrad (htransfer _)
      _ = ENNReal.ofReal D * (ENNReal.ofReal (R ^ 2) *
          ∫⁻ y, ENNReal.ofReal (normSq0S g y 2 (hessTensorAt g (u a) y))
            ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) := mul_left_comm _ _ _
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal (δ ^ 2) :=
        mul_le_mul' le_rfl (h.hessian a).le
      _ < _ := htarget
end DifferentialGeometry

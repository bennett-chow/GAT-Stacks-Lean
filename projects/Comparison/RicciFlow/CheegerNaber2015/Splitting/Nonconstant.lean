/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Splitting.Centering

/-!
# Nondegeneracy of a component of a splitting map

The Gram condition excludes a constant component at tolerance at most one.
This condition distinguishes the scalar transformation theorem from the
arbitrary harmonic function in the printed Lemma 3.34.
-/

noncomputable section

open Set Bundle Manifold MeasureTheory
open scoped ContDiff ENNReal Manifold ProbabilityTheory

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every splitting component has nonzero gradient somewhere on the ball
when the tolerance is at most one. -/
theorem IsComponentSplittingOnBall.exists_grad_ne_zero {g : SmoothRiemannianMetric I M}
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {r ε : ℝ}
    (hu : IsComponentSplittingOnBall g u p r ε) (hε : ε ≤ 1) (a : Fin k) :
    ∃ x ∈ riemannianBallOf g p r, gradFun g (u a) x ≠ 0 := by
  by_contra! hz
  let μ := riemannianVolumeMeasure I M g
  let B := riemannianBallOf g p r
  have hB : IsOpen B := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  let : IsProbabilityMeasure μ[|B] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hu.mass_ne_zero hu.mass_ne_top
  have he : (∫⁻ x, ENNReal.ofReal ((g.inner x (gradFun g (u a) x)
      (gradFun g (u a) x) - 1) ^ 2) ∂μ[|B]) = 1 := by
    calc
      _ = ∫⁻ _ : M, (1 : ℝ≥0∞) ∂μ[|B] := by
        apply lintegral_congr_ae
        filter_upwards [ProbabilityTheory.ae_cond_mem hB.measurableSet] with x hx
        rw [hz x hx]
        norm_num
      _ = 1 := by simp
  have hgram := hu.gram a a
  simp only [↓reduceIte] at hgram
  rw [he] at hgram
  have hh : ε ^ 2 ≤ 1 := by nlinarith [hu.tolerance_pos]
  exact hgram.not_ge (by simpa using ENNReal.ofReal_le_ofReal hh)

/-- Positive scalar rescaling of a constant function still cannot split a
positive-rank scalar direction at tolerance at most one. -/
theorem not_componentSplitting_const (g : SmoothRiemannianMetric I M) (p : M) (r c : ℝ)
    {ε : ℝ} (hε : ε ≤ 1) :
    ¬ IsComponentSplittingOnBall g (fun (_ : Fin 1) (_ : M) => c) p r ε := by
  intro h
  obtain ⟨x, _, hx⟩ := h.exists_grad_ne_zero hε 0
  exact hx (Geometry.Connection.gradFun_const g c x)

end DifferentialGeometry

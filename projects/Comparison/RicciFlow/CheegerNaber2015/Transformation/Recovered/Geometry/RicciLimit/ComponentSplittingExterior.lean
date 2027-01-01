/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.HarmonicExteriorPoint
import RicciFlow.CheegerNaber2015.Splitting.Component

/-! Actual exterior points forced by nondegenerate component splitting. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A component of a splitting map with tolerance at most one is nonconstant.
A smooth harmonic extension to a ball therefore forces a point outside it. -/
theorem IsComponentSplittingOnBall.exists_exterior_point_of_harmonic_extension
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {o : M} {r ε R : ℝ}
    (h : IsComponentSplittingOnBall g u o r ε) (hε : ε ≤ 1)
    (a : Fin k) (hR : 0 < R)
    (hs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) (riemannianBallOf g o R))
    (hh : ∀ y ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g (u a) y = 0) :
    ∃ y : M, R ≤ (riemannianEDistOf g o y).toReal := by
  apply exists_exterior_point_of_local_harmonic_not_constant g hg o hR hs hh
  rintro ⟨c, hc⟩
  have heq : u a = fun _ => c := funext hc
  let : IsProbabilityMeasure (riemannianVolumeMeasure I M g)[|riemannianBallOf g o r] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite h.mass_ne_zero h.mass_ne_top
  have hbad := h.gram a a
  rw [heq] at hbad
  simp only [Geometry.Connection.gradFun_const, map_zero, ite_true, zero_sub,
    neg_sq, one_pow, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one] at hbad
  have hsmall : ENNReal.ofReal (ε ^ 2) ≤ 1 := by
    have he : ε ^ 2 ≤ 1 := by nlinarith [h.tolerance_pos]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal he
  exact (not_lt_of_ge hsmall) hbad

/-- Nonempty-rank component splitting on a complete manifold forces an actual
point at least the splitting radius away. No noncompactness is assumed. -/
theorem IsComponentSplittingOnBall.exists_exterior_point
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {o : M} {r ε : ℝ}
    (h : IsComponentSplittingOnBall g u o r ε) (hε : ε ≤ 1) (a : Fin k) :
    ∃ y : M, r ≤ (riemannianEDistOf g o y).toReal :=
  h.exists_exterior_point_of_harmonic_extension hg hε a h.radius_pos
    (h.smooth a) (h.harmonic a)
end DifferentialGeometry

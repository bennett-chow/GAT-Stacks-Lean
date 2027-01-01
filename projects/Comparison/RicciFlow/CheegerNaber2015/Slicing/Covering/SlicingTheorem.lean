/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.Covering.ExceptionalImage
import RicciFlow.CheegerNaber2015.Slicing.Covering.GoodValues

/-!
# The three conclusions of the Slicing Theorem from image coverage

Equation (1.34) is the independent almost-surjectivity input, cited in the
paper as Cheeger–Colding–Tian, Theorem 2.37. The exceptional-image and
all-radii estimates here come from the original splitting data. Centering the
target at the value of the map makes the statement invariant under translation.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Integral.Measure Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers

universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- A good-value set in Theorem 1.23. Fibers meet the unit source ball, and
every point of such a fiber inside that ball has a triangular correction on
every positive radius up to one. The correction is an actual invertible matrix. -/
def IsSlicingGoodValueSet {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (Eucl n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (Eucl n) M) (p : M) (u : Fin k → M → ℝ) (ε : ℝ)
    (G : Set (Euc k)) : Prop :=
  let f := euclideanTuple u
  let T := Metric.ball (f p) 1
  G ⊆ T ∧ MeasurableSet G ∧ volume.real T - ε < volume.real G ∧
    (∀ y ∈ G, ∃ x ∈ riemannianBallOf g p 1, f x = y) ∧
      ∀ x ∈ riemannianBallOf g p 1, f x ∈ G → ∀ r : ℝ, 0 < r → r ≤ 1 →
        ∃ L : Matrix (Fin k) (Fin k) ℝ, IsUnit L ∧ L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧
          IsComponentSplittingOnBall g (fun i y => ∑ j, L i j * u j y) x r ε

/-- The Slicing Theorem subject only to (1.34) on the centered Euclidean
target. The choice of δ depends on dimension and accuracy alone. -/
theorem exists_slicing_good_fibers_of_image_coverage (n : ℕ) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (Eucl n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (Eucl n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (Eucl n) M) (_ : RiemannianMetricComplete g) (p : M)
      (u : Fin (n - 2) → M → ℝ) {d : ℝ},
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * d) →
      IsComponentSplittingOnBall g u p 2 d → d ≤ δ →
      volume (Metric.ball (euclideanTuple u p) 1 \ euclideanTuple u '' riemannianBallOf g p 1) <
        ENNReal.ofReal (ε / 2) → ∃ G, IsSlicingGoodValueSet g p u ε G := by
  classical
  obtain ⟨δ, hδ, hδ1, hexc⟩ := exists_slicing_exceptional_image_bound.{u} n hn hε (half_pos hε)
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p u d hRic hu hd hcov
  obtain ⟨A, hA, hreg⟩ := hexc M g hg p u hRic hu hd
  let D := riemannianBallOf g p 1
  let f := euclideanTuple u
  let T := Metric.ball (f p) 1
  obtain ⟨G, hGT, hm, hvol, hfib, havoid⟩ := exists_good_values_of_image_estimates
    volume f D A T Metric.isOpen_ball.measurableSet measure_ball_lt_top.ne
    (half_pos hε).le hcov hA
  refine ⟨G, hGT, hm, ?_, hfib, ?_⟩
  · linarith
  · intro x hx hfx r hr hr1
    obtain ⟨L, hL, hpos, hs⟩ := hreg x hx (havoid x hfx) r hr hr1
    refine ⟨L, (Matrix.isUnit_iff_isUnit_det L).mpr ?_, hL, hpos, hs⟩
    rw [Matrix.det_of_isLowerTriangular _ hL]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_pos fun i _ => hpos i).ne'

end DifferentialGeometry

import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.TravelingBallComparison

/-! Positivity at the end of a straight path in three-space.
Geometry revision bafefb7ce5ce7e40417641d67e6e95727b7bba1f. -/

set_option autoImplicit false
noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology

namespace RicciFlowBook.Heat
local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem heat_positive_at_later_mark
    (G : MetricConnectionFamily (I := 𝓡 3) (M := E3) ℝ)
    (T : ℝ) (hT : 0 < T) (x₀ : E3) (r η C c : ℝ)
    (hr : 0 < r) (hη : 0 < η) (hc : 0 < c)
    (u : ℝ → E3 → ℝ)
    (hcont : ContinuousOn (fun p : ℝ × E3 => u p.1 p.2) (spacetimeSlab (M := E3) T))
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ x : E3, 0 ≤ u t x)
    (hsupport : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : E3,
      Nonempty (ParabolicUpperSupportAt G T (fun _ _ => 0) u t x))
    (hinit : ∀ x ∈ Metric.closedBall (0 : E3) r, η ≤ u 0 x)
    (hphase : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : E3,
      0 < travelingBallPhase T x₀ r t x →
        parabolicOperatorWithDrift G T (fun _ _ => 0) (travelingBallPhase T x₀ r) t x ≤ C)
    (hgradient : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : E3,
      0 < travelingBallPhase T x₀ r t x →
        c * ‖x - (t / T) • x₀‖ ^ 2 ≤
          (G.metric t).inner x
            (gradientAt G t (travelingBallPhase T x₀ r t) x)
            (gradientAt G t (travelingBallPhase T x₀ r t) x)) :
    0 < u T x₀ := by
  exact positive_of_traveling_ball_upper_supports G T hT x₀ r η C c hr hη hc u
    hcont hnonneg hsupport hinit hphase hgradient

#print axioms heat_positive_at_later_mark

end RicciFlowBook.Heat
end

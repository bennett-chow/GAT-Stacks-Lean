import Mixed
import MorseFlux
import ChernTransgression

/-! The integral conclusions for the explicit curvature polynomials.
The local exterior derivative identity is a hypothesis in this file. -/
noncomputable section
open Bundle Manifold Set Metric Module
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace IndexTheory.EvenRank
variable {n : ℕ} [NeZero n]
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M]
private local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

/-- Chern's formula on a compact domain, assuming the local transgression formula. -/
theorem cgb_domain_of_transgression [SigmaCompactSpace M] {K : Set M} {m : ℕ} (hd : n+1 = 2*m)
    (C : Topology.SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K) (hK : IsCompact K)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (h : DifferentialForm.exteriorDerivative (angular m g o) =
      -DifferentialForm.pullback (projection g) (projection g).contMDiff (euler m g o)) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    Homology.finiteHomologyType ℚ (TopCat.of K) ∧
      (Homology.eulerChar ℚ (TopCat.of K) : ℝ) =
      integralTopFormOn g o (euler m g o) K +
      integralTopForm (inducedMetric (C.inducedMetric g))
        (boundaryOrientation (C.inducedMetric g) (C.orientation o))
        (DifferentialForm.pullback (C.outwardUnitNormalMap g)
          (C.outwardUnitNormalMap g).contMDiff (angular m g o)) :=
  IndexTheory.normalizedAngular_integral_domain C hK g o
    ⟨euler m g o, angular m g o, h, angular_fiber hd g o⟩

/-- The closed formula for the metric Pfaffian under the same local identity. -/
theorem cgb_closed_of_transgression [CompactSpace M] {m : ℕ} (hd : n+1 = 2*m)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (h : DifferentialForm.exteriorDerivative (angular m g o) =
      -DifferentialForm.pullback (projection g) (projection g).contMDiff (euler m g o)) :
    Homology.finiteHomologyType ℚ (TopCat.of M) ∧
      integralTopForm g o (euler m g o) =
        (Homology.eulerChar ℚ (TopCat.of M) : ℝ) :=
  IndexTheory.normalizedAngular_integral_closed g o
    ⟨euler m g o, angular m g o, h, angular_fiber hd g o⟩


/-- The local recurrence alone suffices for the integral theorem. The forms
appearing in it are fixed by g and o on the actual unit tangent bundle. -/
theorem cgb_closed_of_recurrence [CompactSpace M] {m : ℕ} (hd : n+1 = 2*m)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (step : ∀ k < m, ∀ (p : MetricUnitTangent g)
      (X : Fin (n+1) → TangentSpace 𝓘(ℝ, Fin (finrank ℝ
        (EuclideanSpace ℝ (Fin (n+1)) × EuclideanSpace ℝ (Fin (n+1))) - finrank ℝ ℝ) → ℝ) p),
      DifferentialForm.exteriorDerivative (numerator k g o) p X =
      mixed k g o p X -
        (2*((m-k-1 : ℕ) : ℝ)+1)/(2*((k : ℝ)+1)) * mixed (k+1) g o p X) :
    Homology.finiteHomologyType ℚ (TopCat.of M) ∧
      integralTopForm g o (euler m g o) =
        (Homology.eulerChar ℚ (TopCat.of M) : ℝ) :=
  cgb_closed_of_transgression hd g o (transgression_of_recurrence hd g o step)

end IndexTheory.EvenRank

namespace IndexTheory.EvenRank
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]

/-- A concrete test of the general integration theorem. In rank four use
the independently constructed forms in the pinned Forms project. -/
def fourDatum (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4) :
    AngularDatum (n := 3) g o where
  baseForm := EulerForm.four g o
  angular := AngularForm.four g o
  transgression := AngularForm.exteriorDerivative_four g o
  fiber := by
    intro x b hb ho
    let q : SmoothRiemannianMetric (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      Geometry.roundMetric
    have ha := (integralTopForm_radial_unitSphere_general q).symm.trans
      (integralTopForm_radial_unitSphere_four q)
    rw [ha]
    exact AngularForm.four_fiberParametrizationOfBasis g o x b hb ho

theorem closed_four_by_localization [CompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4) :
    Homology.finiteHomologyType ℚ (TopCat.of M) ∧
      integralTopForm g o (EulerForm.four g o) =
        (Homology.eulerChar ℚ (TopCat.of M) : ℝ) :=
  normalizedAngular_integral_closed (n := 3) g o (fourDatum g o)

end IndexTheory.EvenRank

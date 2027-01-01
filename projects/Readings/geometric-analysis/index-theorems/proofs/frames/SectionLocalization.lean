import IndexTheory.Geometry.AngularForm
import IndexTheory.Integration.PuncturedBoundarySignedIntegral
import IndexTheory.Integration.ChartBallIntegralDecomposition
import IndexTheory.Integration.SmoothDomainStokes

/-! # Localization of a transgressed top form on a punctured compact domain

Adapted from IndexTheory.Geometry.AngularSectionStokes and CompactFieldLocalization.
The angular and base forms are now inputs in every dimension ≥ 2. -/
noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace IndexTheory.EvenRank
variable {n : ℕ} [NeZero n]
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] [SigmaCompactSpace M] {K : Set M}
local notation "SModel" n => 𝓘(ℝ, Fin (finrank ℝ ((EuclideanSpace ℝ (Fin (n+1))) × (EuclideanSpace ℝ (Fin (n+1)))) - finrank ℝ ℝ) → ℝ)

/-- Stokes applied to a section of the unit tangent bundle and any
transgression pair, with the outward-first boundary orientation. -/
theorem integral_section_transgression
    (C : Topology.SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K) (hK : IsCompact K)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (ξ : DifferentialForm (𝓡 (n+1)) M (n+1)) (η : DifferentialForm (SModel n) (MetricUnitTangent g) n)
    (hdη : DifferentialForm.exteriorDerivative η =
      -DifferentialForm.pullback (projection g) (projection g).contMDiff ξ) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∀ (u : C^∞⟮𝓡∂ (n+1), K; SModel n, MetricUnitTangent g⟯),
      projection g ∘ u = (Subtype.val : K → M) →
    integralTopFormOn g o ξ K +
    integralTopForm (inducedMetric (C.inducedMetric g))
      (boundaryOrientation (C.inducedMetric g) (C.orientation o))
      (DifferentialForm.pullback (u ∘ boundaryInclusion (𝓡∂ (n+1)) K)
        (u.contMDiff.comp boundaryInclusion_contMDiff) η) = 0 := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  dsimp only
  intro u hu
  let α := DifferentialForm.pullback u u.contMDiff η
  let β := DifferentialForm.pullback (Subtype.val : K → M) C.contMDiff_subtype_val
    ξ
  have hd : DifferentialForm.pullback u u.contMDiff
      (DifferentialForm.exteriorDerivative η) = -β := by
    rw [hdη]
    change DifferentialForm.pullback u u.contMDiff
      ((-1 : ℝ) • DifferentialForm.pullback (projection g) (projection g).contMDiff
        ξ) = (-1 : ℝ) • β
    rw [DifferentialForm.pullback_smul,← DifferentialForm.pullback_comp]
    simp only [hu,β]
  have hStokes := integralTopForm_eq_boundary_of_exteriorDerivativeAtInterior
    (C.inducedMetric g) (C.orientation o) α (-β) (by
      intro x hx
      rw [← hd]
      exact (DifferentialForm.exteriorDerivativeAtInterior_pullback u u.contMDiff
        η x hx))
  rw [integralTopForm_neg,C.integralTopForm_inclusion hK.isClosed g o] at hStokes
  change _ = integralTopForm _ _ (DifferentialForm.pullback
    (boundaryInclusion (𝓡∂ (n+1)) K) boundaryInclusion_contMDiff
    (DifferentialForm.pullback u u.contMDiff η)) at hStokes
  rw [← DifferentialForm.pullback_comp] at hStokes
  linarith

open Metric
variable {A : Type} [Fintype A]
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

/-- For actual disjoint chart balls and a single section on the complement,
the interior integral plus the outer flux is the sum of the ball integrals
and the positively oriented inner sphere fluxes. -/
theorem integral_punctured_section
    (C : Topology.SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K) (hK : IsCompact K)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (ξ : DifferentialForm (𝓡 (n+1)) M (n+1)) (η : DifferentialForm (SModel n) (MetricUnitTangent g) n)
    (hdη : DifferentialForm.exteriorDerivative η =
      -DifferentialForm.pullback (projection g) (projection g).contMDiff ξ)
    (c : A → Topology.BallChart (n+1) (𝓡 (n+1)) M)
    (hdisj : Pairwise fun a b => Disjoint
      ((c a).chart '' closedBall (0 : (EuclideanSpace ℝ (Fin (n+1)))) 2)
      ((c b).chart '' closedBall (0 : (EuclideanSpace ℝ (Fin (n+1)))) 2))
    (hinside : ∀ a, (c a).chart '' closedBall (0 : (EuclideanSpace ℝ (Fin (n+1)))) 1 ⊆ interior K)
    (hpos : ∀ (a : A) (z : sphere (0 : (EuclideanSpace ℝ (Fin (n+1)))) 1),
      Orientation.map (Fin (n+1))
        (((c a).chart.isLocalDiffeomorphAt (𝓡 (n+1)) (𝓡 (n+1)) ∞
          ((c a).sphere_subset_source z.property)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation = o.orientation ((c a).chart z.val))
    (σ : SmoothRiemannianMetric (𝓡 n) (sphere (0 : (EuclideanSpace ℝ (Fin (n+1)))) 1)) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let P := K \ ⋃ a, (c a).chart '' ball (0 : (EuclideanSpace ℝ (Fin (n+1)))) 1
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    let _ := D.isManifold
    let _ : CompactSpace P := isCompact_iff_compactSpace.mp
      (Topology.SmoothBoundaryAtlas.isCompact_punctureBalls hK c)
    ∀ (u : C^∞⟮𝓡∂ (n+1), P; SModel n, MetricUnitTangent g⟯),
    projection g ∘ u = (Subtype.val : P → M) →
    let β := DifferentialForm.pullback (u ∘ boundaryInclusion (𝓡∂ (n+1)) P)
      (u.contMDiff.comp boundaryInclusion_contMDiff) η
    integralTopFormOn g o ξ K +
      integralTopForm (inducedMetric (C.inducedMetric g))
        (boundaryOrientation (C.inducedMetric g) (C.orientation o))
        (DifferentialForm.pullback (C.puncturedOuterBoundaryDiffeomorph hK.isClosed c hdisj hinside)
          (C.puncturedOuterBoundaryDiffeomorph hK.isClosed c hdisj hinside).contMDiff
          (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)) =
      ∑ a, (integralTopForm σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
        (DifferentialForm.pullback (C.puncturedInnerBoundaryDiffeomorph hK.isClosed c hdisj hinside a)
          (C.puncturedInnerBoundaryDiffeomorph hK.isClosed c hdisj hinside a).contMDiff
          (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)) +
        integralTopFormOn g o ξ
          ((c a).chart '' closedBall (0 : (EuclideanSpace ℝ (Fin (n+1)))) 1)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let P := K \ ⋃ a, (c a).chart '' ball (0 : (EuclideanSpace ℝ (Fin (n+1)))) 1
  let D := C.punctureBalls c hdisj hinside
  let hP := Topology.SmoothBoundaryAtlas.isCompact_punctureBalls hK c
  let _ := D.toChartedSpace
  let _ := D.isManifold
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp hP
  dsimp only
  intro u hu
  let β := DifferentialForm.pullback (u ∘ boundaryInclusion (𝓡∂ (n+1)) P)
    (u.contMDiff.comp boundaryInclusion_contMDiff) η
  have hStokes := integral_section_transgression D hP g o ξ η hdη u hu
  have hSigned := C.integralTopForm_punctured_boundary_eq_outer_sub_sum
    (Nat.pos_of_ne_zero (NeZero.ne n)) hK c hdisj hinside g o hpos σ β
  rw [hSigned] at hStokes
  have hBulk := integralTopFormOn_punctured_chartBalls g o ξ hK c
    (fun a => (hinside a).trans interior_subset)
    (fun a b hab => (hdisj hab).mono
      (image_mono (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)))
      (image_mono (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2))))
  rw [Finset.sum_add_distrib]
  linarith only [hStokes,hBulk]

end IndexTheory.EvenRank

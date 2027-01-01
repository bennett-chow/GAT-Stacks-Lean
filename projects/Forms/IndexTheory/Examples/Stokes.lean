import IndexTheory

open Bundle Manifold Metric Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

noncomputable section

/-- Concrete consumer on the actual Euclidean unit four-ball. -/
example (g : SmoothRiemannianMetric (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (o : ManifoldOrientation (𝓡 4) (EuclideanSpace ℝ (Fin 4)) 4)
    (α : DifferentialForm (𝓡 4) (EuclideanSpace ℝ (Fin 4)) 3) :
    let K := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1
    let C := IndexTheory.unitClosedBallAtlas 3
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    IndexTheory.integralTopFormOn g o (DifferentialForm.exteriorDerivative α) K =
      IndexTheory.integralTopForm (inducedMetric (C.inducedMetric g))
        (IndexTheory.boundaryOrientation (C.inducedMetric g) (C.orientation o))
        (DifferentialForm.pullback
          ((Subtype.val : K → EuclideanSpace ℝ (Fin 4)) ∘ boundaryInclusion (𝓡∂ 4) K)
          (C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff) α) :=
  (IndexTheory.unitClosedBallAtlas 3).integralTopFormOn_exteriorDerivative_eq_boundary
    (isCompact_closedBall _ _) g o α

end

noncomputable section

open DifferentialGeometry.Topology

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

/-- The actual compact cylinder `S³ × [0,1]`, for any ambient smooth metric,
orientation and three-form. Both boundary components use the constructed normal. -/
example
    (g : SmoothRiemannianMetric ((𝓡 3).prod 𝓘(ℝ, ℝ))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ))
    (o : ManifoldOrientation ((𝓡 3).prod 𝓘(ℝ, ℝ))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) 4)
    (α : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) 3) :
    let K := (univ ×ˢ Icc (0 : ℝ) 1 : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ))
    let C := cylinderBoundaryAtlas (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (show (0 : ℝ) < 1 by norm_num)
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
    IndexTheory.integralTopForm (C.inducedMetric g) (C.orientation o)
      (DifferentialForm.pullback (Subtype.val : K → _) C.contMDiff_subtype_val
        (DifferentialForm.exteriorDerivative α)) =
      IndexTheory.integralTopForm (inducedMetric (C.inducedMetric g))
        (IndexTheory.boundaryOrientation (C.inducedMetric g) (C.orientation o))
        (DifferentialForm.pullback
          ((Subtype.val : K → _) ∘ boundaryInclusion (𝓡∂ 4) K)
          (C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff) α) :=
  (cylinderBoundaryAtlas (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (show (0 : ℝ) < 1 by norm_num)).integralTopForm_pullback_exteriorDerivative_eq_boundary
      (isCompact_univ.prod isCompact_Icc) g o α

/-- The actual four-ball with finitely many buffered interior coordinate balls
removed. Neither a punctured-domain atlas nor Stokes is a supplied premise. -/
example {A : Type*} [Finite A]
    (c : A → BallChart 4 (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (hsep : Pairwise fun a b => Disjoint
      ((c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2)
      ((c b).chart '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2))
    (hin : ∀ a, (c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1
      ⊆ interior (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (g : SmoothRiemannianMetric (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (o : ManifoldOrientation (𝓡 4) (EuclideanSpace ℝ (Fin 4)) 4)
    (α : DifferentialForm (𝓡 4) (EuclideanSpace ℝ (Fin 4)) 3) :
    let K := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \
      ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1
    let C := (IndexTheory.unitClosedBallAtlas 3).punctureBalls c hsep hin
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp
      (SmoothBoundaryAtlas.isCompact_punctureBalls (isCompact_closedBall _ _) c)
    IndexTheory.integralTopFormOn g o (DifferentialForm.exteriorDerivative α) K =
      IndexTheory.integralTopForm (inducedMetric (C.inducedMetric g))
        (IndexTheory.boundaryOrientation (C.inducedMetric g) (C.orientation o))
        (DifferentialForm.pullback
          ((Subtype.val : K → EuclideanSpace ℝ (Fin 4)) ∘ boundaryInclusion (𝓡∂ 4) K)
          (C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff) α) :=
  ((IndexTheory.unitClosedBallAtlas 3).punctureBalls c hsep hin).integralTopFormOn_exteriorDerivative_eq_boundary
    (SmoothBoundaryAtlas.isCompact_punctureBalls (isCompact_closedBall _ _) c) g o α

end

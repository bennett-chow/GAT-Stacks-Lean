import IndexTheory.Geometry.NestedDomainNormals
import IndexTheory.Integration.BoundaryVolumeForm
import IndexTheory.Topology.BoundaryFrontierDiffeomorph

/-! # Orientation on a shared outer boundary -/
noncomputable section
open Set Manifold Module Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {n : ℕ} [NeZero n] {K L : Set M}

/-- The literal ambient identification of a shared boundary of nested domains
preserves their actual outward-first orientations. -/
theorem boundaryDiffeomorph_preservesOrientation_of_subset
    (C : SmoothBoundaryAtlas I (n+1) K) (D : SmoothBoundaryAtlas I (n+1) L)
    (hLK : L ⊆ K) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := D.toChartedSpace
    let _ := D.isManifold
    ∀ (U : TopologicalSpace.Opens (BoundaryManifold (𝓡∂ (n+1)) L))
      (F : BoundaryManifold (𝓡∂ (n+1)) K ≃ₘ⟮HasSmoothBoundary.boundaryModel (𝓡∂ (n+1)),
        HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))⟯ U),
      (∀ x, (F x).val.val.val = x.val.val) →
      F.preservesOrientation
        (IndexTheory.boundaryOrientation (C.inducedMetric g) (C.orientation o))
        ((IndexTheory.boundaryOrientation (D.inducedMetric g) (D.orientation o)).restrictOpen U) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ := D.toChartedSpace
  let _ := D.isManifold
  dsimp only
  intro U F hpoint x
  let BC := BoundaryManifold (𝓡∂ (n+1)) K
  let BD := BoundaryManifold (𝓡∂ (n+1)) L
  let J := HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))
  let y : BD := (F x).val
  let LC := mfderiv (𝓡∂ (n+1)) I (Subtype.val : K → M) x.val
  let LD := mfderiv (𝓡∂ (n+1)) I (Subtype.val : L → M) y.val
  let oC := IndexTheory.boundaryOrientation (C.inducedMetric g) (C.orientation o)
  let oD := IndexTheory.boundaryOrientation (D.inducedMetric g) (D.orientation o)
  let b := (oC.orientation x).someBasis (by
    simpa only [Fintype.card_fin,Nat.add_sub_cancel] using
      ((tangentSpaceCastModel J x).toLinearEquiv.finrank_eq.trans
        finrank_euclideanSpace_fin).symm)
  have hb : b.orientation = oC.orientation x := Orientation.someBasis_orientation _ _
  let c := b.map (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have hfun : ((Subtype.val : L → M) ∘ boundaryInclusion (𝓡∂ (n+1)) L ∘
      (Subtype.val : U → BD) ∘ F) =
      (Subtype.val : K → M) ∘ boundaryInclusion (𝓡∂ (n+1)) K := funext hpoint
  have hv (i : Fin n) : LD (boundaryInclusionMfderiv y (c i)) =
      LC (boundaryInclusionMfderiv x (b i)) := by
    have h₁ := mfderiv_comp x
      (((D.contMDiff_subtype_val.comp boundaryInclusion_contMDiff).comp
        (_root_.contMDiff_subtype_val (U := U) (n := ∞))).mdifferentiableAt (by simp))
      (F.contMDiff.mdifferentiableAt (by simp))
    have h₂ := mfderiv_comp (F x)
      ((D.contMDiff_subtype_val.comp boundaryInclusion_contMDiff).mdifferentiableAt (by simp))
      ((_root_.contMDiff_subtype_val (U := U) (n := ∞)).mdifferentiableAt (by simp))
    have h₃ := mfderiv_comp y (D.contMDiff_subtype_val.mdifferentiableAt (by simp))
      ((boundaryInclusion_contMDiff (I := 𝓡∂ (n+1)) (M := L)).mdifferentiableAt (by simp))
    have h₄ := mfderiv_comp x (C.contMDiff_subtype_val.mdifferentiableAt (by simp))
      (boundaryInclusion_contMDiff.mdifferentiableAt (by simp))
    simp only [Function.comp_assoc] at h₁ h₂
    rw [mfderiv_subtype_val] at h₂
    have h₁v := congrArg (fun A => A (b i)) h₁
    rw [hfun] at h₁v
    have h₂v := congrArg (fun A => A (c i)) h₂
    have h₃v := congrArg (fun A => A (c i)) h₃
    have h₄v := congrArg (fun A => A (b i)) h₄
    exact h₃v.symm.trans (h₂v.symm.trans (h₁v.symm.trans h₄v))
  have hν : LD (outwardNormal (D.inducedMetric g) y) =
      LC (outwardNormal (C.inducedMetric g) x) :=
    (C.inclusion_outwardNormal_eq_of_subset D hLK g x y (hpoint x).symm).symm
  have hc : c.orientation = oD.orientation y := by
    apply (IndexTheory.boundaryOrientation_basis_iff (D.inducedMetric g) (D.orientation o) y c).mpr
    have hp := (IndexTheory.boundaryOrientation_basis_iff (C.inducedMetric g) (C.orientation o) x b).mp hb
    have he : IndexTheory.metricVolumeFormAt (D.inducedMetric g) (D.orientation o) y.val
        (Fin.cons (α := fun _ : Fin (n+1) => TangentSpace (𝓡∂ (n+1)) y.val) (outwardNormal (D.inducedMetric g) y) (fun i => boundaryInclusionMfderiv y (c i))) =
      IndexTheory.metricVolumeFormAt (C.inducedMetric g) (C.orientation o) x.val
        (Fin.cons (α := fun _ : Fin (n+1) => TangentSpace (𝓡∂ (n+1)) x.val) (outwardNormal (C.inducedMetric g) x) (fun i => boundaryInclusionMfderiv x (b i))) := by
      rw [← D.volumeFormAt_inclusion g o y.val,← C.volumeFormAt_inclusion g o x.val]
      change IndexTheory.metricVolumeFormAt g o y.val.val
        (fun i : Fin (n+1) => LD ((Fin.cons (α := fun _ : Fin (n+1) => TangentSpace (𝓡∂ (n+1)) y.val) (outwardNormal (D.inducedMetric g) y)
          (fun j => boundaryInclusionMfderiv y (c j))) i)) =
        IndexTheory.metricVolumeFormAt g o x.val.val
        (fun i : Fin (n+1) => LC ((Fin.cons (α := fun _ : Fin (n+1) => TangentSpace (𝓡∂ (n+1)) x.val) (outwardNormal (C.inducedMetric g) x)
          (fun j => boundaryInclusionMfderiv x (b j))) i))
      have hevec : (fun i : Fin (n+1) => LD ((Fin.cons (α := fun _ : Fin (n+1) => TangentSpace (𝓡∂ (n+1)) y.val) (outwardNormal (D.inducedMetric g) y)
          (fun j => boundaryInclusionMfderiv y (c j))) i)) =
        (fun i : Fin (n+1) => LC ((Fin.cons (α := fun _ : Fin (n+1) => TangentSpace (𝓡∂ (n+1)) x.val) (outwardNormal (C.inducedMetric g) x)
          (fun j => boundaryInclusionMfderiv x (b j))) i)) := by
        funext i
        exact Fin.cases hν hv i
      rw [hevec]
      rw [show y.val.val = x.val.val from hpoint x]
    exact he.symm ▸ hp
  change Orientation.map (Fin n) (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    (oC.orientation x) = oD.orientation y
  rw [← hb,← Basis.orientation_map]
  exact hc

end DifferentialGeometry.Topology.SmoothBoundaryAtlas

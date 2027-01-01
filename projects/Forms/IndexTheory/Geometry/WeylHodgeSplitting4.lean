import IndexTheory.Geometry.MetricWeylCurvature4
import IndexTheory.Geometry.SmoothMetricHodgeStar
import IndexTheory.Algebra.WeylHodge4

/-! # Hodge invariance of the actual smooth Weyl operator -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators Matrix



namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

private local instance : FiniteDimensional ℝ (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ Euclidean4)).finiteDimensional_of_finite

/-- The actual Weyl operator acts linearly on smooth two-forms. -/
def metricWeylTwoForm (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) :
    DifferentialForm 𝓘(ℝ, Euclidean4) M 2 →ₗ[ℝ]
      DifferentialForm 𝓘(ℝ, Euclidean4) M 2 where
  toFun α := ⟨fun x => metricWeylOperator4 g x (α x),
    (metricWeylOperator4 g).contMDiff.clm_bundle_apply α.contMDiff⟩
  map_add' α β := by
    apply ContMDiffSection.ext
    intro x
    exact map_add (metricWeylOperator4 g x) (α x) (β x)
  map_smul' c α := by
    apply ContMDiffSection.ext
    intro x
    exact map_smul (metricWeylOperator4 g x) c (α x)

@[simp] theorem metricWeylTwoForm_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (α : DifferentialForm 𝓘(ℝ, Euclidean4) M 2) (x : M) :
    metricWeylTwoForm g α x = metricWeylOperator4 g x (α x) := rfl

omit [T2Space M] in
private theorem smoothStar_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (α : DifferentialForm 𝓘(ℝ, Euclidean4) M 2) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) :
    twoFormCoordinates (metricHodgeStarTwoForm g o α x) b =
      CurvatureCoordinates4.hodgeStarMatrix *ᵥ twoFormCoordinates (α x) b := by
  let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  rw [metricHodgeStarTwoForm_apply]
  have h := metric_hodgeStar_twoFormCoordinates g o x b hON hpos
    ((exteriorPower.musicalEquiv 2).symm (α x))
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.trans (CurvatureCoordinates4.hodgeStarMatrix_mulVec _).symm

/-- The Weyl operator of the given metric preserves both Hodge summands:
it commutes with the canonical smooth two-form star. -/
theorem metricWeylTwoForm_hodgeStar
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (α : DifferentialForm 𝓘(ℝ, Euclidean4) M 2) :
    metricWeylTwoForm g (metricHodgeStarTwoForm g o α) =
      metricHodgeStarTwoForm g o (metricWeylTwoForm g α) := by
  apply ContMDiffSection.ext
  intro x
  obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  apply (twoFormCoordinatesEquiv b).injective
  change twoFormCoordinates (metricWeylTwoForm g (metricHodgeStarTwoForm g o α) x) b =
    twoFormCoordinates (metricHodgeStarTwoForm g o (metricWeylTwoForm g α) x) b
  rw [metricWeylTwoForm_apply, metricWeylOperator4_coordinates g x b hON,
    smoothStar_coordinates g o α x b hON hpos,
    smoothStar_coordinates g o (metricWeylTwoForm g α) x b hON hpos,
    metricWeylTwoForm_apply, metricWeylOperator4_coordinates g x b hON,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    CurvatureCoordinates4.weylMatrix_hodgeStarMatrix]

end IndexTheory

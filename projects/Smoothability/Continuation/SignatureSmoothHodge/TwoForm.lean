import Continuation.SignatureMetricHodge.All
import Continuation.SignatureRoughLaplacian.All
import Continuation.SignatureAlternatingSections.All

/-! The original smooth Hodge star on two-forms, with its actual metric and orientation. -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private def starContractionSlots : Equiv.Perm (Fin 6) where
  toFun := ![4, 5, 0, 2, 1, 3]
  invFun := ![2, 4, 3, 5, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def starContractionInput (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 2) :
    Tensor0SField (I := I) (M := M) (n := ∞) 6 := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  exact Tensor0SField.domDomCongr ∞ starContractionSlots
    (tensor0SFieldProduct ∞
      (⟨fun x => (metricVolumeForm g o x).toContinuousMultilinearMap,
        (metricVolumeForm g o).contMDiff.alternating_bundle_toMultilinear⟩)
      (⟨fun x => (α x).toContinuousMultilinearMap,
        α.contMDiff.alternating_bundle_toMultilinear⟩))

private def starContractionTensor (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 2) :
    Tensor0SField (I := I) (M := M) (n := ∞) 2 :=
  (1 / 2 : ℝ) • metricTraceFirstTwoField g
    (metricTraceFirstTwoField g (starContractionInput g o α))

private theorem starContractionTensor_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 2 → TangentSpace I x) :
    starContractionTensor g o α x v =
      (1 / 2 : ℝ) * ∑ j, ∑ i,
        metricVolumeFormAt g o x ![v 0, v 1, b i, b j] * α x ![b i, b j] := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  change (1 / 2 : ℝ) * (metricTraceFirstTwoField g
    (metricTraceFirstTwoField g (starContractionInput g o α))) x v = _
  congr 1
  rw [metricTraceFirstTwoField_apply_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro j _
  rw [metricTraceFirstTwoField_apply_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [starContractionInput, Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  change Bundle.continuousMultilinearMap.productFun _ _ _ = _
  rw [Bundle.continuousMultilinearMap.product_fun_apply]
  congr 1
  · change metricVolumeForm g o x _ = _
    rw [metricVolumeForm_apply]
    congr 1
    funext k
    fin_cases k <;> rfl
  · change α x _ = _
    congr 1
    funext k
    fin_cases k <;> rfl

private theorem det_fin_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det = A 0 0 * (A 1 1 * A 2 2 * A 3 3
        - A 1 1 * A 2 3 * A 3 2
        - A 1 2 * A 2 1 * A 3 3
        + A 1 2 * A 2 3 * A 3 1
        + A 1 3 * A 2 1 * A 3 2
        - A 1 3 * A 2 2 * A 3 1)
     
        - A 0 1 * (A 1 0 * A 2 2 * A 3 3
        - A 1 0 * A 2 3 * A 3 2
        - A 1 2 * A 2 0 * A 3 3
        + A 1 2 * A 2 3 * A 3 0
        + A 1 3 * A 2 0 * A 3 2
        - A 1 3 * A 2 2 * A 3 0)
     
        + A 0 2 * (A 1 0 * A 2 1 * A 3 3
        - A 1 0 * A 2 3 * A 3 1
        - A 1 1 * A 2 0 * A 3 3
        + A 1 1 * A 2 3 * A 3 0
        + A 1 3 * A 2 0 * A 3 1
        - A 1 3 * A 2 1 * A 3 0)
     
        - A 0 3 * (A 1 0 * A 2 1 * A 3 2
        - A 1 0 * A 2 2 * A 3 1
        - A 1 1 * A 2 0 * A 3 2
        + A 1 1 * A 2 2 * A 3 0
        + A 1 2 * A 2 0 * A 3 1
        - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  ring

private theorem volume_contraction_basis
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin 4) ℝ V) (vol : V [⋀^Fin 4]→L[ℝ] ℝ)
    (hvol : vol b = 1) (α : V [⋀^Fin 2]→L[ℝ] ℝ) (k l : Fin 4) :
    (1 / 2 : ℝ) * ∑ j : Fin 4, ∑ i : Fin 4,
      vol ![b k, b l, b i, b j] * α ![b i, b j] =
    let a := twoFormCoordinates α b
    CurvatureCoordinates4.twoFormValue ![a 5, -a 4, a 3, a 2, -a 1, a 0] k l := by
  have hv (i j : Fin 4) :
      vol ![b k, b l, b i, b j] = b.det ![b k, b l, b i, b j] := by
    have h := congrArg (fun A => A ![b k, b l, b i, b j])
      (vol.toAlternatingMap.eq_smul_basis_det b)
    change vol ![b k, b l, b i, b j] = vol b * b.det ![b k, b l, b i, b j] at h
    simpa only [hvol, one_mul] using h
  let a := twoFormCoordinates α b
  have ha (i j : Fin 4) : α ![b i, b j] = CurvatureCoordinates4.twoFormValue a i j :=
    (twoFormValue_twoFormCoordinates α b i j).symm
  change (1 / 2 : ℝ) * ∑ j : Fin 4, ∑ i : Fin 4,
      vol ![b k, b l, b i, b j] * α ![b i, b j] =
    CurvatureCoordinates4.twoFormValue ![a 5, -a 4, a 3, a 2, -a 1, a 0] k l
  simp_rw [hv, ha]
  fin_cases k <;> fin_cases l <;>
    simp [Fin.sum_univ_succ, CurvatureCoordinates4.twoFormValue,
      Module.Basis.det_apply, Module.Basis.toMatrix_apply, Module.Basis.repr_self,
      det_fin_four] <;> ring

private def canonicalStarTwoFormAt (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 2) (x : M) :
    TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  exact exteriorPower.musicalEquiv 2
    (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
      (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm
      ((exteriorPower.musicalEquiv 2).symm (α x)))

private theorem starContractionTensor_eq_canonical
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M) :
    starContractionTensor g o α x =
      (canonicalStarTwoFormAt g o α x).toContinuousMultilinearMap := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  obtain ⟨b, hb, hp⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  have hc : twoFormCoordinates (canonicalStarTwoFormAt g o α x) b =
      let a := twoFormCoordinates (α x) b
      ![a 5, -a 4, a 3, a 2, -a 1, a 0] := by
    have h := metric_hodgeStar_twoFormCoordinates g o x b hb hp
      ((exteriorPower.musicalEquiv 2).symm (α x))
    simpa only [canonicalStarTwoFormAt, ContinuousLinearEquiv.apply_symm_apply] using h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => b)
  intro v
  change starContractionTensor g o α x (fun i => b (v i)) =
    canonicalStarTwoFormAt g o α x (fun i => b (v i))
  have hv : (fun i => b (v i)) = ![b (v 0), b (v 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, starContractionTensor_apply_orthonormal g o α x b hb]
  change (1 / 2 : ℝ) * ∑ j : Fin 4, ∑ i : Fin 4,
    metricVolumeFormAt g o x ![b (v 0), b (v 1), b i, b j] * α x ![b i, b j] = _
  rw [volume_contraction_basis b _ (metricVolumeFormAt_apply_basis g o x b hb hp)]
  rw [← twoFormValue_twoFormCoordinates (canonicalStarTwoFormAt g o α x) b, hc]

/-- The canonical Hodge star sends smooth two-forms to smooth two-forms on an
oriented Riemannian four-manifold. Smoothness is derived from the metric and
volume form by normalized tensor contraction. -/
private def smoothStarTwoForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 2) :
    DifferentialForm I M 2 :=
  ⟨canonicalStarTwoFormAt g o α, by
    have he : canonicalStarTwoFormAt g o α =
        fun x => ContinuousMultilinearMap.normalizedAlternatizationCLM
          (starContractionTensor g o α x) := by
      funext x
      rw [starContractionTensor_eq_canonical,
        ContinuousMultilinearMap.normalizedAlternatizationCLM_apply_toContinuousMultilinearMap]
    rw [he]
    exact (starContractionTensor g o α).contMDiff.multilinear_bundle_alternatization⟩

/-- The smooth operator agrees fiberwise with Mathlib's Hodge star for the
specified metric and orientation, under the canonical musical equivalence. -/
private theorem smoothStarTwoForm_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M) :
    letI : NormedAddCommGroup (TangentSpace I x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    smoothStarTwoForm g o α x = exteriorPower.musicalEquiv 2
      (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
        (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm
        ((exteriorPower.musicalEquiv 2).symm (α x))) := rfl

private theorem smoothStarTwoForm_add
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β : DifferentialForm I M 2) :
    smoothStarTwoForm g o (α + β) = smoothStarTwoForm g o α + smoothStarTwoForm g o β := by
  apply ContMDiffSection.ext
  intro x
  simp only [smoothStarTwoForm_apply, ContMDiffSection.coe_add, Pi.add_apply, map_add]

private theorem smoothStarTwoForm_smul
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (c : ℝ) (α : DifferentialForm I M 2) :
    smoothStarTwoForm g o (c • α) = c • smoothStarTwoForm g o α := by
  apply ContMDiffSection.ext
  intro x
  simp only [smoothStarTwoForm_apply, ContMDiffSection.coe_smul, Pi.smul_apply, map_smul]

private theorem smoothStarTwoForm_apply_twice
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    smoothStarTwoForm g o (smoothStarTwoForm g o α) = α := by
  apply ContMDiffSection.ext
  intro x
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  rw [smoothStarTwoForm_apply, smoothStarTwoForm_apply,
    ContinuousLinearEquiv.symm_apply_apply, metric_hodgeStar_apply_twice,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The canonical Hodge star as a linear equivalence of smooth two-forms on an
oriented Riemannian four-manifold. Smoothness is derived from the given metric
and orientation, using one half of the double metric contraction with volume. -/
def metricHodgeStarTwoForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    DifferentialForm I M 2 ≃ₗ[ℝ] DifferentialForm I M 2 where
  toFun := smoothStarTwoForm g o
  invFun := smoothStarTwoForm g o
  left_inv := smoothStarTwoForm_apply_twice g o
  right_inv := smoothStarTwoForm_apply_twice g o
  map_add' := smoothStarTwoForm_add g o
  map_smul' := smoothStarTwoForm_smul g o

/-- Fiberwise agreement with Mathlib's Hodge star for the specified metric and
orientation under the canonical musical equivalence. -/
theorem metricHodgeStarTwoForm_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M) :
    letI : NormedAddCommGroup (TangentSpace I x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    metricHodgeStarTwoForm g o α x = exteriorPower.musicalEquiv 2
      (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
        (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm
        ((exteriorPower.musicalEquiv 2).symm (α x))) := rfl

@[simp] theorem metricHodgeStarTwoForm_apply_twice
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    metricHodgeStarTwoForm g o (metricHodgeStarTwoForm g o α) = α :=
  smoothStarTwoForm_apply_twice g o α

/-- Evaluation by the exterior-normalized contraction with oriented metric
volume, valid in every basis orthonormal for the actual metric. -/
theorem metricHodgeStarTwoForm_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 2 → TangentSpace I x) :
    metricHodgeStarTwoForm g o α x v =
      (1 / 2 : ℝ) * ∑ j, ∑ i,
        metricVolumeFormAt g o x ![v 0, v 1, b i, b j] * α x ![b i, b j] := by
  have h := congrArg (fun A => A v) (starContractionTensor_eq_canonical g o α x)
  change starContractionTensor g o α x v = metricHodgeStarTwoForm g o α x v at h
  exact h.symm.trans (starContractionTensor_apply_orthonormal g o α x b hb v)

/-- The actual smooth star has the complementary-pair matrix in every positive
orthonormal frame, with pair order `01, 02, 03, 12, 13, 23`. -/
theorem metricHodgeStarTwoForm_twoFormCoordinates
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hp : b.orientation = o.orientation x) :
    twoFormCoordinates (metricHodgeStarTwoForm g o α x) b =
      let a := twoFormCoordinates (α x) b
      ![a 5, -a 4, a 3, a 2, -a 1, a 0] := by
  funext p
  change metricHodgeStarTwoForm g o α x
    ![b (CurvatureCoordinates4.pairLeft p), b (CurvatureCoordinates4.pairRight p)] = _
  rw [metricHodgeStarTwoForm_apply_orthonormal g o α x b hb]
  exact (volume_contraction_basis b _ (metricVolumeFormAt_apply_basis g o x b hb hp)
    (α x) (CurvatureCoordinates4.pairLeft p) (CurvatureCoordinates4.pairRight p)).trans
      (CurvatureCoordinates4.twoFormValue_pair _ p)

end IndexTheory

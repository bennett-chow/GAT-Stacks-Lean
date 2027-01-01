import IndexTheory.Algebra.TwoFormHodgeStar
import IndexTheory.Integration.MetricVolumeForm
import DifferentialGeometry.Geometry.Metric.MetricFiberData.Topology
import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData

/-! # Hodge star for the actual oriented tangent metric -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff RealInnerProductSpace

private theorem basis_topVector_eq_ιMulti {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) :
    b.topVector = exteriorPower.ιMulti ℝ (Module.finrank ℝ V) b := by
  classical
  rw [Module.Basis.topVector, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  apply congrArg (exteriorPower.ιMulti ℝ (Module.finrank ℝ V))
  funext i
  let s : Set.powersetCard (Fin (Module.finrank ℝ V)) (Module.finrank ℝ V) :=
    ⟨Finset.univ, by simp⟩
  have he : (fun j => Set.powersetCard.ofFinEmbEquiv.symm s j) = id := by
    symm
    apply Finset.orderEmbOfFin_unique s.prop
    · intro j
      simp [s]
    · exact strictMono_id
  exact congrArg b (congrFun he i)

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem metricVolumeLinear_bijective
    (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (Module.finrank ℝ E)) (x : M) :
    Function.Bijective (exteriorPower.alternatingMapLinearEquiv
      (metricVolumeFormAt g o x).toAlternatingMap) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Fact (Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E) := ⟨rfl⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hne : exteriorPower.alternatingMapLinearEquiv
      (metricVolumeFormAt g o x).toAlternatingMap ≠ 0 := by
    intro h
    have hz := congrArg (fun L => L (exteriorPower.ιMulti ℝ (Module.finrank ℝ E) b)) h
    have hz' := (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti
      (metricVolumeFormAt g o x).toAlternatingMap b).symm.trans hz
    have hv := (o.orientation x).abs_volumeForm_apply_of_orthonormal b
    change |metricVolumeFormAt g o x b| = 1 at hv
    change metricVolumeFormAt g o x b = 0 at hz'
    rw [hz', abs_zero] at hv
    exact zero_ne_one hv
  have hs := surjective_of_nonzero_of_finrank_eq_one (Module.finrank_self ℝ) hne
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [exteriorPower.finrank_eq, Module.finrank_self]
    exact Nat.choose_self _)).mpr hs, hs⟩

/-- The top-exterior equivalence induced by the canonical metric volume form.
Its degree is the actual tangent dimension; no basis choice is an input. -/
def metricExteriorVolume {n : ℕ} (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) (x : M) :
    (⋀[ℝ]^(Module.finrank ℝ (TangentSpace I x)) (TangentSpace I x)) ≃ₗ[ℝ] ℝ := by
  have hn := o.dimension_eq
  subst n
  exact LinearEquiv.ofBijective
    (exteriorPower.alternatingMapLinearEquiv (metricVolumeFormAt g o x).toAlternatingMap)
    (metricVolumeLinear_bijective g o x)

/-- The exterior-volume equivalence evaluates the already constructed geometric
volume form on every decomposable top multivector. -/
theorem metricExteriorVolume_ιMulti
    (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (Module.finrank ℝ E)) (x : M)
    (v : Fin (Module.finrank ℝ E) → TangentSpace I x) :
    metricExteriorVolume g o x (exteriorPower.ιMulti ℝ (Module.finrank ℝ E) v) =
      metricVolumeFormAt g o x v := by
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

/-- Normalization holds in every positive orthonormal basis for the actual metric. -/
theorem metricExteriorVolume_topVector {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) :
    metricExteriorVolume g o x b.topVector = 1 := by
  have hn := o.dimension_eq
  subst n
  exact (congrArg (metricExteriorVolume g o x) (basis_topVector_eq_ιMulti b)).trans
    ((metricExteriorVolume_ιMulti g o x b).trans
      (metricVolumeFormAt_apply_basis g o x b hON hpos))


private theorem tangentFlatLinear_bijective
    (g : SmoothRiemannianMetric I M) (x : M) :
    Function.Bijective (tangentFlatLinear g x) := (tangentFlatEquiv g x).bijective

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The canonical star of the specified metric and orientation is an involution
on tangent two-vectors in dimension four. -/
theorem metric_hodgeStar_apply_twice
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (u : ⋀[ℝ]^2 (TangentSpace I x)) :
    exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
      (tangentFlatLinear_bijective g x) (metricExteriorVolume g o x) o.dimension_eq.symm
      (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
        (tangentFlatLinear_bijective g x) (metricExteriorVolume g o x) o.dimension_eq.symm u) = u := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hON)
  exact hodgeStar_apply_twice_of_volume_basis ob (metricExteriorVolume g o x)
    (by simpa only [ob, Module.Basis.toBasis_toOrthonormalBasis] using
      metricExteriorVolume_topVector g o x b hON hpos) u

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The pointwise Hodge trace is zero for every oriented Riemannian four-manifold. -/
theorem metric_hodgeStar_trace_eq_zero
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M) :
    LinearMap.trace ℝ (⋀[ℝ]^2 (TangentSpace I x))
      (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
        (tangentFlatLinear_bijective g x) (metricExteriorVolume g o x)
        o.dimension_eq.symm).toLinearMap = 0 := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hON)
  exact hodgeStar_trace_eq_zero_of_volume_basis ob (metricExteriorVolume g o x)
    (by simpa only [ob, Module.Basis.toBasis_toOrthonormalBasis] using
      metricExteriorVolume_topVector g o x b hON hpos)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- Hodge star is an isometry for the exterior norm induced by the actual metric.
The metric's norm and inner-product instances are explicit in the statement. -/
theorem metric_hodgeStar_isometry
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M) :
    letI : NormedAddCommGroup (TangentSpace I x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    Isometry (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
      (tangentFlatLinear_bijective g x) (metricExteriorVolume g o x) o.dimension_eq.symm) := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hON)
  exact hodgeStar_isometry_of_volume_basis ob (metricExteriorVolume g o x)
    (by simpa only [ob, Module.Basis.toBasis_toOrthonormalBasis] using
      metricExteriorVolume_topVector g o x b hON hpos)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- In every positive basis orthonormal for `g`, the canonical star has the
complementary-pair matrix in the order `01, 02, 03, 12, 13, 23`. -/
theorem metric_hodgeStar_twoFormCoordinates
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) (u : ⋀[ℝ]^2 (TangentSpace I x)) :
    letI : NormedAddCommGroup (TangentSpace I x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    twoFormCoordinates (exteriorPower.musicalEquiv 2
      (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
        (tangentFlatLinear_bijective g x) (metricExteriorVolume g o x) o.dimension_eq.symm u)) b =
      let a := twoFormCoordinates (exteriorPower.musicalEquiv 2 u) b
      ![a 5, -a 4, a 3, a 2, -a 1, a 0] := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hON)
  have hB : innerₗ (TangentSpace I x) = tangentFlatLinear g x := by
    ext a c
    rfl
  simpa only [hB, ob, Module.Basis.coe_toOrthonormalBasis] using
    hodgeStar_twoFormCoordinates ob (metricExteriorVolume g o x)
    (by simpa only [ob, Module.Basis.toBasis_toOrthonormalBasis] using
      metricExteriorVolume_topVector g o x b hON hpos) u

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The intrinsic defining wedge identity uses the actual metric volume form and
exterior-power inner product. There is no frame or normalization premise. -/
theorem metric_wedge_musical_hodgeStar_eq_inner_smul_volume
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (u v : ⋀[ℝ]^2 (TangentSpace I x)) :
    letI : NormedAddCommGroup (TangentSpace I x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    ContinuousAlternatingMap.wedgeProduct (exteriorPower.musicalEquiv 2 u)
      (exteriorPower.musicalEquiv 2
        (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
          (tangentFlatLinear_bijective g x) (metricExteriorVolume g o x) o.dimension_eq.symm v))
      (ContinuousLinearMap.mul ℝ ℝ) = ⟪u, v⟫ • metricVolumeFormAt g o x := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  let ob := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hON)
  have hvol := metricExteriorVolume_topVector g o x b hON hpos
  have hw := wedge_musical_hodgeStar_eq_inner ob (metricExteriorVolume g o x)
    (by simpa only [ob, Module.Basis.toBasis_toOrthonormalBasis] using hvol) u v
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply sub_eq_zero.mp
  apply (AlternatingMap.map_basis_eq_zero_iff b _).mp
  change ContinuousAlternatingMap.wedgeProduct (exteriorPower.musicalEquiv 2 u)
      (exteriorPower.musicalEquiv 2
        (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
          (tangentFlatLinear_bijective g x) (metricExteriorVolume g o x) o.dimension_eq.symm v))
      (ContinuousLinearMap.mul ℝ ℝ) b - ⟪u, v⟫ * metricVolumeFormAt g o x b = 0
  rw [metricVolumeFormAt_apply_basis g o x b hON hpos, mul_one, sub_eq_zero]
  have hB : innerₗ (TangentSpace I x) = tangentFlatLinear g x := by
    ext a c
    rfl
  simpa only [hB, ob, Module.Basis.coe_toOrthonormalBasis] using hw

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The Hodge involution is symmetric for the actual metric on two-vectors. -/
theorem metric_hodgeStar_isSymmetric
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M) :
    letI : NormedAddCommGroup (TangentSpace I x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
      (tangentFlatLinear_bijective g x) (metricExteriorVolume g o x)
      o.dimension_eq.symm).toLinearMap.IsSymmetric := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let S := exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
    (tangentFlatLinear_bijective g x) (metricExteriorVolume g o x) o.dimension_eq.symm
  let F : (⋀[ℝ]^2 (TangentSpace I x)) ≃ₗᵢ[ℝ] (⋀[ℝ]^2 (TangentSpace I x)) :=
    ⟨S, fun u => by
      simpa only [map_zero, dist_zero_right] using
        (metric_hodgeStar_isometry g o x).dist_eq u 0⟩
  intro u v
  change ⟪S u, v⟫ = ⟪u, S v⟫
  have h := F.inner_map_map u (S v)
  change ⟪S u, S (S v)⟫ = ⟪u, S v⟫ at h
  rw [metric_hodgeStar_apply_twice g o x v] at h
  exact h

end IndexTheory

end

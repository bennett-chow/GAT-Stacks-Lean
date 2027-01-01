import IndexTheory.Geometry.OddSignatureOperator3

/-! # Pointwise metric Hodge-star identities in every finite dimension

The general exterior-power identities are reused. Normalization uses an arbitrary
orthonormal basis and the absolute volume value, so dimension zero and either
orientation are included. This extends the existing positive-dimension adapters.
-/
noncomputable section
set_option autoImplicit false
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff RealInnerProductSpace
namespace IndexTheory

private theorem topVector_eq_tuple {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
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

private theorem inner_bijective {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : Function.Bijective (innerₗ V) := by
  have hi : Function.Injective (innerₗ V) := by
    intro x y h
    apply ext_inner_right ℝ
    intro z
    exact congrArg (fun f : V →ₗ[ℝ] ℝ => f z) h
  exact (LinearMap.IsPerfPair.of_injective hi (by simpa using hi)).bijective_left

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The metric exterior volume has unit absolute value on any orthonormal top
vector, including dimension zero and negatively oriented bases. -/
theorem norm_metricExteriorVolume_topVector {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M) :
    letI : NormedAddCommGroup (TangentSpace I x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    ∀ b : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x),
      ‖metricExteriorVolume g o x b.toBasis.topVector‖ = 1 := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  intro b
  have hn := o.dimension_eq
  subst n
  rw [topVector_eq_tuple]
  erw [metricExteriorVolume_ιMulti]
  rw [Real.norm_eq_abs]
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Fact (Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E) := ⟨rfl⟩
  change |(o.orientation x).volumeForm b| = 1
  exact (o.orientation x).abs_volumeForm_apply_of_orthonormal b

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual pointwise Hodge star squares to the usual degree sign, in every
finite dimension including zero. Both degree transports are explicit. -/
theorem metricHodgeStarAt_sq {n k l : ℕ} (hkl : k + l = n) (hlk : l + k = n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M)
    (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricHodgeStarAt hlk g o x (metricHodgeStarAt hkl g o x α) = ((-1 : ℝ) ^ (k * l)) • α := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hvol := norm_metricExteriorVolume_topVector g o x b
  change exteriorPower.musicalEquiv k
    (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) inner_bijective
      (metricExteriorVolume g o x) (hlk.trans o.dimension_eq.symm)
      ((exteriorPower.musicalEquiv l).symm (exteriorPower.musicalEquiv l
        (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) inner_bijective
          (metricExteriorVolume g o x) (hkl.trans o.dimension_eq.symm)
          ((exteriorPower.musicalEquiv k).symm α))))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,
    hodgeStar_hodgeStar inner_bijective b (metricExteriorVolume g o x) hvol,
    map_smul, ContinuousLinearEquiv.apply_symm_apply]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- Pointwise metric star preserves the established exterior inner product in
every finite dimension, including the zero-dimensional endpoint. -/
theorem metricHodgeStarAt_inner {n k l : ℕ} (hkl : k + l = n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M)
    (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (metricHodgeStarAt hkl g o x α) (metricHodgeStarAt hkl g o x β) =
      metricExteriorInnerAt g x α β := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hn : ‖(metricExteriorVolume g o x).toLinearMap.toContinuousLinearMap‖ = 1 := by
    rw [exteriorPower.norm_volume_eq_norm_apply_topVector b (metricExteriorVolume g o x).toLinearMap]
    exact norm_metricExteriorVolume_topVector g o x b
  have h := exteriorPower.hodgeStar_inner_map (k := k) (l := l)
    (metricExteriorVolume g o x) (hkl.trans o.dimension_eq.symm)
    ((exteriorPower.musicalEquiv k).symm α) ((exteriorPower.musicalEquiv k).symm β)
  rw [hn, one_pow, one_mul] at h
  unfold metricExteriorInnerAt
  change ⟪(exteriorPower.musicalEquiv l).symm (exteriorPower.musicalEquiv l
      (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) inner_bijective
        (metricExteriorVolume g o x) (hkl.trans o.dimension_eq.symm)
        ((exteriorPower.musicalEquiv k).symm α))),
    (exteriorPower.musicalEquiv l).symm (exteriorPower.musicalEquiv l
      (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) inner_bijective
        (metricExteriorVolume g o x) (hkl.trans o.dimension_eq.symm)
        ((exteriorPower.musicalEquiv k).symm β)))⟫ = _
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact h

end IndexTheory

import Continuation.DiracOriginalIntegral.OrientationLaws
import TauCeti.Geometry.Manifold.Orientation.Basic

/-! Original tangent-chart orientations and the intrinsic integration orientation. -/
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.ManifoldOrientation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- The original locally constant tangent-chart orientations form the original
continuous tangent-bundle orientation. -/
def toVectorBundleOrientation (o : ManifoldOrientation I M n) :
    TauCeti.VectorBundleOrientation E (TangentSpace I : M → Type _) (Fin n) where
  toFun := o.orientation
  eventually_mapOrientation_eq' x := by
    have hx := mem_baseSet_trivializationAt E (TangentSpace I) x
    obtain ⟨U, hU, hxU, hUt, ho⟩ := o.locally_constant x x hx
    filter_upwards [hU.mem_nhds hxU] with y hy
    intro hy'
    exact ho y hy

@[simp]
theorem toVectorBundleOrientation_apply (o : ManifoldOrientation I M n) (x : M) :
    o.toVectorBundleOrientation x = o.orientation x := rfl

private def fromOrientation (o : TauCeti.Manifold.Orientation I M (Fin n)) :
    ManifoldOrientation I M n where
  dimension_eq := by simpa only [Fintype.card_fin] using o.card_eq.symm
  orientation := o.orientationAt
  locally_constant p x hx := by
    let t := trivializationAt E (TangentSpace I) p
    have he := o.toVectorBundleOrientation.eventually_mapOrientation_eq o.card_eq t hx
    let S : Set M := {y | y ∈ t.baseSet ∧ ∀ hy : y ∈ t.baseSet,
      t.mapOrientation (Fin n) hy (o.orientationAt y) =
        t.mapOrientation (Fin n) hx (o.orientationAt x)}
    have hS : S ∈ 𝓝 x := by
      filter_upwards [t.open_baseSet.mem_nhds hx, he] with y hy hcy
      exact ⟨hy, hcy⟩
    obtain ⟨U, hUS, hUopen, hxU⟩ := mem_nhds_iff.mp hS
    exact ⟨U, hUopen, hxU, fun y hy => (hUS hy).1,
      fun y hy => (hUS hy).2 ((hUS hy).1)⟩

/-- The original chart-local and intrinsic manifold orientations are equivalent,
preserving every tangent-space orientation, also in dimension zero. -/
def equivOrientation :
    ManifoldOrientation I M n ≃ TauCeti.Manifold.Orientation I M (Fin n) where
  toFun o := TauCeti.Manifold.Orientation.ofVectorBundleOrientation
    (Module.finBasisOfFinrankEq ℝ E o.dimension_eq).orientation
    (by simpa only [Fintype.card_fin] using o.dimension_eq.symm)
    o.toVectorBundleOrientation
  invFun := fromOrientation
  left_inv o := by
    apply ManifoldOrientation.ext
    intro x
    exact TauCeti.Manifold.Orientation.orientationAt_ofVectorBundleOrientation _ _ _ x
  right_inv o := by
    apply TauCeti.Manifold.Orientation.ext
    intro x
    exact TauCeti.Manifold.Orientation.orientationAt_ofVectorBundleOrientation _ _ _ x

@[simp]
theorem equivOrientation_apply_orientationAt (o : ManifoldOrientation I M n) (x : M) :
    (equivOrientation o).orientationAt x = o.orientation x :=
  TauCeti.Manifold.Orientation.orientationAt_ofVectorBundleOrientation _ _ _ x

@[simp]
theorem equivOrientation_symm_apply_orientation
    (o : TauCeti.Manifold.Orientation I M (Fin n)) (x : M) :
    (equivOrientation.symm o).orientation x = o.orientationAt x := rfl

@[simp]
theorem equivOrientation_apply_toVectorBundleOrientation (o : ManifoldOrientation I M n) :
    (equivOrientation o).toVectorBundleOrientation = o.toVectorBundleOrientation := by
  ext x
  exact equivOrientation_apply_orientationAt o x

@[simp]
theorem equivOrientation_opposite (o : ManifoldOrientation I M n) :
    equivOrientation o.opposite = -equivOrientation o := by
  ext x
  simp only [equivOrientation_apply_orientationAt, opposite_orientation,
    TauCeti.Manifold.Orientation.orientationAt_neg]

@[simp]
theorem equivOrientation_symm_neg (o : TauCeti.Manifold.Orientation I M (Fin n)) :
    equivOrientation.symm (-o) = (equivOrientation.symm o).opposite := by
  apply ManifoldOrientation.ext
  intro x
  simp only [equivOrientation_symm_apply_orientation, opposite_orientation,
    TauCeti.Manifold.Orientation.orientationAt_neg]

end DifferentialGeometry.ManifoldOrientation

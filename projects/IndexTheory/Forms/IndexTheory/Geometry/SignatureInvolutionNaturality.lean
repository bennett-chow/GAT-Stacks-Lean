import IndexTheory.Hodge.CollarGluingMinus

/-! # Pointwise naturality of the signature involution -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [BoundarylessManifold IN N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [BoundarylessManifold IM M]
  {gN : SmoothRiemannianMetric IN N} {gM : SmoothRiemannianMetric IM M}
  {oN : ManifoldOrientation IN N 4} {oM : ManifoldOrientation IM M 4}
  {φ : N → M} {L : ∀ q : N, TangentSpace IN q ≃L[ℝ] TangentSpace IM (φ q)}

/-- The signature involution commutes pointwise with pullback by an oriented tangent isometry. -/
theorem mapPullAt_tau {q : N}
    (hiso : ∀ v w, gM.inner (φ q) (L q v) (L q w) = gN.inner q v w)
    (hor : Orientation.map (Fin 4) (L q).toLinearEquiv (oN.orientation q) = oM.orientation (φ q))
    {w : DifferentialForm IN N 0 × DifferentialForm IN N 1 × DifferentialForm IN N 2 ×
      DifferentialForm IN N 3 × DifferentialForm IN N 4}
    {α : DifferentialForm IM M 0 × DifferentialForm IM M 1 × DifferentialForm IM M 2 ×
      DifferentialForm IM M 3 × DifferentialForm IM M 4}
    (h1 : MapPullAt φ L w.1 α.1 q ∧ MapPullAt φ L w.2.1 α.2.1 q ∧
      MapPullAt φ L w.2.2.1 α.2.2.1 q ∧ MapPullAt φ L w.2.2.2.1 α.2.2.2.1 q ∧
      MapPullAt φ L w.2.2.2.2 α.2.2.2.2 q) :
    let Tw := (signatureComplex4 gN oN).tau w
    let Ta := (signatureComplex4 gM oM).tau α
    MapPullAt φ L Tw.1 Ta.1 q ∧ MapPullAt φ L Tw.2.1 Ta.2.1 q ∧
      MapPullAt φ L Tw.2.2.1 Ta.2.2.1 q ∧ MapPullAt φ L Tw.2.2.2.1 Ta.2.2.2.1 q ∧
      MapPullAt φ L Tw.2.2.2.2 Ta.2.2.2.2 q := by
  exact ⟨(h1.2.2.2.2.star4 hiso hor).neg, h1.2.2.2.1.star3 hiso hor,
    h1.2.2.1.star2 hiso hor, (h1.2.1.star1 hiso hor).neg, (h1.1.star0 hiso hor).neg⟩

/-- Positive signature chirality transfers pointwise under an oriented tangent isometry. -/
theorem plus_apply_of_mapPullAt {q : N}
    (hiso : ∀ v w, gM.inner (φ q) (L q v) (L q w) = gN.inner q v w)
    (hor : Orientation.map (Fin 4) (L q).toLinearEquiv (oN.orientation q) = oM.orientation (φ q))
    {w : DifferentialForm IN N 0 × DifferentialForm IN N 1 × DifferentialForm IN N 2 ×
      DifferentialForm IN N 3 × DifferentialForm IN N 4}
    {α : DifferentialForm IM M 0 × DifferentialForm IM M 1 × DifferentialForm IM M 2 ×
      DifferentialForm IM M 3 × DifferentialForm IM M 4}
    (h1 : MapPullAt φ L w.1 α.1 q ∧ MapPullAt φ L w.2.1 α.2.1 q ∧
      MapPullAt φ L w.2.2.1 α.2.2.1 q ∧ MapPullAt φ L w.2.2.2.1 α.2.2.2.1 q ∧
      MapPullAt φ L w.2.2.2.2 α.2.2.2.2 q)
    (hα : α ∈ (signatureComplex4 gM oM).plus) :
    let T := (signatureComplex4 gN oN).tau w
    T.1 q = w.1 q ∧ T.2.1 q = w.2.1 q ∧ T.2.2.1 q = w.2.2.1 q ∧
      T.2.2.2.1 q = w.2.2.2.1 q ∧ T.2.2.2.2 q = w.2.2.2.2 q := by
  have ht := mapPullAt_tau hiso hor h1
  dsimp only at ht ⊢
  rw [(signatureComplex4 gM oM).mem_plus.mp hα] at ht
  exact ⟨ht.1.unique h1.1, ht.2.1.unique h1.2.1, ht.2.2.1.unique h1.2.2.1,
    ht.2.2.2.1.unique h1.2.2.2.1, ht.2.2.2.2.unique h1.2.2.2.2⟩

end IndexTheory

end

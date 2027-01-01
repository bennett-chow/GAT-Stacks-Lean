import IndexTheory.Geometry.UnitSphereBundleOrientedFrames

/-!
# Smooth special-orthogonal frame transitions

Use the existing `Basis.toMatrix` for changes of frame. Positive metric
orthonormal frames yield values in `Matrix.specialOrthogonalGroup`; the
standard basis-change multiplication and inverse laws remain canonical.
-/

open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff

noncomputable section

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The transition convention is `c_j = ∑ᵢ b_i Aᵢⱼ`, so its entries are
the metric inner products of old and new frame vectors. -/
theorem metricOrthonormalBasis_toMatrix_apply {n : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (b c : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (i j : Fin n) :
    b.toMatrix c i j = g.inner x (b i) (c j) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let B := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  change (b.repr (c j)) i = inner ℝ (b i) (c j)
  have h := B.repr_apply_apply (c j) i
  rw [← B.coe_toBasis_repr_apply] at h
  simpa only [Module.Basis.toMatrix_apply, B, Module.Basis.toBasis_toOrthonormalBasis,
    Module.Basis.coe_toOrthonormalBasis] using h

/-- The coefficients of any smooth frame in a smooth metric-orthonormal
frame vary smoothly on their common domain. -/
theorem contMDiffOn_metricOrthonormalFrame_toMatrix {n : ℕ}
    (g : SmoothRiemannianMetric I M)
    (b c : (x : M) → Module.Basis (Fin n) ℝ (TangentSpace I x)) (U : Set M)
    (hb : ∀ i, ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, b x i⟩ : TangentBundle I M)) U)
    (hc : ∀ i, ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, c x i⟩ : TangentBundle I M)) U)
    (hON : ∀ x ∈ U, ∀ i j, g.inner x (b x i) (b x j) = if i = j then 1 else 0) :
    ContMDiffOn I 𝓘(ℝ, Fin n → Fin n → ℝ) ∞
      (fun x i j => (b x).toMatrix (c x) i j) U := by
  apply contMDiffOn_pi_space.mpr
  intro i
  apply contMDiffOn_pi_space.mpr
  intro j
  have ht : ContMDiffOn I (I.prod 𝓘(ℝ)) ∞
      (fun x => TotalSpace.mk' ℝ (E := fun _ : M => ℝ) x
        (g.inner x (b x i) (c x j))) U :=
    ContMDiffOn.clm_bundle_apply₂ (E₁ := TangentSpace I) (E₂ := TangentSpace I)
      (E₃ := fun _ : M => ℝ) (b := id) (ψ := fun x => g.inner x)
      (v := fun x => b x i) (w := fun x => c x j)
      g.contMDiff.contMDiffOn (hb i) (hc j)
  have hi : ContMDiffOn I 𝓘(ℝ) ∞ (fun x => g.inner x (b x i) (c x j)) U :=
    fun x hx => (contMDiffWithinAt_totalSpace.mp (ht x hx)).2
  apply hi.congr
  intro x hx
  exact metricOrthonormalBasis_toMatrix_apply g x (b x) (c x) (hON x hx) i j

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual change-of-basis matrix of two positive orthonormal bases is
special orthogonal. In dimension four this is the required SO(4) value law. -/
theorem metricOrthonormalBasis_toMatrix_mem_specialOrthogonalGroup
    [FiniteDimensional ℝ E] {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M)
    (b c : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, g.inner x (c i) (c j) = if i = j then 1 else 0)
    (hbo : b.orientation = o.orientation x) (hco : c.orientation = o.orientation x) :
    b.toMatrix c ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let B := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  let C := c.toOrthonormalBasis (orthonormal_iff_ite.mpr hc)
  apply Matrix.mem_specialOrthogonalGroup_iff.mpr
  constructor
  · simpa only [B, C, Module.Basis.toBasis_toOrthonormalBasis,
      Module.Basis.coe_toOrthonormalBasis] using B.toMatrix_orthonormalBasis_mem_orthogonal C
  · change b.det c = 1
    have hor : B.toBasis.orientation = C.toBasis.orientation := by
      simpa only [B, C, Module.Basis.toBasis_toOrthonormalBasis] using hbo.trans hco.symm
    simpa only [B, C, Module.Basis.toBasis_toOrthonormalBasis,
      Module.Basis.coe_toOrthonormalBasis] using
        B.det_to_matrix_orthonormalBasis_of_same_orientation C hor

end IndexTheory

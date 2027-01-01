import IndexTheory.Algebra.OrthonormalBasisUnit
import IndexTheory.Integration.MetricVolumeForm

/-! # Positive metric frames beginning at a specified unit tangent vector -/
noncomputable section
open Bundle Manifold Module DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- A positive metric orthonormal frame can be chosen with any specified unit
first vector, in every dimension at least two. -/
theorem exists_pos_metricOrthonormalBasis_first_eq {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n+2))
    (x : M) (u : TangentSpace I x) (hu : g.inner x u u = 1) :
    ∃ b : Basis (Fin (n+2)) ℝ (TangentSpace I x),
      (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) ∧
      b.orientation = o.orientation x ∧ b 0 = u := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hi (v w : TangentSpace I x) : inner ℝ v w = g.inner x v w := rfl
  have hn : ‖u‖ = 1 := by
    have h := real_inner_self_eq_norm_sq u
    rw [hi,hu] at h
    nlinarith [norm_nonneg u]
  obtain ⟨b,hbo,hb0⟩ := (o.orientation x).exists_orthonormalBasis_first_eq o.dimension_eq u hn
  exact ⟨b.toBasis,fun i j => (hi (b i) (b j)).symm.trans (b.inner_eq_ite i j),hbo,hb0⟩

end IndexTheory

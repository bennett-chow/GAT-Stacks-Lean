import Continuation.SignatureTensorMetrics.All
import Continuation.SignatureMetricHodge.All

/-! Original metric maps, all-degree contractions and nonzero exterior-normalization consumers. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle IndexTheory
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)

example (A : Tensor0SSpace s I x) : (flat0S g x s).symm (flat0S g x s A) = A :=
  (flat0S g x s).symm_apply_apply A

example (f : Module.Dual ℝ (Tensor0SSpace s I x)) :
    flat0S g x s ((flat0S g x s).symm f) = f := (flat0S g x s).apply_symm_apply f

private def metricTopologyEquiv : Tensor0SSpace s I x ≃ Tensor0SSpace s I x :=
  @Homeomorph.toEquiv _ _
    (@InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor0SSpace s I x) _ _ _
      (tensor0SMetricData g x s).toCore).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    (tensor0SSpaceTopologicalSpace s x) (tensor0SFiberNormHomeomorph g x s)

example (A : Tensor0SSpace s I x) :
    (metricTopologyEquiv g x s).symm
      ((metricTopologyEquiv g x s) A) = A :=
  (metricTopologyEquiv g x s).symm_apply_apply A

example (A : Tensor0SSpace s I x) :
    (metricTopologyEquiv g x s)
      ((metricTopologyEquiv g x s).symm A) = A :=
  (metricTopologyEquiv g x s).apply_symm_apply A

example (A : Tensor0SSpace s I x) : tensor0SFiberNorm g x s A ^ 2 = normSq0S g x s A :=
  tensor0SFiberNorm_sq_eq_normSq0S g x s A

example (a : TangentSpace I x [⋀^Fin s]→L[ℝ] ℝ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    normSq0S g x s a.toContinuousMultilinearMap =
      (s.factorial : ℝ) * ‖(exteriorPower.musicalEquiv s).symm a‖ ^ 2 :=
  normSq0S_alternating_eq_factorial_mul_norm_sq g x s a

example :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (inferInstance : NormedAddCommGroup (TangentSpace I x)) =
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology :=
  (tangentMetricData_normedAddCommGroup_eq g x).symm
end General

section Four
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M]
  [IsManifold 𝓘(ℝ, E₄) ∞ M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E₄) M) (x : M)
  (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E₄) x))
  (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)

example :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E₄) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let a : TangentSpace 𝓘(ℝ, E₄) x [⋀^Fin 2]→L[ℝ] ℝ := twoFormOfCoordinates b ![1, 0, 0, 0, 0, 1]
    inner0S g x 2 a.toContinuousMultilinearMap a.toContinuousMultilinearMap = 4 := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E₄) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hon : Orthonormal ℝ b := orthonormal_iff_ite.mpr hb
  let e := b.toOrthonormalBasis hon
  let a := twoFormOfCoordinates b ![1, 0, 0, 0, 0, 1]
  have hi : ⟪(exteriorPower.musicalEquiv 2).symm a,
      (exteriorPower.musicalEquiv 2).symm a⟫ = 2 := by
    rw [← twoFormCoordinates_inner e]
    simp only [a, e, Module.Basis.coe_toOrthonormalBasis, twoFormCoordinates_ofCoordinates]
    norm_num [Fin.sum_univ_succ]
  exact (inner0S_two_alternating_eq_two_mul_inner g x a a).trans (by rw [hi]; norm_num)
end Four

section Zero
local notation "E₀" => EuclideanSpace ℝ (Fin 0)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₀ M] [IsManifold 𝓘(ℝ, E₀) ∞ M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E₀) M) (x : M)

example (a : TangentSpace 𝓘(ℝ, E₀) x [⋀^Fin 0]→L[ℝ] ℝ) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E₀) : M → Type _) := ⟨g.toRiemannianMetric⟩
    normSq0S g x 0 a.toContinuousMultilinearMap =
      ‖(exteriorPower.musicalEquiv 0).symm a‖ ^ 2 := by
  simpa only [Nat.factorial_zero, Nat.cast_one, one_mul] using
    normSq0S_alternating_eq_factorial_mul_norm_sq g x 0 a

example (A : Tensor0SSpace 1 𝓘(ℝ, E₀) x) : normSq0S g x 1 A = 0 := by
  let : Subsingleton (TangentSpace 𝓘(ℝ, E₀) x) := inferInstanceAs (Subsingleton E₀)
  have ha : A = 0 := by
    ext v
    exact A.map_coord_zero 0 (Subsingleton.elim _ _)
  rw [ha]
  simp [normSq0S, inner0S, MetricFiberData.inner]
end Zero

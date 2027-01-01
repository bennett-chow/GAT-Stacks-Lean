import IndexTheory.Geometry.UnitSphereBundle
import DifferentialGeometry.Bundle.Point
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Smooth sphere parametrizations of unit tangent fibers

An orthonormal basis for the actual metric identifies the standard sphere
with each fiber. The metric is used explicitly in the defining unit equation.
-/

open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

noncomputable section

namespace DifferentialGeometry.MetricUnitTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private def metricFiberCoordinates (g : SmoothRiemannianMetric I M) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact ((stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
    (finCongr (Fact.out : Module.finrank ℝ E = n + 1))).repr

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- A smooth parametrization of the actual unit tangent fiber over `x` by
the standard sphere, using an orthonormal basis for `g`. -/
def fiberParametrization (g : SmoothRiemannianMetric I M) (x : M) :
    ContMDiffMap (𝓡 n)
      𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (MetricUnitTangent g) ∞ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨by simp⟩
  let q := metricFiberCoordinates (n := n) g x
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → MetricUnitTangent g :=
    fun v => ⟨⟨x, q.symm v.1⟩, by
      change inner ℝ (q.symm v.1) (q.symm v.1) = 1
      rw [q.symm.inner_map_map, real_inner_self_eq_norm_sq]
      rw [mem_sphere_zero_iff_norm.mp v.2]
      norm_num⟩
  refine ⟨f, (contMDiff_iff g f).mpr ?_⟩
  exact (DifferentialGeometry.contMDiff_fiberInclusion (IB := I) (F := E)
    (V := TangentSpace I) x).comp
    (q.symm.contDiff.contMDiff.comp contMDiff_coe_sphere)

@[simp]
theorem base_fiberParametrization (g : SmoothRiemannianMetric I M) (x : M)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    base (fiberParametrization g x v) = x := rfl

theorem projection_fiberParametrization (g : SmoothRiemannianMetric I M) (x : M)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    projection g (fiberParametrization g x v) = x := rfl

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem fiberParametrization_injective (g : SmoothRiemannianMetric I M) (x : M) :
    Function.Injective (fiberParametrization (n := n) g x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro u v h
  apply Subtype.ext
  apply (metricFiberCoordinates (n := n) g x).symm.injective
  exact TotalSpace.mk_injective x (congrArg Subtype.val h)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem mem_range_fiberParametrization (g : SmoothRiemannianMetric I M) (x : M)
    (p : MetricUnitTangent g) :
    p ∈ Set.range (fiberParametrization (n := n) g x) ↔ projection g p = x := by
  constructor
  · rintro ⟨v, rfl⟩
    exact projection_fiberParametrization g x v
  · intro hp
    rcases p with ⟨⟨y, w⟩, hw⟩
    change y = x at hp
    subst y
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q := metricFiberCoordinates (n := n) g x
    have hnorm : ‖q w‖ = 1 := by
      have hh : ‖q w‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, q.inner_map_map]
        exact hw
      nlinarith [norm_nonneg (q w)]
    refine ⟨⟨q w, mem_sphere_zero_iff_norm.mpr hnorm⟩, ?_⟩
    apply Subtype.ext
    change (⟨x, q.symm (q w)⟩ : TangentBundle I M) = ⟨x, w⟩
    rw [q.symm_apply_apply]

end DifferentialGeometry.MetricUnitTangent

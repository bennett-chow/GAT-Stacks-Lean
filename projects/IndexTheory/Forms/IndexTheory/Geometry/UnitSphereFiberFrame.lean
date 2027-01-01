import IndexTheory.Geometry.UnitSphereBundleFibers
import IndexTheory.Geometry.UnitSphereConnection
import IndexTheory.Connection.ConstantFiber

/-! # Metric-frame parametrizations of the actual unit tangent fiber -/
noncomputable section
open Bundle Manifold DifferentialGeometry Module
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.MetricUnitTangent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ}
local notation "SModel" => 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- An actual orthonormal metric frame parametrizes its unit tangent fiber.
Keeping the frame explicit permits the positive orientation to be certified. -/
def fiberParametrizationOfBasis (g : SmoothRiemannianMetric I M) (x : M)
    (b : Basis (Fin (n+1)) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    ContMDiffMap (𝓡 n) SModel
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) (MetricUnitTangent g) ∞ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩
  let q := (b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)).repr
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 → MetricUnitTangent g :=
    fun v => ⟨⟨x, q.symm v.val⟩, by
      change inner ℝ (q.symm v.val) (q.symm v.val) = 1
      rw [q.symm.inner_map_map, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.mp v.property]
      norm_num⟩
  refine ⟨f, (contMDiff_iff g f).mpr ?_⟩
  exact (DifferentialGeometry.contMDiff_fiberInclusion (IB := I) (F := E)
    (V := TangentSpace I) x).comp
    (q.symm.contDiff.contMDiff.comp contMDiff_coe_sphere)

@[simp]
theorem base_fiberParametrizationOfBasis (g : SmoothRiemannianMetric I M) (x : M)
    (b : Basis (Fin (n+1)) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :
    base (fiberParametrizationOfBasis g x b hb v) = x := rfl

/-- The vector is exactly the linear combination specified by the supplied frame. -/
theorem vec_fiberParametrizationOfBasis (g : SmoothRiemannianMetric I M) (x : M)
    (b : Basis (Fin (n+1)) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :
    vec (fiberParametrizationOfBasis g x b hb v) = ∑ i, v.val i • b i := by
  exact b.equivFun_symm_apply v.val

omit [I.Boundaryless] in
private def frameLinearMap (x : M) (b : Basis (Fin (n+1)) ℝ (TangentSpace I x)) :
    EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] TangentSpace I x :=
  ((WithLp.linearEquiv 2 ℝ (Fin (n+1) → ℝ)).trans b.equivFun.symm).toContinuousLinearEquiv

/-- The vector-coordinate map of this parametrization is smooth in the fixed fiber. -/
theorem contMDiff_vec_fiberParametrizationOfBasis (g : SmoothRiemannianMetric I M) (x : M)
    (b : Basis (Fin (n+1)) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    ContMDiff (M' := TangentSpace I x) (𝓡 n) 𝓘(ℝ, TangentSpace I x) ∞
      (fun v => vec (fiberParametrizationOfBasis g x b hb v)) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩
  exact (frameLinearMap x b).contMDiff.comp contMDiff_coe_sphere

/-- The actual connection term vanishes on a fixed metric fiber. -/
theorem tautologicalCovariantDerivative_fiberParametrizationOfBasis [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Basis (Fin (n+1)) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
    (X : TangentSpace (𝓡 n) v) :
    tautologicalCovariantDerivative g (fiberParametrizationOfBasis g x b hb v)
      (mfderiv (𝓡 n) SModel (fiberParametrizationOfBasis g x b hb) v X) =
      mvfderiv (F := TangentSpace I x) (𝓡 n)
        (fun w => vec (fiberParametrizationOfBasis g x b hb w)) v X := by
  let f := fiberParametrizationOfBasis g x b hb
  have hc := mfderiv_comp_apply v
    ((inclusion g).contMDiff.mdifferentiable (by simp) (f v))
    (f.contMDiff.mdifferentiable (by simp) v) X
  change (leviCivitaConnectionOfMetric g).connector (inclusion g (f v))
    (mfderiv SModel I.tangent (inclusion g) (f v)
      (mfderiv (𝓡 n) SModel f v X)) = _
  rw [← hc]
  exact (leviCivitaConnectionOfMetric g).connector_mfderiv_const_base
    (((contMDiff_vec_fiberParametrizationOfBasis g x b hb) v).of_le (by simp)) X

/-- The frame parametrization is injective. -/
theorem fiberParametrizationOfBasis_injective (g : SmoothRiemannianMetric I M) (x : M)
    (b : Basis (Fin (n+1)) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    Function.Injective (fiberParametrizationOfBasis g x b hb) := by
  intro u v h
  apply Subtype.ext
  apply ((WithLp.linearEquiv 2 ℝ (Fin (n+1) → ℝ)).trans b.equivFun.symm).injective
  exact TotalSpace.mk_injective x (congrArg Subtype.val h)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The image is precisely the whole unit tangent fiber over the specified point. -/
theorem mem_range_fiberParametrizationOfBasis (g : SmoothRiemannianMetric I M) (x : M)
    (b : Basis (Fin (n+1)) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (p : MetricUnitTangent g) :
    p ∈ Set.range (fiberParametrizationOfBasis g x b hb) ↔ projection g p = x := by
  constructor
  · rintro ⟨v, rfl⟩
    rfl
  · intro hp
    rcases p with ⟨⟨y, w⟩, hw⟩
    change y = x at hp
    subst y
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q := (b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)).repr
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

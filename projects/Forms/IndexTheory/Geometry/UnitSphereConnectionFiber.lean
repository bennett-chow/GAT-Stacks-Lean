import IndexTheory.Connection.ConstantFiber
import IndexTheory.Geometry.UnitSphereBundleFibers
import IndexTheory.Geometry.UnitSphereConnection

/-! # The vertical law for the tautological covariant derivative -/

open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

noncomputable section

namespace DifferentialGeometry.MetricUnitTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "SModel" => 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)

variable {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

omit [T2Space M] in
/-- The already constructed sphere parametrization viewed in its fixed
metric tangent fiber is smooth. -/
theorem contMDiff_vec_fiberParametrization (g : SmoothRiemannianMetric I M) (x : M) :
    ContMDiff (M' := TangentSpace I x) (𝓡 n) 𝓘(ℝ, TangentSpace I x) ∞
      (fun v => (vec (fiberParametrization (n := n) g x v) : TangentSpace I x)) := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hz := (inclusion g).contMDiff.comp (fiberParametrization (n := n) g x).contMDiff
  intro v
  have hc := (e.contMDiffAt_iff (IB := I)
    (e.mem_source.mpr he)).mp (hz v)
  have h := (e.symmL ℝ x).contMDiff.contMDiffAt.comp v hc.2
  apply h.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro w
  change vec (fiberParametrization (n := n) g x w) =
    e.symmL ℝ x (e (inclusion g (fiberParametrization (n := n) g x w))).2
  exact (e.symmL_continuousLinearMapAt he
    (vec (fiberParametrization (n := n) g x w))).symm.trans
    (congrArg (e.symmL ℝ x) (e.continuousLinearMapAt_apply_of_mem ℝ he
      (vec (fiberParametrization (n := n) g x w))))

/-- On each actual sphere fiber, the covariant derivative is the ordinary
fiber derivative; the connection term vanishes because the base is fixed. -/
theorem tautologicalCovariantDerivative_fiberParametrization
    (g : SmoothRiemannianMetric I M) (x : M)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (X : TangentSpace (𝓡 n) v) :
    tautologicalCovariantDerivative g (fiberParametrization g x v)
      (mfderiv (𝓡 n) SModel (fiberParametrization g x) v X) =
      mvfderiv (F := TangentSpace I x) (𝓡 n) (fun w => vec (fiberParametrization g x w)) v X := by
  have hchain := mfderiv_comp_apply v
    ((inclusion g).contMDiff.mdifferentiable (by simp) (fiberParametrization g x v))
    ((fiberParametrization g x).contMDiff.mdifferentiable (by simp) v) X
  change (leviCivitaConnectionOfMetric g).connector
    (inclusion g (fiberParametrization g x v))
    (mfderiv SModel I.tangent (inclusion g) (fiberParametrization g x v)
      (mfderiv (𝓡 n) SModel (fiberParametrization g x) v X)) = _
  rw [← hchain]
  exact CovariantDerivative.connector_mfderiv_const_base (leviCivitaConnectionOfMetric g)
    (((contMDiff_vec_fiberParametrization g x) v).of_le (by simp)) X

end DifferentialGeometry.MetricUnitTangent

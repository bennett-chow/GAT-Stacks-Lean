import IndexTheory.Bundle.Pullback
import IndexTheory.Geometry.UnitSphereBundle
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Connector
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
import DifferentialGeometry.Bundle.Hom.Regularity

/-!
# Covariant derivative of the tautological unit section

The Levi–Civita connector applied to the derivative of the actual inclusion
`S(TM) → TM` is the covariant derivative in the pulled-back tangent bundle.
Its coordinate formula is `du + (π*ω)u`.
-/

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
local notation "SFiber" => (Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)

/-- The actual Levi–Civita derivative of the tautological section of `π*TM`. -/
def tautologicalCovariantDerivative (g : SmoothRiemannianMetric I M) :
    ContMDiffSection SModel (SFiber →L[ℝ] E) ∞
      (fun p : MetricUnitTangent g =>
        TangentSpace SModel p →L[ℝ] ((projection g) *ᵖ (TangentSpace I : M → Type _)) p) := by
  let θ := fun p : MetricUnitTangent g =>
    ((leviCivitaConnectionOfMetric g).connector (inclusion g p)).comp
      (mfderiv SModel I.tangent (inclusion g) p)
  refine ⟨θ, ?_⟩
  have hK := ((leviCivitaConnectionOfMetric g).contMDiff_connector
    (leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g)).comp
      ((inclusion g).contMDiff.contMDiff_tangentMap (m := ∞) (by simp))
  have hθ : ContMDiff (SModel).tangent ((SModel).prod 𝓘(ℝ, E)) ∞
      (fun z : TangentBundle SModel (MetricUnitTangent g) =>
        (⟨z.proj, θ z.proj z.2⟩ : TotalSpace E
          ((projection g) *ᵖ (TangentSpace I : M → Type _)))) := by
    intro z
    apply contMDiffAt_totalSpace.mpr
    refine ⟨contMDiffAt_proj _, ?_⟩
    exact (contMDiffAt_totalSpace.mp (hK z)).2
  exact hθ.clm_bundle_of_map

@[simp]
theorem tautologicalCovariantDerivative_apply (g : SmoothRiemannianMetric I M)
    (p : MetricUnitTangent g) (X : TangentSpace SModel p) :
    tautologicalCovariantDerivative g p X =
      (leviCivitaConnectionOfMetric g).connector (inclusion g p)
        (mfderiv SModel I.tangent (inclusion g) p X) := rfl

/-- In every actual tangent trivialization, the constructed derivative is
`du + (π*ω)u`; no coordinate derivative identity is supplied as an input. -/
theorem tautologicalCovariantDerivative_coord (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    {p : MetricUnitTangent g} (hp : base p ∈ e.baseSet) (X : TangentSpace SModel p) :
    tautologicalCovariantDerivative g p X = e.symmL ℝ (base p)
      (mvfderiv SModel (fun q : MetricUnitTangent g =>
        e.continuousLinearMapAt ℝ (base q) (vec q)) p X +
        (leviCivitaConnectionOfMetric g).connectionForm e (base p)
          (mfderiv SModel I (projection g) p X)
          (e.continuousLinearMapAt ℝ (base p) (vec p))) :=
  (leviCivitaConnectionOfMetric g).connector_mfderiv_eq e hp
    ((inclusion g).contMDiff.mdifferentiable (by simp) p) X

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The covariant derivative of the actual tautological unit section is
orthogonal to that same section. -/
theorem tautologicalCovariantDerivative_orthogonal (g : SmoothRiemannianMetric I M)
    (p : MetricUnitTangent g) (X : TangentSpace SModel p) :
    g.inner (base p) (vec p) (tautologicalCovariantDerivative g p X) = 0 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hmetric : @CovariantDerivative.IsMetricCompatible E _ _ H _ I M
      inferInstance inferInstance E inferInstance inferInstance (TangentSpace I)
      inferInstance inferInstance inferInstance inferInstance (leviCivitaConnectionOfMetric g)
      inferInstance inferInstance inferInstance inferInstance := by
    apply (CovariantDerivative.isMetricCompatible_iff _).mpr
    intro x Y V W hY hV hW
    exact (leviCivitaConnectionOfMetric_isMetricCompatible g).apply hV hW (Y x)
  have h := hmetric.mvfderiv_inner
    ((inclusion g).contMDiff.mdifferentiable (by simp) p)
    ((inclusion g).contMDiff.mdifferentiable (by simp) p) X
  change mvfderiv SModel (fun q : MetricUnitTangent g => g.inner (base q) (vec q) (vec q)) p X =
    g.inner (base p) (tautologicalCovariantDerivative g p X) (vec p) +
      g.inner (base p) (vec p) (tautologicalCovariantDerivative g p X) at h
  have hunit : (fun q : MetricUnitTangent g => g.inner (base q) (vec q) (vec q)) =
      fun _ => (1 : ℝ) := funext (fun q => q.2)
  rw [hunit, mvfderiv_const, zero_apply,
    g.symm (base p) (tautologicalCovariantDerivative g p X) (vec p)] at h
  linarith

end DifferentialGeometry.MetricUnitTangent

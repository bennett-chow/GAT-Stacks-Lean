import Continuation.SignatureSecondOrderGreen.SharpRegularity
import Continuation.SignatureCovariantTensor.MetricDerivative
import Continuation.SpinCCompatibility.Donor.PointwiseSmoothness

/-! The smooth Dirichlet current for the original covariant tensor metric and connection. -/
noncomputable section
open Bundle DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private def currentCovector (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A B : Tensor0SField ∞ s (I := I) (M := M)) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  ({ toFun := fun X => inner0S g x s ((LeviCivita g).multilinear s (fun y => A y) x X)
        (B x)
     map_add' := by intro X Y; rw [map_add]; exact inner0S_add_left g x s _ _ _
     map_smul' := by
       intro c X
       rw [map_smul]
       change ((tensor0SMetricData g x s).flat (c • _)) (B x) =
         c • ((tensor0SMetricData g x s).flat _) (B x)
       erw [map_smul]
       rfl } :
    TangentSpace I x →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem currentCovector_smooth (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A B : Tensor0SField ∞ s (I := I) (M := M)) (x : M) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] ℝ) y (currentCovector g A B y)) x := by
  have hD := ((metricNabla0S g A).contMDiff x).multilinear_bundle_curry_left
  have happly {X : ∀ y, TangentSpace I y}
      (hX : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
        (fun y => TotalSpace.mk' E y (X y)) x) :
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y => currentCovector g A B y (X y)) x := by
    have h := contMDiffAt_inner0S g _ _ (hD.clm_bundle_apply hX) B.contMDiff.contMDiffAt
    apply h.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro y
    apply congrArg (fun T : Tensor0SSpace s I y => inner0S g y s T (B y))
    ext v
    exact (totalNabla0SFun_apply_eq_multilinear s (LeviCivita g) A y (X y) v).symm
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_pointwise
  intro v
  let e := trivializationAt E (TangentSpace I) x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hv : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, v⟩ : TotalSpace E (Bundle.Trivial M E))) x := by
    apply (contMDiffAt_section (F := E) (E := Bundle.Trivial M E) x).mpr
    exact contMDiffAt_const
  have hX := (e.contMDiffAt_symmL (IB := I) (n := ∞) he).clm_bundle_apply hv
  have h := happly hX
  convert h using 1
  ext y
  simp only [ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq]
  rfl

/-- The metric dual of the one-form pairing the original derivative of `A` with `B`. -/
def tensorDirichletCurrent (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A B : Tensor0SField ∞ s (I := I) (M := M)) :
    ContMDiffSection I E ∞ (TangentSpace I : M → Type _) where
  toFun x := metricSharp g x (currentCovector g A B x).toLinearMap
  contMDiff_toFun x := contMDiffAt_metricSharp g _ (currentCovector_smooth g A B x)

/-- The current is characterized by the original metric and induced connection. -/
theorem inner_tensorDirichletCurrent (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A B : Tensor0SField ∞ s (I := I) (M := M)) (x : M) (X : TangentSpace I x) :
    g.inner x (tensorDirichletCurrent g A B x) X =
      inner0S g x s ((LeviCivita g).multilinear s (fun y => A y) x X) (B x) :=
  inner_metricSharp g x (currentCovector g A B x).toLinearMap X

end DifferentialGeometry.Tensor0SBundle

import Continuation.DiracNormalLaplacian.ChartGauge
import Continuation.DiracNormalPhase.Gradient

/-! Radial transport in the same actual normal gauge. -/
noncomputable section
open Bundle Filter Set Manifold TauCeti.Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
  [∀ x, TopologicalSpace (B x)] [∀ x, IsTopologicalAddGroup (B x)]
  [∀ x, ContinuousSMul ℝ (B x)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- The original phase-gradient transport equation becomes an Euler equation
in the same gauge when that gauge has zero radial connection component. -/
theorem normalChartGauge_radial_equation
    (cov : CovariantDerivative I F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) {v : TangentSpace I p} (hv : v ∈ U)
    {σ : ∀ y, B y}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) (riemannianExp I M p v))
    (he : riemannianExp I M p v ∈ e.baseSet)
    (P : TangentSpace I p → G ≃L[ℝ] F)
    (hP : DifferentiableAt ℝ (fun y => (P y).toContinuousLinearMap) v)
    (hrad : gaugeTransformConnectionForm
      (chartConnectionForm cov e (riemannianExp I M p)) P v v = 0)
    (a : ℝ) (τ : B (riemannianExp I M p v))
    (htransport : cov σ (riemannianExp I M p v)
      (mgradient I (Smoothability.normalPhase p U) (riemannianExp I M p v)) +
        a • σ (riemannianExp I M p v) = τ) :
    let f := riemannianExp I M p
    let u := fun w => (P w).symm (e.continuousLinearMapAt ℝ (f w) (σ (f w)))
    fderiv ℝ u v v + a • u v = (P v).symm (e.continuousLinearMapAt ℝ (f v) τ) := by
  let f := riemannianExp I M p
  have hf : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I f v :=
    (contMDiffAt_riemannianExp (hU.subset_expDomain hv)).mdifferentiableAt (by simp)
  have hd := chartGauge_covariantDerivative cov e hf hσ he P hP v
  change (P v).symm (e.continuousLinearMapAt ℝ (f v)
    (cov σ (f v) (mfderiv 𝓘(ℝ, TangentSpace I p) I f v v))) = _ at hd
  rw [← Smoothability.mgradient_normalPhase_riemannianExp hU hv] at hd
  simp only [connectionFormCovDeriv, f, hrad, zero_apply, add_zero] at hd
  have h := congrArg (fun z => (P v).symm (e.continuousLinearMapAt ℝ (f v) z)) htransport
  simpa only [map_add, map_smul, f, hd] using h

end IndexTheory.Index

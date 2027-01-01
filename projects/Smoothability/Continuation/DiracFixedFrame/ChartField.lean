import Continuation.DeterminantCurvature.Chart.CovariantDerivative
import Continuation.SpinCCompatibility.Donor.DiracInverseChart
import Continuation.DiracGaugeTransform.GaugeRegularity
import Continuation.DiracNormalLaplacian.ChartGauge
import Continuation.DiracLocalOperator.LocalDerivative

/-! Iterated actual changed-frame differentiation along a varying pulled-back field. -/

open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
  [∀ x, TopologicalSpace (B x)] [∀ x, IsTopologicalAddGroup (B x)]
  [∀ x, ContinuousSMul ℝ (B x)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [FiniteDimensional ℝ V] in
/-- The second covariant derivative along a varying actual vector field is computed
in the same chart and frame. The coordinate field is tied by its actual derivative germ.
Only C1 regularity of the frame and base parametrization is required. -/
theorem chartGauge_covariantDerivative_field_twice
    (cov : CovariantDerivative I F B) [hc : cov.ContMDiffCovariantDerivative ∞]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I 1 f x)
    {σ : ∀ y, B y} (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) (f x))
    {Z : ∀ y : M, TangentSpace I y} (hZ : ContMDiffAt I I.tangent 1 (T% Z) (f x))
    (he : f x ∈ e.baseSet) (W : V → V)
    (hrelated : ∀ᶠ v in 𝓝 x,
      mfderiv 𝓘(ℝ, V) I f v
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) v).symm (W v)) = Z (f v))
    (P : V → G ≃L[ℝ] F)
    (hP : ContDiffAt ℝ 1 (fun y => (P y).toContinuousLinearMap) x) (X : V) :
    let A := gaugeTransformConnectionForm (chartConnectionForm cov e f) P
    let u := fun v => (P v).symm (e.continuousLinearMapAt ℝ (f v) (σ (f v)))
    (P x).symm (e.continuousLinearMapAt ℝ (f x)
      (cov (fun y => cov σ y (Z y)) (f x)
        (mfderiv 𝓘(ℝ, V) I f x
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm X)))) =
      connectionFormCovDeriv A (fun v => connectionFormCovDeriv A u (W v) v) X x := by
  dsimp only
  let A := gaugeTransformConnectionForm (chartConnectionForm cov e f) P
  let u := fun v => (P v).symm (e.continuousLinearMapAt ℝ (f v) (σ (f v)))
  let ξ := fun y => cov σ y (Z y)
  have hξ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% ξ) (f x) :=
    ((hc.contMDiffAt (m := 1) hσ (by norm_num)).clm_bundle_apply hZ).mdifferentiableAt
      one_ne_zero
  have hfn := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp hf
  have hσn := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (hσ.of_le (by norm_num))
  have hcoord : (fun v => (P v).symm (e.continuousLinearMapAt ℝ (f v) (ξ (f v)))) =ᶠ[𝓝 x]
      (fun v => connectionFormCovDeriv A u (W v) v) := by
    filter_upwards [hfn, hP.eventually (by norm_num), hf.continuousAt.eventually hσn,
      hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he), hrelated]
      with v hfv hPv hσv hev hrel
    have h := chartGauge_covariantDerivative cov e (hfv.mdifferentiableAt one_ne_zero)
      (hσv.mdifferentiableAt one_ne_zero) hev P (hPv.differentiableAt (by norm_num)) (W v)
    rw [hrel] at h
    exact h
  have h := chartGauge_covariantDerivative cov e (hf.mdifferentiableAt one_ne_zero)
    hξ he P (hP.differentiableAt (by norm_num)) X
  rw [h]
  change connectionFormCovDeriv A
    (fun v => (P v).symm (e.continuousLinearMapAt ℝ (f v) (ξ (f v)))) X x =
      connectionFormCovDeriv A (fun v => connectionFormCovDeriv A u (W v) v) X x
  simp only [connectionFormCovDeriv, hcoord.fderiv_eq, hcoord.self_of_nhds]

end
end IndexTheory.Index

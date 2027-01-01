import Continuation.DiracNormalLaplacian.ChartGauge
import Continuation.DiracLocalOperator.LocalDerivative
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Coordinates

/-! Original iterated covariant derivatives in genuine normal coordinates. -/

open Bundle Filter Set Manifold TauCeti.Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
  [∀ x, TopologicalSpace (B x)] [∀ x, IsTopologicalAddGroup (B x)]
  [∀ x, ContinuousSMul ℝ (B x)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

variable [I.Boundaryless]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- In original normal coordinates, iterated genuine gauge differentiation computes
actual repeated covariant differentiation along the original normal-coordinate fields. -/
theorem normalChartGauge_covariantDerivative_twice
    (cov : CovariantDerivative I F B) [hc : cov.ContMDiffCovariantDerivative ∞]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] (p : M) {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) (he : p ∈ e.baseSet)
    {σ : ∀ y, B y} (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) p)
    (P : TangentSpace I p → G ≃L[ℝ] F)
    (hP : ContDiffAt ℝ 1 (fun y => (P y).toContinuousLinearMap) 0)
    (X Y : TangentSpace I p) :
    let f := riemannianExp I M p
    let A := gaugeTransformConnectionForm (chartConnectionForm cov e f) P
    let u := fun v => (P v).symm (e.continuousLinearMapAt ℝ (f v) (σ (f v)))
    (P 0).symm (e.continuousLinearMapAt ℝ p
      (cov (fun y => cov σ y (normalCoordinateField I M p U Y y)) p X)) =
      connectionFormCovDeriv A (connectionFormCovDeriv A u Y) X 0 := by
  dsimp only
  let f := riemannianExp I M p
  let A := gaugeTransformConnectionForm (chartConnectionForm cov e f) P
  let u := fun v => (P v).symm (e.continuousLinearMapAt ℝ (f v) (σ (f v)))
  let Z := normalCoordinateField I M p U Y
  let ξ := fun y => cov σ y (Z y)
  have hf₀ : f 0 = p := riemannianExp_zero p
  have hf : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ f 0 :=
    contMDiffAt_riemannianExp (hU.subset_expDomain hU.zero_mem)
  have hZ : ContMDiffAt I I.tangent ∞ (T% Z) p :=
    (hU.contMDiffOn_normalCoordinateField Y).contMDiffAt
      (hU.isOpen_image.mem_nhds hU.self_mem_image)
  have hξ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% ξ) p :=
    ((hc.contMDiffAt (m := 1) hσ (by norm_num)).clm_bundle_apply
      (hZ.of_le (by simp))).mdifferentiableAt one_ne_zero
  have hPn := hP.eventually (by norm_num)
  have hσn := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (hσ.of_le (by norm_num))
  have hσnf : ∀ᶠ v in 𝓝 (0 : TangentSpace I p),
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1 (T% σ) (f v) := by
    have hn : ∀ᶠ y in 𝓝 (f 0), ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1 (T% σ) y := by
      rwa [hf₀]
    exact hf.continuousAt.eventually hn
  have hcoord : (fun v => (P v).symm (e.continuousLinearMapAt ℝ (f v) (ξ (f v)))) =ᶠ[𝓝 0]
      connectionFormCovDeriv A u Y := by
    filter_upwards [hU.isOpen.mem_nhds hU.zero_mem, hPn, hσnf,
      hf.continuousAt.preimage_mem_nhds (hf₀.symm ▸ e.open_baseSet.mem_nhds he)]
      with v hv hPv hσv hev
    have hvf := (contMDiffAt_riemannianExp (hU.subset_expDomain hv)).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)
    have h := chartGauge_covariantDerivative cov e hvf (hσv.mdifferentiableAt one_ne_zero)
      hev P (hPv.differentiableAt (by norm_num)) Y
    change (P v).symm (e.continuousLinearMapAt ℝ (f v)
      (cov σ (f v) (mfderiv 𝓘(ℝ, TangentSpace I p) I f v Y))) = _ at h
    change (P v).symm (e.continuousLinearMapAt ℝ (f v) (cov σ (f v) (Z (f v)))) = _
    have hZv : Z (f v) = mfderiv 𝓘(ℝ, TangentSpace I p) I f v Y :=
      hU.normalCoordinateField_riemannianExp hv Y
    rw [hZv]
    exact h
  have h := chartGauge_covariantDerivative cov e (hf.mdifferentiableAt (by simp))
    (hf₀.symm ▸ hξ) (hf₀.symm ▸ he) P (hP.differentiableAt (by norm_num)) X
  have hdir : mfderiv 𝓘(ℝ, TangentSpace I p) I f 0
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, TangentSpace I p)) 0).symm X) = X :=
    mfderiv_riemannianExp_apply_zero p X
  rw [hdir, hf₀] at h
  change (P 0).symm (e.continuousLinearMapAt ℝ p (cov ξ p X)) =
    connectionFormCovDeriv A (connectionFormCovDeriv A u Y) X 0
  rw [h]
  change connectionFormCovDeriv A
    (fun v => (P v).symm (e.continuousLinearMapAt ℝ (f v) (ξ (f v)))) X 0 =
      connectionFormCovDeriv A (connectionFormCovDeriv A u Y) X 0
  simp only [connectionFormCovDeriv, hcoord.fderiv_eq, hcoord.self_of_nhds]

end
end IndexTheory.Index

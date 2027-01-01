import Continuation.DiracNativeRadialGauge.FrameCoordinates
import Continuation.DiracGaugeTransform.GaugeRadial
import Continuation.DeterminantCurvature.Chart.IntrinsicComparison

/-! Genuine radial frames on the original smooth bundle. -/
open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
  [∀ x, TopologicalSpace (B x)] [∀ x, IsTopologicalAddGroup (B x)]
  [∀ x, ContinuousSMul ℝ (B x)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I]

/-- An actual smooth bundle frame that is parallel along radial parameter directions
has a genuine radial gauge. Its first jet is half the original intrinsic curvature,
and the actual frame coordinate germ is retained. -/
theorem exists_radial_chartFrameEquiv [I.Boundaryless]
    (cov : CovariantDerivative I F B) [hcov : cov.ContMDiffCovariantDerivative ∞]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f 0) (he : f 0 ∈ e.baseSet)
    {U : Set M} (hU : IsOpen U) (hfU : f 0 ∈ U) (T : ∀ y, G →L[ℝ] B y)
    (hT : ∀ u : G, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, T y u⟩ : TotalSpace F B)) U)
    (hinv : (T (f 0)).IsInvertible)
    (hpar : ∀ᶠ v in 𝓝 (0 : V), ∀ u : G,
      cov (fun y => T y u) (f v)
        (mfderiv 𝓘(ℝ, V) I f v
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) v).symm v)) = 0) :
    ∃ P : V → G ≃L[ℝ] F,
      (fun v => (P v).toContinuousLinearMap) =ᶠ[𝓝 (0 : V)]
        (fun v => (e.continuousLinearMapAt ℝ (f v)).comp (T (f v))) ∧
      ContDiffAt ℝ ∞ (fun v => (P v).toContinuousLinearMap) 0 ∧
      (∀ᶠ v in 𝓝 (0 : V),
        gaugeTransformConnectionForm (chartConnectionForm cov e f) P v v = 0) ∧
      gaugeTransformConnectionForm (chartConnectionForm cov e f) P 0 = 0 ∧
      ∀ X Y : V, ∀ u : G,
        fderiv ℝ (gaugeTransformConnectionForm (chartConnectionForm cov e f) P) 0 X Y u =
          (1 / 2 : ℝ) • (P 0).symm
            (e.continuousLinearMapAt ℝ (f 0)
              (riemannOp cov (f 0)
                (mfderiv 𝓘(ℝ, V) I f 0
                  ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) 0).symm X))
                (mfderiv 𝓘(ℝ, V) I f 0
                  ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) 0).symm Y))
                (T (f 0) u))) := by
  let : CompleteSpace G := FiniteDimensional.complete ℝ G
  obtain ⟨P, heq, hP⟩ := exists_contDiffAt_chartFrameEquiv e hf he T
    (fun u => (hT u).contMDiffAt (hU.mem_nhds hfU)) hinv
  have hA := (contDiffAt_chartConnectionForm cov hcov e hf he).differentiableAt (by simp)
  have hP₂ := hP.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hPnear := (hP.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by norm_num)
  have hfnear := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (hf.of_le (by simp))
  have hpar' : ∀ᶠ v in 𝓝 (0 : V), ∀ u : G,
      connectionFormCovDeriv (chartConnectionForm cov e f) (fun y => P y u) v v = 0 := by
    filter_upwards [hpar, heq.eventuallyEq_nhds, hfnear,
      hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he),
      hf.continuousAt.preimage_mem_nhds (hU.mem_nhds hfU)] with v hv heqv hfv hev hUv
    intro u
    have hval : (fun y => P y u) =ᶠ[𝓝 v]
        (fun y => e.continuousLinearMapAt ℝ (f y) (T (f y) u)) :=
      heqv.mono fun y hy => congrArg (fun L : G →L[ℝ] F => L u) hy
    have hc := chartConnectionForm_covariantDerivative cov e
      (hfv.mdifferentiableAt (by simp))
      (((hT u).contMDiffAt (hU.mem_nhds hUv)).mdifferentiableAt (by simp)) hev v
    rw [hv u, map_zero] at hc
    have hpoint : P v u = e.continuousLinearMapAt ℝ (f v) (T (f v) u) :=
      hval.self_of_nhds
    rw [connectionFormCovDeriv, hval.fderiv_eq, hpoint]
    exact hc.symm
  have hrad : ∀ᶠ v in 𝓝 (0 : V),
      gaugeTransformConnectionForm (chartConnectionForm cov e f) P v v = 0 := by
    filter_upwards [hpar', hPnear] with v hv hPv
    exact (gaugeTransformConnectionForm_eq_zero_iff
      (hPv.differentiableAt (by norm_num)) v).mpr hv
  have hzero := (differentiableAt_gaugeTransformConnectionForm hA hP₂).hasFDerivAt
    |>.oneForm_zero_of_radial hrad
  refine ⟨P, heq, hP, hrad, hzero, ?_⟩
  intro X Y u
  rw [fderiv_gaugeTransformConnectionForm_of_radial_parallel hA hP₂ hpar' X Y u,
    chartConnectionCurvature_eq_riemannOp cov e hf he]
  have hzero : P 0 u = e.continuousLinearMapAt ℝ (f 0) (T (f 0) u) :=
    congrArg (fun L : G →L[ℝ] F => L u) heq.self_of_nhds
  rw [hzero, e.symmL_continuousLinearMapAt he]

end
end IndexTheory.Index

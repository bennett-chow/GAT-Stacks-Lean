import Continuation.DiracFixedFrame.FixedFrame
import Continuation.DiracFixedFrame.ChartField
import Continuation.DiracFixedFrame.NormalPullback

/-! The complete original raw Laplacian in a fixed local frame and actual normal gauge. -/
noncomputable section
open Bundle Filter Set Manifold IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ
private instance modelFinrankNeZero : NeZero (Module.finrank ℝ E4) := ⟨by simp⟩
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)
private local instance spinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance spinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Throughout a genuine normal domain, the original raw Laplacian is the fixed-frame
trace of the actual changed-frame derivative, with the original Levi-Civita correction. -/
theorem spinor_rawLaplacian_eq_gauge_fixed_trace :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U : Set (TangentSpace I p)}, IsNormalDomain I M p U →
    ∀ (v : TangentSpace I p), v ∈ U →
    ∀ (c : s.SmoothFrameLiftCover) (a : M), riemannianExp I M p v ∈ c.cover a →
    ∀ (e : Trivialization S (TotalSpace.proj : TotalSpace S s.spinorCore.Fiber → M))
      [MemTrivializationAtlas e], riemannianExp I M p v ∈ e.baseSet →
    ∀ σ : ∀ y, s.spinorCore.Fiber y,
      ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
        (fun y => (⟨y, σ y⟩ : TotalSpace S s.spinorCore.Fiber)) (riemannianExp I M p v) →
    ∀ P : TangentSpace I p → G ≃L[ℝ] S,
      ContDiffAt ℝ 1 (fun y => (P y).toContinuousLinearMap) v →
    let f := riemannianExp I M p
    let A := gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P
    let u := fun w => (P w).symm (e.continuousLinearMapAt ℝ (f w) (σ (f w)))
    let Z := fun i => c.frameColumn a i
    let W := fun i w => VectorField.mpullback 𝓘(ℝ, TangentSpace I p) I f (Z i) w
    (P v).symm (e.continuousLinearMapAt ℝ (f v)
      (rawBundleConnLap s.metric s.spinConnection σ (f v))) =
        ∑ i : Fin 4,
          (connectionFormCovDeriv A (fun w => connectionFormCovDeriv A u (W i w) w)
            (W i v) v - connectionFormCovDeriv A u
              ((mfderiv 𝓘(ℝ, TangentSpace I p) I f v).inverse
                (s.tangentMetricConnection (Z i) (f v) (Z i (f v)))) v) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U hU v hv c a hcover e _ he σ hσ P hP
  let f := riemannianExp I M p
  let Z := fun i => c.frameColumn a i
  let W := fun i w => VectorField.mpullback 𝓘(ℝ, TangentSpace I p) I f (Z i) w
  have hf : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I 1 f v :=
    (contMDiffAt_riemannianExp (hU.subset_expDomain hv)).of_le (by simp)
  rw [spinor_rawLaplacian_eq_fixed_frame_trace s c a (f v) hcover σ hσ, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sub, map_sub]
  apply congrArg₂ (· - ·)
  · have hZ : ContMDiffAt I I.tangent 1 (T% (Z i)) (f v) :=
      ((c.contMDiffOn_frameColumn a i).contMDiffAt
        ((c.cover a).isOpen.mem_nhds hcover)).of_le (by simp)
    have hrelated : ∀ᶠ w in 𝓝 v,
        mfderiv 𝓘(ℝ, TangentSpace I p) I f w
          ((tangentSpaceModelContinuousLinearEquiv
            (I := 𝓘(ℝ, TangentSpace I p)) w).symm (W i w)) = Z i (f w) := by
      filter_upwards [hU.isOpen.mem_nhds hv] with w hw
      exact hU.mfderiv_riemannianExp_mpullback hw (Z i)
    have h := chartGauge_covariantDerivative_field_twice s.spinConnection e hf hσ hZ he
      (W i) hrelated P hP (W i v)
    rw [hrelated.self_of_nhds] at h
    exact h
  · let X := s.tangentMetricConnection (Z i) (f v) (Z i (f v))
    have h := chartGauge_covariantDerivative s.spinConnection e
      (hf.mdifferentiableAt one_ne_zero) (hσ.mdifferentiableAt (by norm_num)) he P
      (hP.differentiableAt (by norm_num)) ((mfderiv 𝓘(ℝ, TangentSpace I p) I f v).inverse X)
    change (P v).symm (e.continuousLinearMapAt ℝ (f v)
      (s.spinConnection σ (f v) ((mfderiv 𝓘(ℝ, TangentSpace I p) I f v)
        ((mfderiv 𝓘(ℝ, TangentSpace I p) I f v).inverse X)))) = _ at h
    rw [(hU.isInvertible_mfderiv_riemannianExp hv).self_apply_inverse] at h
    exact h

end Smoothability.SpinSpinCCompatibility

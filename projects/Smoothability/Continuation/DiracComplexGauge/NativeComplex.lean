import Continuation.DiracComplexGauge.ComplexLift
import Continuation.DiracNativeRadialGauge.NativeRadial
import Continuation.DiracRadialGaugeSymmetry.NativeTrace

/-! Smooth complex coefficients of the same original spinor gauge. -/
noncomputable section
open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (s : TangentSpinLift I M)
private local instance spinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance spinorSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance spinorChartMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff

/-- The original smooth spinor gauge admits smooth complex coefficients whenever its
nearby values are complex. The actual restriction, both traces and derivative are retained. -/
theorem exists_smooth_complex_spinor_gauge :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U : Set (TangentSpace I p)}, IsNormalDomain I M p U →
    ∀ P : TangentSpace I p → S ≃L[ℝ] S,
      ContDiffAt ℝ ∞ (fun v => (P v).toContinuousLinearMap) 0 →
      let e := s.spinorConnectionChart p
      let f := riemannianExp I M p
      let A := gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P
      (∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ X : TangentSpace I p, ∃ C : S →L[ℂ] S,
        C.restrictScalars ℝ = A v X ∧ Matrix.trace (LinearMap.toMatrix' C.toLinearMap) = 0 ∧
          Matrix.trace (PositiveCliffordQuaternionic.chirality *
            LinearMap.toMatrix' C.toLinearMap) = 0) →
      ∃ D : TangentSpace I p → TangentSpace I p →L[ℝ] S →L[ℂ] S,
        ContDiffAt ℝ ∞ D 0 ∧
        (∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ X : TangentSpace I p,
          (D v X).restrictScalars ℝ = A v X) ∧
        (∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ X : TangentSpace I p,
          Matrix.trace (LinearMap.toMatrix' (D v X).toLinearMap) = 0 ∧
          Matrix.trace (PositiveCliffordQuaternionic.chirality *
            LinearMap.toMatrix' (D v X).toLinearMap) = 0) ∧
        ∀ X Y : TangentSpace I p, (fderiv ℝ D 0 X Y).restrictScalars ℝ =
          fderiv ℝ A 0 X Y := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U hU P hP hcomplex
  let e := s.spinorConnectionChart p
  let f := riemannianExp I M p
  let A := gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P
  have hf : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ f 0 :=
    (contMDiffOn_riemannianExp p).contMDiffAt
      ((isOpen_expDomain (I := I) (M := M) p).mem_nhds (hU.subset_expDomain hU.zero_mem))
  have he : f 0 ∈ e.baseSet := by
    rw [show f 0 = p from riemannianExp_zero p]
    exact s.smoothFrameLiftCover.mem_cover p
  have hA : ContDiffAt ℝ ∞ A 0 := contDiffAt_gaugeTransformConnectionForm
    (contDiffAt_chartConnectionForm s.spinConnection s.spinConnection_contMDiff e hf he)
    (by simpa only [ENat.coe_top_add_one] using hP)
  obtain ⟨D, hD, hreal⟩ := ContinuousLinearMap.exists_contDiffAt_complex_oneForm hA
    (hcomplex.mono fun v hv X => by obtain ⟨C, hC, _⟩ := hv X; exact ⟨C, hC⟩)
  refine ⟨D, hD, hreal, ?_, ?_⟩
  · filter_upwards [hcomplex, hreal] with v hv hr
    intro X
    obtain ⟨C, hC, htr, hstr⟩ := hv X
    have hDC : D v X = C := by
      apply ContinuousLinearMap.ext
      intro u
      exact congrArg (fun T : S →L[ℝ] S => T u) ((hr X).trans hC.symm)
    rw [hDC]
    exact ⟨htr, hstr⟩
  · exact ContinuousLinearMap.fderiv_complex_oneForm_restrictScalars
      (hD.differentiableAt (by simp)) hreal

end Smoothability.TangentSpinLift

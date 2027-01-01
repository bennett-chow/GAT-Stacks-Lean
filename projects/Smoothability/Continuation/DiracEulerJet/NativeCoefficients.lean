import Continuation.DiracEulerJet.ComplexMap
import Continuation.DiracEulerJet.GaugeCoordinates
import Continuation.DiracGaugeTrace.FrameComplex

/-! Smooth complex matrices of the original spinor coefficient family. -/
noncomputable section
open Bundle Filter IndexTheory.Index
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
private abbrev spinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
attribute [local instance] spinorNorm
private abbrev spinorSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
attribute [local instance] spinorSpace
private abbrev spinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
attribute [local instance] spinorComplexSpace
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance spinorComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
private local instance spinorChartMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

/-- Smooth original spinor coefficients have smooth complex matrix germs in the
same supplied smooth complex gauge, with their real coordinates fixed exactly. -/
theorem exists_smooth_complex_spinor_coefficients
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : M) {f : V → M} {x : V} (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x)
    (he : f x ∈ s.smoothFrameLiftCover.cover p)
    (B : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y)
    (hB : ∀ u : s.spinorCore.Fiber p, ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => (⟨y, B y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) (f x))
    (P : V → S ≃L[ℝ] S)
    (hP : ContDiffAt ℝ ∞ (fun v => (P v).toContinuousLinearMap) x)
    (hcomplex : ∀ᶠ v in 𝓝 x, ∃ Q : S ≃L[ℂ] S, Q.restrictScalars ℝ = P v) :
    let e := s.spinorConnectionChart p
    ∃ C : V → S →L[ℂ] S, ContDiffAt ℝ ∞ C x ∧
      ∀ᶠ v in 𝓝 x, (C v).restrictScalars ℝ = (P v).symm.toContinuousLinearMap.comp
        ((e.continuousLinearMapAt ℝ (f v)).comp
          (((B (f v)).restrictScalars ℝ).comp (e.symmL ℝ p))) := by
  let e := s.spinorConnectionChart p
  let T : ∀ y, S →L[ℝ] s.spinorCore.Fiber y :=
    fun y => (B y).restrictScalars ℝ |>.comp (e.symmL ℝ p)
  have hT (u : S) : ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => (⟨y, T y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) (f x) :=
    hB (e.symmL ℝ p u)
  have hcoords := contDiffAt_gaugeFrameCoordinates e hf he T hT P hP
  apply ContinuousLinearMap.exists_contDiffAt_complexLinearMap hcoords
  have hevent : ∀ᶠ v in 𝓝 x, f v ∈ e.baseSet :=
    hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)
  filter_upwards [hcomplex, hevent] with v hv hev
  obtain ⟨Q, hQ⟩ := hv
  let e₀ := e.continuousLinearEquivAt ℂ p (s.smoothFrameLiftCover.mem_cover p)
  let eᵥ := e.continuousLinearEquivAt ℂ (f v) hev
  refine ⟨Q.symm.toContinuousLinearMap.comp
    (eᵥ.toContinuousLinearMap.comp ((B (f v)).comp e₀.symm.toContinuousLinearMap)), ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  have hQi (w : S) : Q.symm w = (P v).symm w := by
    have ha (z : S) : Q z = P v z := congrArg (fun L : S ≃L[ℝ] S => L z) hQ
    apply Q.injective
    rw [Q.apply_symm_apply, ha, (P v).apply_symm_apply]
  have he₀ : e₀.symm u = e.symmL ℝ p u :=
    (e.symmL_apply (s.smoothFrameLiftCover.mem_cover p) u).symm
  have heᵥ (w : s.spinorCore.Fiber (f v)) :
      eᵥ w = e.continuousLinearMapAt ℝ (f v) w :=
    (e.continuousLinearMapAt_apply_of_mem ℝ hev w).symm
  change Q.symm (eᵥ (B (f v) (e₀.symm u))) =
    (P v).symm (e.continuousLinearMapAt ℝ (f v) (B (f v) (e.symmL ℝ p u)))
  rw [hQi, he₀, heᵥ]

end Smoothability.TangentSpinLift

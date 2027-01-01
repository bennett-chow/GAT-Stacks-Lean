import Continuation.DiracAlongCurve.AlongCurve
import Smoothability.Topology.TangentSpinConnectionHermitian

/-! # The original spinor connection along curves

The generic connection form is identified with the original lifted Spin coefficient.
All fibers, charts, norms and the covariant derivative are the existing ones.
-/

noncomputable section
open Bundle Filter Set TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

private local instance spinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance spinorRealSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorRealVector :
    VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance spinorChartMem (a :
    M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

/-- The generic connection form in an actual spinor chart is the original complex-linear
lifted Spin coefficient, viewed on its original real normed model. -/
theorem spinConnection_connectionForm (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (X : TangentSpace I x) (v : S) :
    s.spinConnection.connectionForm (s.spinorConnectionChart a) x X v =
      s.smoothFrameLiftCover.spinConnectionLocal a x hx X v := by
  let e := s.spinorConnectionChart a
  let σ := fun y => e.symmL ℝ y v
  have hσ : ContMDiffAt I (I.prod 𝓘(ℝ, S)) 1
      (fun y => (⟨y, σ y⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) x := by
    rw [e.contMDiffAt_section_iff hx]
    apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy]
    exact e.continuousLinearMapAt_symmL hy v
  have hd : HasMFDerivAt I 𝓘(ℝ, S)
      (fun y => e.continuousLinearMapAt ℝ y (σ y)) x 0 := by
    apply (hasMFDerivAt_const (I := I) (c := v) (x := x)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact e.continuousLinearMapAt_symmL hy v
  have hσd := hσ.mdifferentiableAt (by simp)
  rw [CovariantDerivative.connectionForm_apply s.spinConnection e hx,
    s.spinConnection_eq_inChart a x hx σ hσd,
    s.spinConnectionInChart_apply a x hx σ hσd X,
    e.continuousLinearMapAt_symmL hx]
  rw [mvfderiv, hd.mfderiv]
  simp only [ContinuousLinearMap.comp_zero, zero_apply, zero_add]
  rw [e.continuousLinearMapAt_symmL hx]

/-- Skew-Hermitian compatibility follows from the original Spin representation. -/
theorem spinConnection_connectionForm_hermitian (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (X : TangentSpace I x) (v w : S) :
    spinorHermitian
        (s.spinConnection.connectionForm (s.spinorConnectionChart a) x X v) w +
      spinorHermitian v
        (s.spinConnection.connectionForm (s.spinorConnectionChart a) x X w) = 0 := by
  rw [s.spinConnection_connectionForm a x hx X v,
    s.spinConnection_connectionForm a x hx X w]
  exact s.smoothFrameLiftCover.spinConnectionLocal_hermitian a x hx X v w

/-- The derivative along a curve has the original lifted coefficient in every genuine
spinor chart containing the base point. The curve can cross charts away from that point. -/
theorem spinConnection_derivAlongWithin_coord (a : M) {γ : ℝ → M}
    {Z : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {J : Set ℝ} {t : ℝ}
    (ht : γ t ∈ s.smoothFrameLiftCover.cover a)
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J t) :
    (s.spinorConnectionChart a).continuousLinearMapAt ℝ (γ t)
        (s.spinConnection.derivAlongWithin γ Z J t) =
      derivWithin (fun r =>
        (s.spinorConnectionChart a).continuousLinearMapAt ℝ (γ r) (Z r)) J t +
      s.smoothFrameLiftCover.spinConnectionLocal a (γ t) ht
        (mfderivWithin 𝓘(ℝ, ℝ) I γ J t ((NormedSpace.fromTangentSpace t).symm 1))
        ((s.spinorConnectionChart a).continuousLinearMapAt ℝ (γ t) (Z t)) := by
  rw [s.spinConnection.derivAlongWithin_coord (s.spinorConnectionChart a) ht hZ,
    s.spinConnection_connectionForm a (γ t) ht]

end Smoothability.TangentSpinLift

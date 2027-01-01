import Continuation.SpinCCompatibility.ChiralBundleSmooth
import Continuation.SpinCCompatibility.TangentFormsDescent
import Continuation.SpinCCompatibility.Donor.NativeChiralRestriction4
import Smoothability.Topology.TangentChiralDirac

/-! # Compatibility of the actual native connections and chiral Dirac operators -/

noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
open PositiveCliffordQuaternionic
open Spin4.BundleSquareTransport4.Helpers
local notation "S" => Fin 4 → ℂ
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance NativeChiralCompatibility_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance NativeChiralCompatibility_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance NativeChiralCompatibility_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance NativeChiralCompatibility_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance NativeChiralCompatibility_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance NativeChiralCompatibility_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance NativeChiralCompatibility_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance NativeChiralCompatibility_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance NativeChiralCompatibility_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance NativeChiralCompatibility_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance NativeChiralCompatibility_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance NativeChiralCompatibility_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance NativeChiralCompatibility_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance NativeChiralCompatibility_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance NativeChiralCompatibility_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance

/-- Chiral inclusion is the literal subtype inclusion in the original section charts. -/
theorem originalChiralCoordinates_inclusion (r : ℂ) (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ : (s.chiralSpinorCore r).Fiber x) :
    originalCoordinates s a x (s.chiralSpinorInclusion r ⟨x, ψ⟩).2 =
      (originalChiralCoordinates s r a x ψ : S) := by
  have h := congrArg Prod.snd (cechRepresentationTrivializationOfSection_map
    s.cover s.spinTransitions s.spinCocycle s.isCover (spinEigenspaceRepresentation r)
    spinLinearRepresentation (s.smoothFrameLiftCover.cover a)
    (s.smoothFrameLiftCover.localSection a) (s.smoothFrameLiftCover.localSection_proj a)
    (s.chiralSpinorInclusion r) (fun z => (z : S))
    (fun z w => s.chiralSpinorInclusion_evaluation r
      (s.smoothFrameLiftCover.localSection a z) w) ⟨x, ψ⟩ hx)
  have hfull := Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ)
    (s.spinorConnectionChart a) hx
    (show s.spinorCore.Fiber x from (s.chiralSpinorInclusion r ⟨x, ψ⟩).2)
  have hchiral := Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ)
    (originalChiralChart s r a) hx ψ
  exact hfull.trans (h.trans (congrArg (fun z : E(r) => (z : S)) hchiral.symm))

/-- The actual chiral fiber equivalence agrees with the full original inclusion coordinates. -/
theorem chiralFiberEquiv_coe (r : ℂ) (x : M) (ψ : (s.chiralSpinorCore r).Fiber x) :
    (chiralFiberEquiv s r x ψ : Spin4.SpinorFiber) =
      modelEquiv (originalCoordinates s x x (s.chiralSpinorInclusion r ⟨x, ψ⟩).2) := by
  rw [chiralFiberEquiv_apply,
    originalChiralCoordinates_inclusion s r x x (s.smoothFrameLiftCover.mem_cover x)]
  rfl

/-- The native positive donor connection is the original covariant derivative
under the actual bundle map, on differentiable sections. -/
theorem positiveConnection_native (ψ : ∀ y, (s.chiralSpinorCore 1).Fiber y)
    (x : M) (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E(1)))
      (fun y => TotalSpace.mk' E(1) y (ψ y)) x) (v : TangentSpace I x) :
    ((show Spin4.positiveSpinors from
      (spinCConnectionForms s.smoothFrameLiftCover).positiveCovariantDerivative
        (fun y => positiveFiberEquiv s y (ψ y)) x v) : Spin4.SpinorFiber) =
      modelEquiv (originalCoordinates s x x
        (s.spinConnection (fun y => (s.chiralSpinorInclusion 1 ⟨y, ψ y⟩).2) x v)) := by
  let C := spinCCocycle s.smoothFrameLiftCover
  let A := spinCConnectionForms s.smoothFrameLiftCover
  let φ : ∀ y, s.spinorCore.Fiber y := fun y => (s.chiralSpinorInclusion 1 ⟨y, ψ y⟩).2
  let t : ∀ y, C.positiveCore.Fiber y := fun y => positiveFiberEquiv s y (ψ y)
  let q : M → Spin4.positiveSpinors := Spin4.coreChartCoordinates C.positiveRealCore x t
  have hx := s.smoothFrameLiftCover.mem_cover x
  have hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (φ y)) x :=
    (s.contMDiff_positiveSpinorInclusion.mdifferentiableAt (by simp)).comp x hψ
  have ht := mdifferentiableAt_positiveSection s ψ x hψ
  have hq : MDifferentiableAt I 𝓘(ℝ, Spin4.positiveSpinors) q x :=
    Spin4.mdifferentiableAt_coreChartCoordinates C.positiveRealCore ht x hx
  have he : (fun y => (q y : Spin4.SpinorFiber)) =ᶠ[𝓝 x]
      (fun y => modelEquiv (originalCoordinates s x y (φ y))) := by
    filter_upwards [(s.smoothFrameLiftCover.cover x).isOpen.mem_nhds hx] with y hy
    have h := positiveFiberEquiv_coordinates s x y hy (ψ y)
    change q y = chiralModelEquiv 1 (originalChiralCoordinates s 1 x y (ψ y)) at h
    rw [h, originalChiralCoordinates_inclusion s 1 x y hy]
    rfl
  have hd : (mvfderiv I q x v : Spin4.SpinorFiber) =
      mvfderiv I (fun y => modelEquiv (originalCoordinates s x y (φ y))) x v := by
    have hcomp : HasMFDerivAt I 𝓘(ℝ, Spin4.SpinorFiber)
        (fun y => (q y : Spin4.SpinorFiber)) x
        ((Spin4.positiveSpinors.subtypeL.restrictScalars ℝ).comp (mvfderiv I q x)) :=
      HasMFDerivAt.comp (x := x) (f := q)
        (g := Spin4.positiveSpinors.subtypeL.restrictScalars ℝ)
        (g' := Spin4.positiveSpinors.subtypeL.restrictScalars ℝ)
        (Spin4.positiveSpinors.subtypeL.restrictScalars ℝ).hasMFDerivAt hq.hasMFDerivAt
    rw [mvfderiv_apply_eq_mfderiv_apply
      (fun y => modelEquiv (originalCoordinates s x y (φ y))),
      (hcomp.congr_of_eventuallyEq he.symm).mfderiv]
    rfl
  rw [original_connection_coordinates s x x hx φ hφ v]
  change (mvfderiv I q x v : Spin4.SpinorFiber) +
    (A.positiveForm x x v (id (α := Spin4.positiveSpinors) (t x)) : Spin4.SpinorFiber) = _
  rw [hd, positiveForm_coe, spinCConnectionForms_matrixForm]
  change _ + Spin4.matrixAction (canonicalSpinCMatrix s x x v)
    ((id (α := Spin4.positiveSpinors) (positiveFiberEquiv s x (ψ x))) : Spin4.SpinorFiber) = _
  rw [show ((id (α := Spin4.positiveSpinors) (positiveFiberEquiv s x (ψ x))) : Spin4.SpinorFiber) =
    modelEquiv (originalCoordinates s x x (φ x)) from chiralFiberEquiv_coe s 1 x (ψ x)]

/-- The native negative donor connection is the original covariant derivative
under the actual bundle map, on differentiable sections. -/
theorem negativeConnection_native (ψ : ∀ y, (s.chiralSpinorCore (-1)).Fiber y)
    (x : M) (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E((-1))))
      (fun y => TotalSpace.mk' E((-1)) y (ψ y)) x) (v : TangentSpace I x) :
    ((show Spin4.negativeSpinors from
      (spinCConnectionForms s.smoothFrameLiftCover).negativeCovariantDerivative
        (fun y => negativeFiberEquiv s y (ψ y)) x v) : Spin4.SpinorFiber) =
      modelEquiv (originalCoordinates s x x
        (s.spinConnection (fun y => (s.chiralSpinorInclusion (-1) ⟨y, ψ y⟩).2) x v)) := by
  let C := spinCCocycle s.smoothFrameLiftCover
  let A := spinCConnectionForms s.smoothFrameLiftCover
  let φ : ∀ y, s.spinorCore.Fiber y := fun y => (s.chiralSpinorInclusion (-1) ⟨y, ψ y⟩).2
  let t : ∀ y, C.negativeCore.Fiber y := fun y => negativeFiberEquiv s y (ψ y)
  let q : M → Spin4.negativeSpinors := Spin4.coreChartCoordinates C.negativeRealCore x t
  have hx := s.smoothFrameLiftCover.mem_cover x
  have hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (φ y)) x :=
    (s.contMDiff_negativeSpinorInclusion.mdifferentiableAt (by simp)).comp x hψ
  have ht := mdifferentiableAt_negativeSection s ψ x hψ
  have hq : MDifferentiableAt I 𝓘(ℝ, Spin4.negativeSpinors) q x :=
    Spin4.mdifferentiableAt_coreChartCoordinates C.negativeRealCore ht x hx
  have he : (fun y => (q y : Spin4.SpinorFiber)) =ᶠ[𝓝 x]
      (fun y => modelEquiv (originalCoordinates s x y (φ y))) := by
    filter_upwards [(s.smoothFrameLiftCover.cover x).isOpen.mem_nhds hx] with y hy
    have h := negativeFiberEquiv_coordinates s x y hy (ψ y)
    change q y = chiralModelEquiv (-1) (originalChiralCoordinates s (-1) x y (ψ y)) at h
    rw [h, originalChiralCoordinates_inclusion s (-1) x y hy]
    rfl
  have hd : (mvfderiv I q x v : Spin4.SpinorFiber) =
      mvfderiv I (fun y => modelEquiv (originalCoordinates s x y (φ y))) x v := by
    have hcomp : HasMFDerivAt I 𝓘(ℝ, Spin4.SpinorFiber)
        (fun y => (q y : Spin4.SpinorFiber)) x
        ((Spin4.negativeSpinors.subtypeL.restrictScalars ℝ).comp (mvfderiv I q x)) :=
      HasMFDerivAt.comp (x := x) (f := q)
        (g := Spin4.negativeSpinors.subtypeL.restrictScalars ℝ)
        (g' := Spin4.negativeSpinors.subtypeL.restrictScalars ℝ)
        (Spin4.negativeSpinors.subtypeL.restrictScalars ℝ).hasMFDerivAt hq.hasMFDerivAt
    rw [mvfderiv_apply_eq_mfderiv_apply
      (fun y => modelEquiv (originalCoordinates s x y (φ y))),
      (hcomp.congr_of_eventuallyEq he.symm).mfderiv]
    rfl
  rw [original_connection_coordinates s x x hx φ hφ v]
  change (mvfderiv I q x v : Spin4.SpinorFiber) +
    (A.negativeForm x x v (id (α := Spin4.negativeSpinors) (t x)) : Spin4.SpinorFiber) = _
  rw [hd, negativeForm_coe, spinCConnectionForms_matrixForm]
  change _ + Spin4.matrixAction (canonicalSpinCMatrix s x x v)
    ((id (α := Spin4.negativeSpinors) (negativeFiberEquiv s x (ψ x))) : Spin4.SpinorFiber) = _
  rw [show ((id (α := Spin4.negativeSpinors) (negativeFiberEquiv s x (ψ x))) : Spin4.SpinorFiber) =
    modelEquiv (originalCoordinates s x x (φ x)) from chiralFiberEquiv_coe s (-1) x (ψ x)]

end Smoothability.SpinSpinCCompatibility

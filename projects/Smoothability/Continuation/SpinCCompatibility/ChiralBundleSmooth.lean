import Continuation.SpinCCompatibility.ChiralBundleCompatibility

/-! # Smooth equivalences of the actual positive and negative spinor bundles -/

noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
open PositiveCliffordQuaternionic
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance ChiralBundleSmooth_local_1
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance ChiralBundleSmooth_local_2
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance ChiralBundleSmooth_local_3
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance ChiralBundleSmooth_local_4
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance ChiralBundleSmooth_local_5
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance ChiralBundleSmooth_local_6
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance ChiralBundleSmooth_local_7
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance ChiralBundleSmooth_local_8
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance

local instance ChiralBundleSmooth_local_9
    (a : M) :
    MemTrivializationAtlas ((spinCCocycle s.smoothFrameLiftCover).positiveCore.localTriv a) :=
  ⟨⟨a, rfl⟩⟩

/-- The actual positive total-space map induced by the fiber equivalences. -/
def positiveBundleMap : (s.chiralSpinorCore 1).TotalSpace →
    (spinCCocycle s.smoothFrameLiftCover).positiveCore.TotalSpace :=
  fun p => ⟨p.proj, positiveFiberEquiv s p.proj p.2⟩

/-- Its actual inverse uses the inverse fiber equivalence over the same point. -/
def positiveBundleMapInv : (spinCCocycle s.smoothFrameLiftCover).positiveCore.TotalSpace →
    (s.chiralSpinorCore 1).TotalSpace :=
  fun p => ⟨p.proj, (positiveFiberEquiv s p.proj).symm p.2⟩

theorem positiveBundleMap_left_inv (p : (s.chiralSpinorCore 1).TotalSpace) :
    positiveBundleMapInv s (positiveBundleMap s p) = p := by
  cases p with
  | mk x ψ =>
    exact congrArg (fun v => (⟨x, v⟩ : (s.chiralSpinorCore 1).TotalSpace))
      ((positiveFiberEquiv s x).symm_apply_apply ψ)

theorem positiveBundleMap_right_inv
    (p : (spinCCocycle s.smoothFrameLiftCover).positiveCore.TotalSpace) :
    positiveBundleMap s (positiveBundleMapInv s p) = p := by
  cases p with
  | mk x ψ =>
    exact congrArg (fun v =>
      (⟨x, v⟩ : (spinCCocycle s.smoothFrameLiftCover).positiveCore.TotalSpace))
      ((positiveFiberEquiv s x).apply_symm_apply ψ)

/-- The genuine fiber map is smooth in both original bundle atlases. -/
theorem contMDiff_positiveBundleMap :
    ContMDiff (I.prod 𝓘(ℝ, E(1))) (I.prod 𝓘(ℝ, Spin4.positiveSpinors)) ∞
      (positiveBundleMap s) := by
  apply contMDiff_bundleMap_of_constant_coordinates
    (positiveBundleMap s) (fun _ => rfl) (originalChiralChart s 1)
    (fun a => (spinCCocycle s.smoothFrameLiftCover).positiveCore.localTriv a)
    (fun x => ⟨x, s.smoothFrameLiftCover.mem_cover x⟩) (fun _ => Set.Subset.rfl)
    (fun _ => (chiralModelEquiv 1).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
       ℝ)
  intro a p hp
  have hx : p.proj ∈ s.smoothFrameLiftCover.cover a :=
    (originalChiralChart s 1 a).mem_source.mp hp
  change ((spinCCocycle s.smoothFrameLiftCover).positiveCore.localTriv a
    ⟨p.proj, positiveFiberEquiv s p.proj p.2⟩).2 = _
  rw [positiveFiberEquiv_coordinates s a p.proj hx, originalChiralCoordinates,
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ)
      (originalChiralChart s 1 a) hx]
  rfl

/-- The inverse map is smooth as well, rather than just a fiberwise bijection. -/
theorem contMDiff_positiveBundleMapInv :
    ContMDiff (I.prod 𝓘(ℝ, Spin4.positiveSpinors)) (I.prod 𝓘(ℝ, E(1))) ∞
      (positiveBundleMapInv s) := by
  apply contMDiff_bundleMap_of_constant_coordinates
    (positiveBundleMapInv s) (fun _ => rfl)
    (fun a => (spinCCocycle s.smoothFrameLiftCover).positiveCore.localTriv a)
    (originalChiralChart s 1)
    (fun x => ⟨x, s.smoothFrameLiftCover.mem_cover x⟩) (fun _ => Set.Subset.rfl)
    (fun _ =>
      (chiralModelEquiv 1).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
       ℝ)
  intro a p hp
  have hx : p.proj ∈ s.smoothFrameLiftCover.cover a := hp
  have h := positiveFiberEquiv_coordinates s a p.proj hx
    ((positiveFiberEquiv s p.proj).symm p.2)
  rw [ContinuousLinearEquiv.apply_symm_apply, originalChiralCoordinates,
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ)
      (originalChiralChart s 1 a) hx] at h
  exact (LinearEquiv.eq_symm_apply (chiralModelEquiv 1)).mpr h.symm

/-- Differentiability of an actual section transfers to the donor's actual bundle. -/
theorem mdifferentiableAt_positiveSection (ψ : ∀ y, (s.chiralSpinorCore 1).Fiber y)
    (x : M) (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E(1)))
      (fun y => TotalSpace.mk' E(1) y (ψ y)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, Spin4.positiveSpinors))
      (fun y => TotalSpace.mk' Spin4.positiveSpinors y (positiveFiberEquiv s y (ψ y))) x :=
  ((contMDiff_positiveBundleMap s).mdifferentiableAt (by simp)).comp x hψ

local instance ChiralBundleSmooth_local_10
    (a : M) :
    MemTrivializationAtlas ((spinCCocycle s.smoothFrameLiftCover).negativeCore.localTriv a) :=
  ⟨⟨a, rfl⟩⟩

/-- The actual negative total-space map induced by the fiber equivalences. -/
def negativeBundleMap : (s.chiralSpinorCore (-1)).TotalSpace →
    (spinCCocycle s.smoothFrameLiftCover).negativeCore.TotalSpace :=
  fun p => ⟨p.proj, negativeFiberEquiv s p.proj p.2⟩

/-- Its actual inverse uses the inverse fiber equivalence over the same point. -/
def negativeBundleMapInv : (spinCCocycle s.smoothFrameLiftCover).negativeCore.TotalSpace →
    (s.chiralSpinorCore (-1)).TotalSpace :=
  fun p => ⟨p.proj, (negativeFiberEquiv s p.proj).symm p.2⟩

theorem negativeBundleMap_left_inv (p : (s.chiralSpinorCore (-1)).TotalSpace) :
    negativeBundleMapInv s (negativeBundleMap s p) = p := by
  cases p with
  | mk x ψ =>
    exact congrArg (fun v => (⟨x, v⟩ : (s.chiralSpinorCore (-1)).TotalSpace))
      ((negativeFiberEquiv s x).symm_apply_apply ψ)

theorem negativeBundleMap_right_inv
    (p : (spinCCocycle s.smoothFrameLiftCover).negativeCore.TotalSpace) :
    negativeBundleMap s (negativeBundleMapInv s p) = p := by
  cases p with
  | mk x ψ =>
    exact congrArg (fun v =>
      (⟨x, v⟩ : (spinCCocycle s.smoothFrameLiftCover).negativeCore.TotalSpace))
      ((negativeFiberEquiv s x).apply_symm_apply ψ)

/-- The genuine fiber map is smooth in both original bundle atlases. -/
theorem contMDiff_negativeBundleMap :
    ContMDiff (I.prod 𝓘(ℝ, E((-1)))) (I.prod 𝓘(ℝ, Spin4.negativeSpinors)) ∞
      (negativeBundleMap s) := by
  apply contMDiff_bundleMap_of_constant_coordinates
    (negativeBundleMap s) (fun _ => rfl) (originalChiralChart s (-1))
    (fun a => (spinCCocycle s.smoothFrameLiftCover).negativeCore.localTriv a)
    (fun x => ⟨x, s.smoothFrameLiftCover.mem_cover x⟩) (fun _ => Set.Subset.rfl)
    (fun _ => (chiralModelEquiv (-1)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
       ℝ)
  intro a p hp
  have hx : p.proj ∈ s.smoothFrameLiftCover.cover a :=
    (originalChiralChart s (-1) a).mem_source.mp hp
  change ((spinCCocycle s.smoothFrameLiftCover).negativeCore.localTriv a
    ⟨p.proj, negativeFiberEquiv s p.proj p.2⟩).2 = _
  rw [negativeFiberEquiv_coordinates s a p.proj hx, originalChiralCoordinates,
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ)
      (originalChiralChart s (-1) a) hx]
  rfl

/-- The inverse map is smooth as well, rather than just a fiberwise bijection. -/
theorem contMDiff_negativeBundleMapInv :
    ContMDiff (I.prod 𝓘(ℝ, Spin4.negativeSpinors)) (I.prod 𝓘(ℝ, E((-1)))) ∞
      (negativeBundleMapInv s) := by
  apply contMDiff_bundleMap_of_constant_coordinates
    (negativeBundleMapInv s) (fun _ => rfl)
    (fun a => (spinCCocycle s.smoothFrameLiftCover).negativeCore.localTriv a)
    (originalChiralChart s (-1))
    (fun x => ⟨x, s.smoothFrameLiftCover.mem_cover x⟩) (fun _ => Set.Subset.rfl)
    (fun _ =>
      (chiralModelEquiv (-1)).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
       ℝ)
  intro a p hp
  have hx : p.proj ∈ s.smoothFrameLiftCover.cover a := hp
  have h := negativeFiberEquiv_coordinates s a p.proj hx
    ((negativeFiberEquiv s p.proj).symm p.2)
  rw [ContinuousLinearEquiv.apply_symm_apply, originalChiralCoordinates,
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ)
      (originalChiralChart s (-1) a) hx] at h
  exact (LinearEquiv.eq_symm_apply (chiralModelEquiv (-1))).mpr h.symm

/-- Differentiability of an actual section transfers to the donor's actual bundle. -/
theorem mdifferentiableAt_negativeSection (ψ : ∀ y, (s.chiralSpinorCore (-1)).Fiber y)
    (x : M) (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E((-1))))
      (fun y => TotalSpace.mk' E((-1)) y (ψ y)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, Spin4.negativeSpinors))
      (fun y => TotalSpace.mk' Spin4.negativeSpinors y (negativeFiberEquiv s y (ψ y))) x :=
  ((contMDiff_negativeBundleMap s).mdifferentiableAt (by simp)).comp x hψ

end Smoothability.SpinSpinCCompatibility

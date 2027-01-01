/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorHermitian
public import Smoothability.Topology.TangentSpinConnectionChart

/-! # Smoothness of the Hermitian pairing in the original spinor atlas

The proof uses the constructed smooth principal-section charts. It does not
claim smoothness of the stored coordinates in the original continuous core.
-/

public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance hermitianRegularityTopologicalAddGroup (x : M) :
    IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance hermitianRegularityRealSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance hermitianRegularityFiberBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
local instance hermitianRegularityRealVectorBundle : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance hermitianRegularitySmoothVectorBundle :
    ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I := s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The selected SMOOTH principal-section chart preserves the same original
Hermitian form on its actual domain. -/
theorem spinorHermitianFiber_connectionChart (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ φ : s.spinorCore.Fiber x) :
    spinorHermitian (s.spinorConnectionChart a ⟨x, ψ⟩).2
      (s.spinorConnectionChart a ⟨x, φ⟩).2 = s.spinorHermitianFiber x ψ φ := by
  let c := s.smoothFrameLiftCover
  change spinorHermitian
    ((cechRepresentationTrivializationOfSection s.cover s.spinTransitions s.spinCocycle
      s.isCover spinLinearRepresentation (c.cover a) (c.localSection a)
      (c.localSection_proj a)) ⟨x, ψ⟩).2
    ((cechRepresentationTrivializationOfSection s.cover s.spinTransitions s.spinCocycle
      s.isCover spinLinearRepresentation (c.cover a) (c.localSection a)
      (c.localSection_proj a)) ⟨x, φ⟩).2 = _
  rw [cechRepresentationTrivializationOfSection_apply _ _ _ _ _ _ _ _ _ hx,
    cechRepresentationTrivializationOfSection_apply _ _ _ _ _ _ _ _ _ hx]
  exact spinorHermitian_spinLinearRepresentation _ ψ φ

private theorem contDiff_pairing :
    ContDiff ℝ ∞ (fun p : S × S => spinorHermitian p.1 p.2) := by
  change ContDiff ℝ ∞ (fun p : S × S => ∑ i : Fin 4, star (p.1 i) * p.2 i)
  apply ContDiff.sum
  intro i _
  have hi := contDiff_apply (n := ∞) ℝ (fun _ : Fin 4 => ℂ) i
  exact (Complex.conjCLE.contDiff.comp (hi.comp contDiff_fst)).mul (hi.comp contDiff_snd)

/-- Smooth native sections give a smooth scalar pairing at the point. All
coordinate regularity is derived in the constructed original smooth atlas. -/
theorem contMDiffAt_spinorHermitianFiber (ψ φ : ∀ y, s.spinorCore.Fiber y) (x : M)
    (hψ : ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (ψ y)) x)
    (hφ : ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (φ y)) x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => s.spinorHermitianFiber y (ψ y) (φ y)) x := by
  have hp := (contMDiffAt_section x).mp hψ
  have hq := (contMDiffAt_section x).mp hφ
  have hh := contDiff_pairing.comp_contMDiffAt (hp.prodMk_space hq)
  apply hh.congr_of_eventuallyEq
  filter_upwards [(s.smoothFrameLiftCover.cover x).isOpen.mem_nhds
    (s.smoothFrameLiftCover.mem_cover x)] with y hy
  exact (s.spinorHermitianFiber_connectionChart x y hy (ψ y) (φ y)).symm

/-- The literal positive Hermitian bundle pairing is smooth on smooth original sections. -/
theorem contMDiff_spinorHermitianFiber (ψ φ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (φ y))) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => s.spinorHermitianFiber y (ψ y) (φ y)) :=
  fun x => s.contMDiffAt_spinorHermitianFiber ψ φ x (hψ x) (hφ x)

end Smoothability.TangentSpinLift

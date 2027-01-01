/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorH1Green

/-! # Reducing the original weak kernel to genuine intrinsic H1 reconstruction -/
public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)
local instance kernelReductionBundle : FiberBundle (Fin 4 → ℂ) s.spinorCore.Fiber :=
  s.spinorSmoothAtlas

/-- For an element ALREADY in the original intrinsic H1, native Dirac
annihilation of its original L2 image is exactly the kernel condition.
This uses original completed Green and native L2 density; it does not assert
that an arbitrary original L2 annihilator has such an H1 preimage. -/
theorem spinorH1Dirac_eq_zero_iff_native_annihilator (v : s.SpinorH1) :
    s.spinorH1Dirac v = 0 ↔
      ∀ ψ : s.SmoothSpinorH1,
        inner ℂ (s.spinorH1Dirac (s.spinorH1Embedding ψ)) (s.spinorH1ToL2 v) = 0 := by
  constructor
  · intro hv ψ
    rw [s.spinorH1Dirac_green, hv, inner_zero_right]
  · intro hv
    have hnative (ζ : s.SmoothSpinorL2) :
        inner ℂ (s.spinorL2Embedding ζ) (s.spinorH1Dirac v) = 0 := by
      let ψ : s.SmoothSpinorH1 := s.toSpinorSection ζ
      have h := hv ψ
      rw [s.spinorH1Dirac_green, s.spinorH1ToL2_embedding] at h
      exact h
    have hall (z : s.SpinorL2) : inner ℂ z (s.spinorH1Dirac v) = 0 := by
      refine s.denseRange_spinorL2Embedding.induction_on z
        (isClosed_eq (by fun_prop) continuous_const) hnative
    exact inner_self_eq_zero.mp (hall (s.spinorH1Dirac v))

end Smoothability.TangentSpinLift

/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorH1Completion
public import Smoothability.Topology.TangentSpinorGreen

/-! # The original Green identity on the intrinsic H1 completion -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)

local instance h1GreenBundle : FiberBundle (Fin 4 → ℂ) s.spinorCore.Fiber :=
  s.spinorSmoothAtlas

/-- Density and the proved bounded maps extend the original Green identity to
all intrinsic H1 elements. No maximal adjoint-domain identification is claimed. -/
theorem spinorH1Dirac_green (u v : s.SpinorH1) :
    inner ℂ (s.spinorH1Dirac u) (s.spinorH1ToL2 v) =
      inner ℂ (s.spinorH1ToL2 u) (s.spinorH1Dirac v) := by
  refine s.denseRange_spinorH1Embedding.induction_on₂
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ u v
  intro ψ φ
  rw [s.spinorH1Dirac_embedding, s.spinorH1ToL2_embedding,
    s.spinorH1ToL2_embedding, s.spinorH1Dirac_embedding,
    s.inner_spinorL2Embedding, s.inner_spinorL2Embedding]
  exact s.integral_spinorDirac_green _ _
    (s.toH1SpinorSection ψ).contMDiff (s.toH1SpinorSection φ).contMDiff

end Smoothability.TangentSpinLift

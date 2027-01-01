/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorRoughGreen
public import Smoothability.Topology.TangentSpinorH1Completion

/-! # Faithfulness of the original intrinsic H1 realization in original L2 -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)
local instance faithfulH1Bundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas

/-- The original intrinsic H1 completion loses no vector under its already
constructed identity into original L2. The proof uses the derived smooth
rough-Laplacian test representatives and two genuine H1 density arguments. -/
theorem spinorH1ToL2_injective : Function.Injective s.spinorH1ToL2 := by
  have hker (u : s.SpinorH1) (hu : s.spinorH1ToL2 u = 0) : u = 0 := by
    have htest (φ : s.SmoothSpinorH1) : inner ℂ u (s.spinorH1Embedding φ) = 0 := by
      let Φ := s.toH1SpinorSection φ
      let P : s.SmoothSpinorL2 :=
        ⟨s.spinorRoughLaplacian Φ Φ.contMDiff, s.contMDiff_spinorRoughLaplacian Φ Φ.contMDiff⟩
      let z := s.spinorL2Embedding (s.smoothSpinorH1ToL2 φ) + s.spinorL2Embedding P
      have hid (v : s.SpinorH1) :
          inner ℂ v (s.spinorH1Embedding φ) = inner ℂ (s.spinorH1ToL2 v) z := by
        refine s.denseRange_spinorH1Embedding.induction_on v
          (isClosed_eq (by fun_prop) (by fun_prop)) ?_
        intro ψ
        rw [s.inner_spinorH1Embedding, s.spinorH1ToL2_embedding]
        change inner ℂ (s.smoothSpinorH1ToL2 ψ) (s.smoothSpinorH1ToL2 φ) + _ =
          inner ℂ (s.spinorL2Embedding (s.smoothSpinorH1ToL2 ψ))
            (s.spinorL2Embedding (s.smoothSpinorH1ToL2 φ) + s.spinorL2Embedding P)
        rw [inner_add_right, s.spinorL2Embedding.inner_map_map, s.inner_spinorL2Embedding]
        congr 1
        exact s.integral_spinorGradientHermitian_roughLaplacian
          (s.toH1SpinorSection ψ) Φ (s.toH1SpinorSection ψ).contMDiff Φ.contMDiff
      rw [hid u, hu, inner_zero_left]
    have horth (v : s.SpinorH1) : inner ℂ u v = 0 := by
      refine s.denseRange_spinorH1Embedding.induction_on v
        (isClosed_eq (by fun_prop) continuous_const) htest
    exact inner_self_eq_zero.mp (horth u)
  intro u v huv
  apply sub_eq_zero.mp
  exact hker (u - v) (by rw [map_sub, huv, sub_self])

end Smoothability.TangentSpinLift

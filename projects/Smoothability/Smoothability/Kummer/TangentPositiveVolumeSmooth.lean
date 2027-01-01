/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.UnitaryTangentCocycle
public import Smoothability.Topology.ComplexAlternatingEvaluation
public import Smoothability.Topology.ComplexPositivePhase

/-! # Smooth positive-volume frames of the actual Kummer tangent bundle -/

public section
open Bundle
open scoped Manifold ContDiff
namespace Smoothability.Kummer
local notation "IC" => 𝓘(ℂ, ℂ × ℂ)
local notation "IR" => 𝓘(ℝ, ℂ × ℂ)

/-- The actual holomorphic volume evaluated on the orthonormal frame is real smooth. -/
theorem surfaceTangentOrthonormalVolume_contMDiffOn (a : Surface) :
    ContMDiffOn IR 𝓘(ℝ, ℂ) ∞ (surfaceTangentOrthonormalVolume a)
      (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet := by
  apply contMDiffOn_complexBundleAlternating_eval (F := ℂ × ℂ) (IB := IR)
  · intro x hx
    have hh := surfaceVolumeForm_isHolomorphic.contMDiffOn x hx
    rw [contMDiffWithinAt_iff] at hh ⊢
    exact ⟨hh.1, hh.2.restrict_scalars ℝ⟩
  · exact surfaceTangentOrthonormalFrame_contMDiffOn a

/-- Phase normalization preserves real smoothness on every original tangent chart domain. -/
theorem surfaceTangentPositiveVolumeFrame_contMDiffOn (a : Surface) (i : Fin 2) :
    ContMDiffOn IR ((IR).prod IR) ∞
      (fun x => TotalSpace.mk' (ℂ × ℂ) x (surfaceTangentPositiveVolumeFrame a i x))
      (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet := by
  have hp : ContMDiffOn IR 𝓘(ℝ, ℂ) ∞
      (fun x => complexPositivePhase (surfaceTangentOrthonormalVolume a x))
      (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet := by
    intro x hx
    have he := contDiffAt_complexPositivePhase (surfaceTangentOrthonormalVolume a x)
      (surfaceTangentOrthonormalVolume_ne_zero a x hx) (n := ∞)
    exact he.comp_contMDiffWithinAt (f := surfaceTangentOrthonormalVolume a)
      (surfaceTangentOrthonormalVolume_contMDiffOn a x hx)
  fin_cases i
  · simpa [surfaceTangentPositiveVolumeFrame] using surfaceTangentOrthonormalFrame_contMDiffOn a 0
  · simpa [surfaceTangentPositiveVolumeFrame] using contMDiffOn_complex_smul_section hp
      (surfaceTangentOrthonormalFrame_contMDiffOn a 1)

/-- The actual determinant-one unitary transition matrices are smooth over the real base. -/
theorem surfaceTangentUnitaryTransition_contMDiffOn (a b : Surface) :
    ContMDiffOn IR 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞
      (fun x i j => surfaceTangentUnitaryTransition a b x i j)
      ((trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet ∩
        (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet) := by
  apply contMDiffOn_pi_module_iff.mpr
  intro i
  apply contMDiffOn_pi_module_iff.mpr
  intro j
  exact surfaceTangentHermitianCore_contMDiffOn_eval _ _
    ((surfaceTangentPositiveVolumeFrame_contMDiffOn b i).mono Set.inter_subset_right)
    ((surfaceTangentPositiveVolumeFrame_contMDiffOn a j).mono Set.inter_subset_left)

end Smoothability.Kummer

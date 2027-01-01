/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TangentVolumeFrames
public import Smoothability.Topology.BundleVolumeSpecialLinear
public import Smoothability.Topology.ComplexSpecialLinearLifting

/-! # The actual Kummer tangent special-linear cocycle and its covering lift mechanism -/

public section
noncomputable section

open Bundle Set
open scoped Manifold ContDiff MatrixGroups

namespace Smoothability.Kummer

local notation "I" => 𝓘(ℂ, ℂ × ℂ)

/-- The actual tangent transition in determinant-one matrix coordinates. -/
@[expose] def surfaceSpecialLinearTransition (a b : Surface)
    (x : ↥(tangentVolumeFrameDomain a ∩ tangentVolumeFrameDomain b)) : SL(2, ℂ) :=
  bundleVolumeSpecialLinear surfaceVolumeForm surfaceVolumeForm_ne_zero
    (trivializationAt (ℂ × ℂ) (TangentSpace I) a)
    (trivializationAt (ℂ × ℂ) (TangentSpace I) b) x

/-- Its matrix recovers the original tangent operator in the original product basis. -/
theorem surfaceSpecialLinearTransition_toLin (a b : Surface)
    (x : ↥(tangentVolumeFrameDomain a ∩ tangentVolumeFrameDomain b)) :
    Matrix.toLin (Module.Basis.finTwoProd ℂ) (Module.Basis.finTwoProd ℂ)
      (surfaceSpecialLinearTransition a b x : Matrix (Fin 2) (Fin 2) ℂ) =
      (surfaceVolumeTransition a b x).toLinearMap :=
  bundleVolumeSpecialLinear_toLin surfaceVolumeForm surfaceVolumeForm_ne_zero _ _ x

/-- The original tangent matrix cocycle is continuous on every actual overlap. -/
theorem continuous_surfaceSpecialLinearTransition (a b : Surface) :
    Continuous (surfaceSpecialLinearTransition a b) :=
  continuous_bundleVolumeSpecialLinear surfaceVolumeForm surfaceVolumeForm_ne_zero
    surfaceVolumeForm_isHolomorphic.continuous _ _

/-- Each actual tangent chart has identity self-transition. -/
theorem surfaceSpecialLinearTransition_self (a x : Surface)
    (hx : x ∈ tangentVolumeFrameDomain a) :
    surfaceSpecialLinearTransition a a ⟨x, hx, hx⟩ = 1 :=
  bundleVolumeSpecialLinear_self surfaceVolumeForm surfaceVolumeForm_ne_zero _ x hx

/-- Multiplication is the actual tangent cocycle law on triple overlaps. -/
theorem surfaceSpecialLinearTransition_mul (a b c x : Surface)
    (ha : x ∈ tangentVolumeFrameDomain a) (hb : x ∈ tangentVolumeFrameDomain b)
    (hc : x ∈ tangentVolumeFrameDomain c) :
    surfaceSpecialLinearTransition b c ⟨x, hb, hc⟩ *
      surfaceSpecialLinearTransition a b ⟨x, ha, hb⟩ =
      surfaceSpecialLinearTransition a c ⟨x, ha, hc⟩ :=
  bundleVolumeSpecialLinear_mul surfaceVolumeForm surfaceVolumeForm_ne_zero _ _ _ x ha hb hc

/-- For any specified covering representation, a single global group lift simultaneously
lifts all actual tangent overlaps. The covering and representation remain explicit inputs. -/
theorem surfaceSpecialLinearTransition_coveringLift
    {E G : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group G] [TopologicalSpace G] (p : E →ₜ* G) (hp : IsCoveringMap p)
    (f : SL(2, ℂ) →ₜ* G) :
    ∃ F : SL(2, ℂ) →ₜ* E, p.comp F = f ∧
      (∀ a b : Surface, Continuous (fun x => F (surfaceSpecialLinearTransition a b x))) ∧
      (∀ a b c x : Surface, ∀ (ha : x ∈ tangentVolumeFrameDomain a)
        (hb : x ∈ tangentVolumeFrameDomain b) (hc : x ∈ tangentVolumeFrameDomain c),
        F (surfaceSpecialLinearTransition b c ⟨x, hb, hc⟩) *
          F (surfaceSpecialLinearTransition a b ⟨x, ha, hb⟩) =
          F (surfaceSpecialLinearTransition a c ⟨x, ha, hc⟩)) := by
  obtain ⟨F, hF, -⟩ := complexSpecialLinear_existsUnique_coveringHomLift p hp f
  refine ⟨F, hF, fun a b => F.continuous.comp (continuous_surfaceSpecialLinearTransition a b),
    fun a b c x ha hb hc => ?_⟩
  rw [← map_mul F, surfaceSpecialLinearTransition_mul a b c x ha hb hc]

end Smoothability.Kummer

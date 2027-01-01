/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechGaugeTransform
public import Smoothability.Topology.CentralExtensionCechObstruction
import Mathlib.Tactic.Group

/-! # Gauge invariance of the central-extension Čech obstruction -/

public section
noncomputable section
open Topology

namespace Smoothability
variable {X ι A E G : Type*} [TopologicalSpace X]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : ι → Set X) (S : GroupExtension (Multiplicative A) E G)
  (hS : IsEmbedding S.inl) (hc : S.inl.range ≤ Subgroup.center E)
  (g : CechContinuousCochain U G 1) (hg : IsCechOneCocycle U g)
  (l : CechContinuousCochain U E 1)
  (hl : ∀ (a : Fin 2 → ι) (x : cechOverlap U a), S.rightHom (l a x) = g a x)
  (b : CechContinuousCochain U G 0) (k : CechContinuousCochain U E 0)
  (hk : ∀ (a : Fin 1 → ι) (x : cechOverlap U a), S.rightHom (k a x) = b a x)

include hl hk in
omit [IsTopologicalAddGroup A] [TopologicalSpace A] in
/-- Lifting each original local frame change gives lifts of the changed transition functions. -/
theorem cechGaugeTransform_rightHom (a : Fin 2 → ι) (x : cechOverlap U a) :
    S.rightHom (cechGaugeTransform U k l a x) = cechGaugeTransform U b g a x := by
  simp only [cechGaugeTransform_apply, map_mul, map_inv, cechVertexValue, hl, hk]

include hc in
omit [IsTopologicalAddGroup A] in
/-- The actual kernel defect is unchanged by lifted local frame changes. -/
theorem cechLiftDefect_gaugeTransform :
    cechLiftDefect U S hS (cechGaugeTransform U b g)
      (hg.gaugeTransform U b g) (cechGaugeTransform U k l)
      (cechGaugeTransform_rightHom U S g l hl b k hk) = cechLiftDefect U S hS g hg l hl := by
  funext a
  apply ContinuousMap.ext
  intro x
  apply Multiplicative.ofAdd.injective
  apply S.inl_injective
  rw [cechLiftDefect_inl]
  simp only [cechGaugeTransform_pullback]
  let v := cechVertexValue U k a x 2
  let d := S.inl (Multiplicative.ofAdd (cechLiftDefect U S hS g hg l hl a x))
  have hd : v * d = d * v := Subgroup.mem_center_iff.mp (hc ⟨_, rfl⟩) v
  change (v * _ * (cechVertexValue U k a x 1)⁻¹) *
    (cechVertexValue U k a x 1 * _ * (cechVertexValue U k a x 0)⁻¹) *
      (v * _ * (cechVertexValue U k a x 0)⁻¹)⁻¹ = d
  calc
    _ = v * (cechContinuousPullback U (0 : Fin 3).succAbove l a x *
      cechContinuousPullback U (2 : Fin 3).succAbove l a x *
        (cechContinuousPullback U (1 : Fin 3).succAbove l a x)⁻¹) * v⁻¹ := by group
    _ = v * d * v⁻¹ := by rw [← cechLiftDefect_inl U S hS g hg l hl a x]
    _ = d := by rw [hd, mul_inv_cancel_right]

/-- Lifted changes of local frames preserve the class in the actual full Čech complex. -/
theorem cechLiftObstructionClass_gaugeTransform :
    cechLiftObstructionClass U S hS hc (cechGaugeTransform U b g)
      (hg.gaugeTransform U b g) (cechGaugeTransform U k l)
      (cechGaugeTransform_rightHom U S g l hl b k hk) =
        cechLiftObstructionClass U S hS hc g hg l hl := by
  apply congrArg (cechContinuousClass (R := ℤ) U 2)
  apply Subtype.ext
  exact cechLiftDefect_gaugeTransform U S hS hc g hg l hl b k hk

end Smoothability

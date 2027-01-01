/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CentralExtensionCechCocycle
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

/-! # Correcting continuous local lifts by kernel cochains -/

public section
noncomputable section
open Topology

namespace Smoothability

private theorem central_kernel_twist {A E : Type*} [AddCommGroup A] [Group E]
    (i : Multiplicative A →* E) (hc : i.range ≤ Subgroup.center E)
    (a b c : E) (u v w : A) :
    (i (Multiplicative.ofAdd u) * b) * (i (Multiplicative.ofAdd v) * a) *
      (i (Multiplicative.ofAdd w) * c)⁻¹ =
        i (Multiplicative.ofAdd (u - w + v)) * (b * a * c⁻¹) := by
  have hv (z : E) : z * i (Multiplicative.ofAdd v) = i (Multiplicative.ofAdd v) * z :=
    Subgroup.mem_center_iff.mp (hc ⟨Multiplicative.ofAdd v, rfl⟩) z
  have hw (z : E) : z * (i (Multiplicative.ofAdd w))⁻¹ =
      (i (Multiplicative.ofAdd w))⁻¹ * z := by
    rw [← map_inv i]
    exact Subgroup.mem_center_iff.mp (hc ⟨(Multiplicative.ofAdd w)⁻¹, rfl⟩) z
  rw [ofAdd_add, ofAdd_sub, map_mul, map_div, div_eq_mul_inv]
  calc
    _ = i (Multiplicative.ofAdd u) * (b * i (Multiplicative.ofAdd v)) *
        (a * c⁻¹) * (i (Multiplicative.ofAdd w))⁻¹ := by group
    _ = i (Multiplicative.ofAdd u) * (i (Multiplicative.ofAdd v) * b) *
        (a * c⁻¹) * (i (Multiplicative.ofAdd w))⁻¹ := by rw [hv b]
    _ = i (Multiplicative.ofAdd u) *
        ((i (Multiplicative.ofAdd v) * b * a * c⁻¹) * (i (Multiplicative.ofAdd w))⁻¹) := by group
    _ = i (Multiplicative.ofAdd u) *
        ((i (Multiplicative.ofAdd w))⁻¹ * (i (Multiplicative.ofAdd v) * b * a * c⁻¹)) := by rw [hw]
    _ = _ := by group

variable {X ι A E G : Type*} [TopologicalSpace X]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group G] [TopologicalSpace G]
  (U : ι → Set X) (S : GroupExtension (Multiplicative A) E G)
  (hS : IsEmbedding S.inl) (hc : S.inl.range ≤ Subgroup.center E)

/-- Multiply the original lifted transitions by a continuous kernel-valued cochain. -/
@[expose] def cechLiftTwist (b : CechContinuousCochain U A 1)
    (l : CechContinuousCochain U E 1) : CechContinuousCochain U E 1 :=
  fun a => ⟨fun x => S.inl (Multiplicative.ofAdd (b a x)) * l a x,
    (hS.continuous.comp (continuous_ofAdd.comp (b a).continuous)).mul (l a).continuous⟩

omit [IsTopologicalAddGroup A] [TopologicalSpace G] in
/-- Correcting by a kernel cochain preserves the projected transition functions. -/
theorem cechLiftTwist_rightHom (b : CechContinuousCochain U A 1)
    (l : CechContinuousCochain U E 1) (a : Fin 2 → ι) (x : cechOverlap U a) :
    S.rightHom (cechLiftTwist U S hS b l a x) = S.rightHom (l a x) := by
  change S.rightHom (S.inl (Multiplicative.ofAdd (b a x)) * l a x) = _
  rw [map_mul, S.rightHom_inl, one_mul]

variable (g : CechContinuousCochain U G 1) (hg : IsCechOneCocycle U g)
  (l : CechContinuousCochain U E 1)
  (hl : ∀ (a : Fin 2 → ι) (x : cechOverlap U a), S.rightHom (l a x) = g a x)

include hc in
/-- The defect of a corrected lift differs by the actual alternating Čech coboundary. -/
theorem cechLiftDefect_twist (b : CechContinuousCochain U A 1) :
    cechLiftDefect U S hS g hg (cechLiftTwist U S hS b l)
      (fun a x => (cechLiftTwist_rightHom U S hS b l a x).trans (hl a x)) =
        cechLiftDefect U S hS g hg l hl +
          cechContinuousDifferential (R := ℤ) U 1 b := by
  funext a
  apply ContinuousMap.ext
  intro x
  let v : Fin 3 → A := fun i => cechContinuousPullback U i.succAbove b a x
  let e : Fin 3 → E := fun i => cechContinuousPullback U i.succAbove l a x
  have hd : (cechContinuousDifferential (R := ℤ) U 1 b) a x =
      v 0 - v 1 + v 2 := by
    change ((cechContinuousComplex (R := ℤ) (A := A) U).d 1 2 b) a x = _
    rw [cechContinuousComplex_d_apply]
    change (∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • v i) = _
    simp [Fin.sum_univ_three, sub_eq_add_neg]
  change _ = cechLiftDefect U S hS g hg l hl a x + _
  rw [hd]
  apply Multiplicative.ofAdd.injective
  apply S.inl_injective
  rw [cechLiftDefect_inl, ofAdd_add, map_mul, cechLiftDefect_inl]
  change (S.inl (Multiplicative.ofAdd (v 0)) * e 0) *
      (S.inl (Multiplicative.ofAdd (v 2)) * e 2) *
        (S.inl (Multiplicative.ofAdd (v 1)) * e 1)⁻¹ =
          (e 0 * e 2 * (e 1)⁻¹) * S.inl (Multiplicative.ofAdd (v 0 - v 1 + v 2))
  rw [central_kernel_twist S.inl hc]
  exact (Subgroup.mem_center_iff.mp
    (hc ⟨Multiplicative.ofAdd (v 0 - v 1 + v 2), rfl⟩) _).symm

end Smoothability

/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CentralExtensionCech
public import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! # The genuine Čech obstruction cocycle of a central extension -/

public section
noncomputable section
open Topology

namespace Smoothability

private theorem kernel_defect_four {A E : Type*} [AddCommGroup A] [Group E]
    (i : Multiplicative A →* E) (hi : Function.Injective i)
    (hc : i.range ≤ Subgroup.center E)
    (a b c d e f : E) (u v w z : A)
    (hu : i (Multiplicative.ofAdd u) = b * a * d⁻¹)
    (hv : i (Multiplicative.ofAdd v) = c * d * f⁻¹)
    (hw : i (Multiplicative.ofAdd w) = e * a * f⁻¹)
    (hz : i (Multiplicative.ofAdd z) = c * b * e⁻¹) : z - v + w - u = 0 := by
  have hcomm : c * (b * a * d⁻¹) = (b * a * d⁻¹) * c := by
    rw [← hu]
    exact Subgroup.mem_center_iff.mp (hc ⟨Multiplicative.ofAdd u, rfl⟩) c
  have hmul : i (Multiplicative.ofAdd (z + w)) = i (Multiplicative.ofAdd (u + v)) := by
    rw [ofAdd_add, map_mul, ofAdd_add, map_mul, hz, hw, hu, hv]
    calc
      _ = c * (b * a * d⁻¹) * (d * f⁻¹) := by group
      _ = (b * a * d⁻¹) * c * (d * f⁻¹) := by rw [hcomm]
      _ = _ := by group
  have hadd : z + w = u + v := Multiplicative.ofAdd.injective (hi hmul)
  calc
    _ = (z + w) - (u + v) := by abel
    _ = 0 := sub_eq_zero.mpr hadd

variable {X ι A E G : Type*} [TopologicalSpace X]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group G] [TopologicalSpace G]
  (U : ι → Set X) (S : GroupExtension (Multiplicative A) E G)
  (hS : IsEmbedding S.inl) (hc : S.inl.range ≤ Subgroup.center E)
  (g : CechContinuousCochain U G 1) (hg : IsCechOneCocycle U g)
  (l : CechContinuousCochain U E 1)
  (hl : ∀ (a : Fin 2 → ι) (x : cechOverlap U a), S.rightHom (l a x) = g a x)

include hc in
/-- The kernel defect of continuous lifts is an actual degree-two Čech cocycle. -/
theorem cechLiftDefect_cocycle :
    (cechContinuousComplex (R := ℤ) (A := A) U).d 2 3
      (cechLiftDefect U S hS g hg l hl) = 0 := by
  funext a
  apply ContinuousMap.ext
  intro x
  let D := cechLiftDefect U S hS g hg l hl
  let v : Fin 4 → A := fun i => cechContinuousPullback U i.succAbove D a x
  let edge (i j : Fin 4) : E := cechContinuousPullback U ![i, j] l a x
  have he (θ : Fin 2 → Fin 4) :
      cechContinuousPullback U θ l a x = edge (θ 0) (θ 1) := by
    apply congrArg (fun θ => cechContinuousPullback U θ l a x)
    funext i
    fin_cases i <;> rfl
  have hd (i : Fin 4) :
      S.inl (Multiplicative.ofAdd (v i)) =
        edge (i.succAbove 1) (i.succAbove 2) *
          edge (i.succAbove 0) (i.succAbove 1) *
            (edge (i.succAbove 0) (i.succAbove 2))⁻¹ := by
    have h := cechLiftDefect_inl U S hS g hg l hl (a ∘ i.succAbove)
      (cechOverlapMap U i.succAbove a x)
    change S.inl (Multiplicative.ofAdd (v i)) =
      cechContinuousPullback U (i.succAbove ∘ (0 : Fin 3).succAbove) l a x *
        cechContinuousPullback U (i.succAbove ∘ (2 : Fin 3).succAbove) l a x *
          (cechContinuousPullback U (i.succAbove ∘ (1 : Fin 3).succAbove) l a x)⁻¹ at h
    rw [he, he, he] at h
    exact h
  have hv : v 0 - v 1 + v 2 - v 3 = 0 :=
    kernel_defect_four S.inl S.inl_injective hc
      (edge 0 1) (edge 1 2) (edge 2 3) (edge 0 2) (edge 1 3) (edge 0 3)
      (v 3) (v 1) (v 2) (v 0) (hd 3) (hd 1) (hd 2) (hd 0)
  rw [cechContinuousComplex_d_apply]
  change (∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • v i) = 0
  simpa [Fin.sum_univ_four, sub_eq_add_neg, add_assoc] using hv

/-- The obstruction is a cocycle in the existing full Čech complex of continuous coefficients. -/
@[expose] def cechLiftObstructionCocycle : CechContinuousCocycles (R := ℤ) (A := A) U 2 :=
  ⟨cechLiftDefect U S hS g hg l hl, cechLiftDefect_cocycle U S hS hc g hg l hl⟩

/-- The fixed-cover obstruction class of these continuous local lifts of the transition cocycle. -/
@[expose] def cechLiftObstructionClass : CechContinuousCohomology (R := ℤ) (A := A) U 2 :=
  cechContinuousClass U 2 (cechLiftObstructionCocycle U S hS hc g hg l hl)

/-- A genuine continuous lifted cocycle has zero obstruction in the actual Čech cohomology. -/
theorem cechLiftObstructionClass_zero_of_cocycle (h : IsCechOneCocycle U l) :
    cechLiftObstructionClass U S hS hc g hg l hl = 0 := by
  have hz : cechLiftObstructionCocycle U S hS hc g hg l hl = 0 := by
    apply Subtype.ext
    exact (cechLiftDefect_eq_zero_iff U S hS g hg l hl).mpr h
  rw [cechLiftObstructionClass, hz, map_zero]

end Smoothability

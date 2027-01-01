/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Realization.UnitDiagonal
public import Smoothability.LinearAlgebra.BilinearForm.StandardComparison

/-! # Smooth realizations of integrally diagonalizable pairings -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson LinearMap.BilinForm
open scoped Manifold ContDiff

namespace Smoothability.Realization

/-- An integral pairing with an actual unit diagonalization has an actual smooth
closed simply connected four-manifold realization. The conclusion retains the
entire integral pairing, not merely rank and signature. -/
theorem exists_closed_smooth_realizing_unitDiagonalizable
    {V : Type*} [AddCommGroup V] (B : LinearMap.BilinForm ℤ V)
    (hB : B.HasUnitDiagonalization) :
    ∃ (M : Type) (t : TopologicalSpace M), letI := t;
      ∃ cs : ChartedSpace Model4 M, letI := cs;
        CompactSpace M ∧ T2Space M ∧ SimplyConnectedSpace M ∧ IsManifold (𝓡 4) ∞ M ∧
        ∃ u : integralSingularHomology 4 M, IsFundamentalClass4 u ∧
          Nonempty ((intersectionForm u).IsometryEquiv B) := by
  obtain ⟨n, d, hd, ⟨e⟩⟩ := hB
  obtain ⟨M, t, cs, hC, hT, hSC, hS, u, hu, ⟨f⟩⟩ :=
    exists_closed_smooth_unitDiagonal d hd
  let := t
  let := cs
  exact ⟨M, t, cs, hC, hT, hSC, hS, u, hu, ⟨f.trans e⟩⟩

/-- A signed-standard integral pairing has an actual smooth realization. This
includes the empty standard form and uses no indefinite classification. -/
theorem exists_closed_smooth_realizing_signedStandard
    {V : Type*} [AddCommGroup V] [Module ℤ V] (B : LinearMap.BilinForm ℤ V)
    (hB : IsSignedStandard B) :
    ∃ (M : Type) (t : TopologicalSpace M), letI := t;
      ∃ cs : ChartedSpace Model4 M, letI := cs;
        CompactSpace M ∧ T2Space M ∧ SimplyConnectedSpace M ∧ IsManifold (𝓡 4) ∞ M ∧
        ∃ u : integralSingularHomology 4 M, IsFundamentalClass4 u ∧
          Nonempty ((intersectionForm u).IsometryEquiv B) := by
  have hdiag : ∃ (n : ℕ) (d : Fin n → ℤ), (∀ i, IsUnit (d i)) ∧
      Nonempty ((integralDiagonal d).IsometryEquiv B) := by
    rcases hB with ⟨n, e, he⟩ | ⟨n, e, he⟩
    · refine ⟨n, fun _ => 1, fun _ => isUnit_one,
        ⟨{ toLinearEquiv := e.symm, map_app' := ?_ }⟩⟩
      intro x y
      change B (e.symm x) (e.symm y) = integralDiagonal (fun _ : Fin n => 1) x y
      rw [he, e.apply_symm_apply, e.apply_symm_apply,
        integralDiagonal_one_eq_standardForm]
    · refine ⟨n, fun _ => -1, fun _ => by norm_num,
        ⟨{ toLinearEquiv := e.symm, map_app' := ?_ }⟩⟩
      intro x y
      change B (e.symm x) (e.symm y) = integralDiagonal (fun _ : Fin n => -1) x y
      rw [integralDiagonal_neg_one_eq_neg_standardForm]
      have h := congrArg Neg.neg (he (e.symm x) (e.symm y))
      simpa only [LinearMap.neg_apply, neg_neg, e.apply_symm_apply] using h
  obtain ⟨n, d, hd, ⟨e⟩⟩ := hdiag
  obtain ⟨M, t, cs, hC, hT, hSC, hS, u, hu, ⟨f⟩⟩ :=
    exists_closed_smooth_unitDiagonal d hd
  let := t
  let := cs
  exact ⟨M, t, cs, hC, hT, hSC, hS, u, hu, ⟨f.trans e⟩⟩

end Smoothability.Realization

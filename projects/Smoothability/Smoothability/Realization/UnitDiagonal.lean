/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Realization.OrthogonalSum
public import Smoothability.Realization.ProjectivePlaneOrientation
public import Smoothability.Realization.Sphere
public import Smoothability.LinearAlgebra.BilinearForm.SignedDiagonal

/-! # Actual smooth realizations of all integral unit diagonal forms -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson LinearMap.BilinForm
open scoped Manifold ContDiff

namespace Smoothability.Realization

/-- Every finite integral unit diagonal is realized by a smooth closed simply
connected four-manifold with an actual local-generator fundamental class.
The empty diagonal uses S⁴; each successor attaches CP² with the selected sign. -/
theorem exists_closed_smooth_unitDiagonal {n : ℕ} (d : Fin n → ℤ)
    (hd : ∀ i, IsUnit (d i)) :
    ∃ (M : Type) (t : TopologicalSpace M), letI := t;
      ∃ cs : ChartedSpace Model4 M, letI := cs;
        CompactSpace M ∧ T2Space M ∧ SimplyConnectedSpace M ∧ IsManifold (𝓡 4) ∞ M ∧
        ∃ u : integralSingularHomology 4 M, IsFundamentalClass4 u ∧
          Nonempty ((intersectionForm u).IsometryEquiv (integralDiagonal d)) := by
  induction n with
  | zero =>
    obtain ⟨u, hu⟩ := exists_fundamentalClass4 Sphere4
    refine ⟨Sphere4, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, u, hu,
      ⟨{ toLinearEquiv := LinearEquiv.ofSubsingleton _ _, map_app' := ?_ }⟩⟩
    intro a b
    rw [show a = 0 from Subsingleton.elim _ _]
    simp
  | succ n ih =>
    obtain ⟨M, t, cs, hC, hT, hSC, hS, uM, hM, ⟨eM⟩⟩ :=
      ih (Fin.tail d) (fun i => hd i.succ)
    let := t
    let := cs
    let := hC
    let := hT
    let := hSC
    let := hS
    obtain ⟨uP, hP, ⟨eP⟩⟩ := projectivePlane_realizes_integralLine (d 0) (hd 0)
    obtain ⟨X, tX, csX, hCX, hTX, hSCX, hSX, uX, hX, ⟨eX⟩⟩ :=
      exists_closed_smooth_orthogonalSum uP hP uM hM
    let := tX
    let := csX
    let : Module ℤ (IntegralH2 ProjectivePlane × IntegralH2 M) := Prod.instModule
    let : Module ℤ (ℤ × (Fin n → ℤ)) := Prod.instModule
    refine ⟨X, tX, csX, hCX, hTX, hSCX, hSX, uX, hX, ⟨?_⟩⟩
    simpa only [Fin.cons_self_tail] using
      (eX.trans (eP.prodCongr eM)).trans (integralDiagonalConsIsometry (d 0) (Fin.tail d))

/-- All signed diagonal forms `I_p ⊕ -I_q`, including both definite families
and the rank-zero form, have actual smooth closed simply connected realizations. -/
theorem exists_closed_smooth_signedDiagonal (p q : ℕ) :
    ∃ (M : Type) (t : TopologicalSpace M), letI := t;
      ∃ cs : ChartedSpace Model4 M, letI := cs;
        CompactSpace M ∧ T2Space M ∧ SimplyConnectedSpace M ∧ IsManifold (𝓡 4) ∞ M ∧
        ∃ u : integralSingularHomology 4 M, IsFundamentalClass4 u ∧
          Nonempty ((intersectionForm u).IsometryEquiv (integralSignedDiagonal p q)) :=
  exists_closed_smooth_unitDiagonal (signedDiagonalWeights p q)
    (isUnit_signedDiagonalWeights p q)

end Smoothability.Realization

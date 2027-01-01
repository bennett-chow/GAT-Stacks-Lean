/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Realization.OrthogonalSum
public import Smoothability.Realization.Sphere
public import Smoothability.LinearAlgebra.BilinearForm.FiniteSums

/-! # Finite sums of independently oriented smooth four-manifolds -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson LinearMap.BilinForm
open scoped Manifold ContDiff

namespace Smoothability.Realization

/-- A finite family of independently oriented smooth closed simply connected
four-manifolds has an actual smooth realization of its entire orthogonal sum.
The proof iterates actual chosen connected sums and uses S⁴ for the empty family.
No classification of forms or connected-sum associativity theorem is needed. -/
theorem exists_closed_smooth_finite_orthogonalSum {n : ℕ} (M : Fin n → Type)
    [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]
    [∀ i, ChartedSpace Model4 (M i)] [∀ i, SimplyConnectedSpace (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)]
    (u : ∀ i, integralSingularHomology 4 (M i)) (hu : ∀ i, IsFundamentalClass4 (u i)) :
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      ∃ cs : ChartedSpace Model4 X, letI := cs;
        CompactSpace X ∧ T2Space X ∧ SimplyConnectedSpace X ∧ IsManifold (𝓡 4) ∞ X ∧
        ∃ v : integralSingularHomology 4 X, IsFundamentalClass4 v ∧
          Nonempty (@LinearMap.BilinForm.IsometryEquiv ℤ
            (IntegralH2 X) (∀ i, IntegralH2 (M i))
            _ _ _ _ (Pi.module (Fin n) (fun i => IntegralH2 (M i)) ℤ)
            (intersectionForm v) (pi (fun i => intersectionForm (u i)))) := by
  induction n with
  | zero =>
    obtain ⟨v, hv⟩ := exists_fundamentalClass4 Sphere4
    let : Module ℤ (∀ i : Fin 0, IntegralH2 (M i)) :=
      Pi.module (Fin 0) (fun i => IntegralH2 (M i)) ℤ
    refine ⟨Sphere4, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, v, hv,
      ⟨{ toLinearEquiv := LinearEquiv.ofSubsingleton _ _, map_app' := ?_ }⟩⟩
    intro a b
    rw [show a = 0 from Subsingleton.elim _ _]
    simp
  | succ n ih =>
    obtain ⟨N, tN, csN, hCN, hTN, hSCN, hSN, vN, hN, ⟨eN⟩⟩ :=
      ih (fun i : Fin n => M i.succ) (fun i => u i.succ) (fun i => hu i.succ)
    let := tN
    let := csN
    let := hCN
    let := hTN
    let := hSCN
    let := hSN
    obtain ⟨X, tX, csX, hCX, hTX, hSCX, hSX, vX, hX, ⟨eX⟩⟩ :=
      exists_closed_smooth_orthogonalSum (u 0) (hu 0) vN hN
    let := tX
    let := csX
    let : Module ℤ (∀ i : Fin n, IntegralH2 (M i.succ)) :=
      Pi.module (Fin n) (fun i => IntegralH2 (M i.succ)) ℤ
    let : Module ℤ (∀ i : Fin (n + 1), IntegralH2 (M i)) :=
      Pi.module (Fin (n + 1)) (fun i => IntegralH2 (M i)) ℤ
    let : Module ℤ (IntegralH2 (M 0) × IntegralH2 N) := Prod.instModule
    let : Module ℤ (IntegralH2 (M 0) × (∀ i : Fin n, IntegralH2 (M i.succ))) :=
      Prod.instModule
    exact ⟨X, tX, csX, hCX, hTX, hSCX, hSX, vX, hX,
      ⟨(eX.trans ((LinearMap.BilinForm.IsometryEquiv.refl _).prodCongr eN)).trans
        (piHeadTailIsometry (fun i => intersectionForm (u i)))⟩⟩

end Smoothability.Realization

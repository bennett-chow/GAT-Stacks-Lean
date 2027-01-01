import Continuation.KirbySiebenmannFiniteLinearPL.Atlas
import Mathlib.LinearAlgebra.Basis.Basic

/-! An orthogonal ordered line frame gives a genuine lift on the ordinary singular Čech nerve. -/
noncomputable section
open CategoryTheory Set TopologicalSpace
namespace Smoothability
open TopologicalHomeomorphismFamily
universe u
variable {E J : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear transformations preserving each of finitely many framed lines and the two choices
of unit vector on each line form a finite set. -/
theorem finite_basis_sign_changes [Finite J] (b : Module.Basis J ℝ E) :
    {L : E ≃L[ℝ] E | ∀ j, L (b j) = b j ∨ L (b j) = -b j}.Finite := by
  classical
  let S := {L : E ≃L[ℝ] E | ∀ j, L (b j) = b j ∨ L (b j) = -b j}
  let code (L : S) (j : J) := decide (L.val (b j) = b j)
  change Finite S
  apply Finite.of_injective code
  intro L K he
  apply Subtype.ext
  apply ContinuousLinearEquiv.ext
  have hmaps : L.val.toLinearEquiv.toLinearMap = K.val.toLinearEquiv.toLinearMap := by
    apply b.ext
    intro j
    have hj := congrFun he j
    by_cases hL : L.val (b j) = b j
    · have hK : K.val (b j) = b j := by
        by_contra hn
        simp [code, hL, hn] at hj
      exact hL.trans hK.symm
    · have hK : K.val (b j) ≠ b j := by
        intro hk
        simp [code, hL, hk] at hj
      exact ((L.property j).resolve_left hL).trans ((K.property j).resolve_left hK).symm
  exact funext fun x => LinearMap.congr_fun hmaps x

variable {B : TopCat.{u}} {X ι : Type u} [TopologicalSpace X] {s : C(B, X)} {π : C(X, B)}

/-- Signed changes of an ordered basis are sufficient on every original overlap. In particular
the signs may vary between components of the overlap. Both total coordinate changes on every
singular Čech simplex are jointly PL. -/
theorem existsUnique_chartCechBarMap_pl_lift_of_basis_signs [Finite J]
    (basis : Module.Basis J ℝ E) (N : Opens X)
    (a : ι → TopologicalMicrobundleChart E s π) (hN : ∀ i, (a i).FillsOverBase N)
    (h : ∀ i j (y : B), y ∈ (a i).baseSet → y ∈ (a j).baseSet →
      ∃ L : E ≃L[ℝ] E,
        (∀ v : E, ((a j).chart ((a i).chart.symm (y, v))).2 = L v) ∧
        ∀ k, L (basis k) = basis k ∨ L (basis k) = -basis k) :
    ∃! g : singularCechDiagonal (B := B) (fun i => (a i).baseSet) ⟶ plBar E,
      g ≫ plBarInclusion E = chartCechBarMap (B := B) N a hN := by
  apply existsUnique_chartCechBarMap_pl_lift_of_finite_linear N a hN
    (fun _ _ => {L : E ≃L[ℝ] E | ∀ j, L (basis j) = basis j ∨ L (basis j) = -basis j})
    (fun _ _ => finite_basis_sign_changes basis)
  intro i j y hi hj
  obtain ⟨L, hl, hs⟩ := h i j y hi hj
  exact ⟨L, hs, hl⟩

end Smoothability

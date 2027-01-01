/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import InverseRowInputs

/-! # The projective inverse row on every affine prime -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}}


variable [IsIntegral M] [IsIntegral X] {ι : Type*} {p : M ⟶ X}
    {V : ι → M.Opens} {z : ∀ k, ι → Γ(M, V k)} {x : ι → X.functionField}

/-- Evaluate the transition cocycle once and transport the whole
row across the same field equivalence. -/
theorem chart_row (cover : nativeDiscCoordinateCover V z)
    (iso : ∃ W : X.Opens, Nonempty W ∧ IsIso (p ∣_ W)) :
    ∃ x : ι → X.functionField, ChartRow p V z x := by
  obtain ⟨w, ⟨i, hi⟩, alive, ratio⟩ := native_disc_graph_cocycle M V z cover
  obtain ⟨W, hw, hiw⟩ := iso
  obtain ⟨F, he⟩ := native_disc_graph_field p W hw hiw
  refine ⟨fun k => F (w k), ⟨i, (congrArg F hi).trans (map_one F)⟩, ?_, F, he, ?_⟩
  · intro k
    rw [map_ne_zero_iff F F.injective, alive]
  · intro k _ j
    rw [ratio, map_div₀]

/-- The equality of two sections on a graph chart is equivalent
to the cleared equality for the given projective ratios downstairs. -/
theorem chart_ratio_iff (row : ChartRow p V z x) (U : X.Opens) [Nonempty U] (i j : ι)
    (Y : M.Opens) [Nonempty Y] (e : Y ≤ p ⁻¹ᵁ U) (h : Y ≤ V i) (a b : Γ(X, U)) :
    p.appLE U Y e b =
      p.appLE U Y e a * M.presheaf.map (homOfLE h).op (z i j) ↔
    algebraMap Γ(X, U) X.functionField b = a • (x j / x i) := by
  obtain ⟨_, _, F, base, ratios⟩ := row
  have : Nonempty (V i) := by
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact ⟨⟨y.val, h y.property⟩⟩
  have res : M.germToFunctionField Y (M.presheaf.map (homOfLE h).op (z i j)) =
      M.germToFunctionField (V i) (z i j) := by
    unfold Scheme.germToFunctionField
    rw [M.presheaf.germ_res_apply]
  rw [← (M.germToFunctionField_injective Y).eq_iff, ← F.injective.eq_iff, map_mul, map_mul,
    base, base, res, ratios, Algebra.smul_def]
  rfl

/-- A common clearing of one row supplies all transition identities
even over the exceptional set. -/
theorem chart_cleared (row : ChartRow p V z x) (U : X.Opens) [Nonempty U]
    (i j : ι) (Y : M.Opens) [Nonempty Y] (e : Y ≤ p ⁻¹ᵁ U) (h : Y ≤ V i)
    (a : Γ(X, U)) (b : ι → Γ(X, U))
    (eq : ∀ k, algebraMap Γ(X, U) X.functionField (b k) = a • x k) :
    p.appLE U Y e (b j) = p.appLE U Y e (b i) * M.presheaf.map (homOfLE h).op (z i j) := by
  have hi : x i ≠ 0 := by
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact (row.2.1 i).mpr ⟨⟨y.val, h y.property⟩⟩
  apply (chart_ratio_iff row U i j Y e h _ _).mpr
  rw [eq, Algebra.smul_def, Algebra.smul_def, eq, Algebra.smul_def, mul_assoc,
    mul_div_cancel₀ _ hi]

end MMPCheck.Projective
end

/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ChartRowField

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

/-- The field identification already forces the image of the
generic point to lie in every nonempty base open. -/
theorem chart_generic (row : ChartRow p V z x) (D : X.Opens) [Nonempty D] :
    p (genericPoint M) ∈ D := by
  obtain ⟨_, ⟨U, hu, rfl⟩, hm, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (p (genericPoint M))) isOpen_univ
  have : Nonempty U := ⟨⟨_, hm⟩⟩
  have : Nonempty (p ⁻¹ᵁ U) := ⟨⟨genericPoint M, hm⟩⟩
  have hD : genericPoint X ∈ D :=
    ((genericPoint_spec X).mem_open_set_iff D.isOpen).mpr (by simpa using ‹Nonempty D›)
  have hU : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  obtain ⟨a, sub, ha⟩ := hu.exists_basicOpen_le ⟨genericPoint X, hD⟩ hU
  obtain ⟨_, _, F, ratio, _⟩ := row
  have hy : genericPoint M ∈ M.basicOpen (p.appLE U (p ⁻¹ᵁ U) le_rfl a) := by
    rw [M.mem_basicOpen _ _ (show genericPoint M ∈ p ⁻¹ᵁ U from hm)]
    change IsUnit (M.germToFunctionField (p ⁻¹ᵁ U) (p.appLE U (p ⁻¹ᵁ U) le_rfl a))
    rw [isUnit_iff_ne_zero, ← map_ne_zero_iff F F.injective, ratio, ← isUnit_iff_ne_zero]
    exact (X.mem_basicOpen a _ hU).mp ha
  rw [Scheme.basicOpen_appLE] at hy
  exact sub hy.2

/-- A nonvanishing cleared entry forces the full inverse image into
its own chart. This includes all points on exceptional fibers. -/
theorem chart_containment (charts : GraphCharts p V z) (row : ChartRow p V z x)
    (U : X.Opens) [Nonempty U] (hu : IsAffineOpen U)
    (a : Γ(X, U)) (b : ι → Γ(X, U))
    (eq : ∀ k, algebraMap Γ(X, U) X.functionField (b k) = a • x k) (j : ι) :
    p ⁻¹ᵁ X.basicOpen (b j) ≤ V j ⊓ p ⁻¹ᵁ U := by
  intro m hm
  obtain ⟨i, hi⟩ := charts.1.1 m
  let Y := V i ⊓ p ⁻¹ᵁ U
  let r := M.presheaf.map (homOfLE (show Y ≤ V i from inf_le_left)).op
  have hy : m ∈ Y := ⟨hi, X.basicOpen_le _ hm⟩
  have : Nonempty Y := ⟨⟨m, hy⟩⟩
  have small : M.basicOpen (r (z i j)) ≤ V j := by
    unfold r
    rw [Scheme.basicOpen_res, charts.1.2.2.1 i j]
    exact inf_le_right.trans inf_le_right
  refine ⟨(native_disc_scheme_graph p).2 U Y (V j) inf_le_right _ _
    (charts.2 U hu i).1 small ?_ (show m ∈ Y ⊓ p ⁻¹ᵁ X.basicOpen (b j) from ⟨hy, hm⟩), hy.2⟩
  intro P hn hmem
  apply hn
  rw [chart_cleared row U i j Y inf_le_right inf_le_left a b eq]
  exact P.mul_mem_left _ hmem

end MMPCheck.Projective
end

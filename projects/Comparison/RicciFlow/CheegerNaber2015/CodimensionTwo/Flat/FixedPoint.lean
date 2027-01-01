import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.LinearAlgebra.AffineSpace.Centroid

/-! Finite groups of Euclidean deck isometries have a common fixed point. -/

noncomputable section
open Finset

namespace DifferentialGeometry.CheegerNaber2015

/-- The centroid of one orbit is fixed by every isometry in a finite real
normed-space action. This includes the conjugated deck actions of flat manifolds. -/
theorem exists_fixedPoint_finite_isometries
    {E Γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group Γ] [Finite Γ]
    (T : Γ → E ≃ᵢ E) (hmul : ∀ a b z, T a (T b z) = T (a * b) z) :
    ∃ z : E, ∀ a, T a z = z := by
  classical
  let : Fintype Γ := Fintype.ofFinite Γ
  let f := fun a : Γ => T a 0
  let U := (univ : Finset Γ)
  refine ⟨U.centroid ℝ f, fun a => ?_⟩
  let L := (T a).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  have hw : ∑ i ∈ U, U.centroidWeights ℝ i = 1 :=
    U.sum_centroidWeights_eq_one_of_card_ne_zero ℝ (by simp [U])
  have hm := U.map_affineCombination f (U.centroidWeights ℝ) hw L
  change T a (U.centroid ℝ f) = U.centroid ℝ (L ∘ f) at hm
  have hmap : L ∘ f = f ∘ (Equiv.mulLeft a) := by
    funext j
    exact hmul a j 0
  have hs : U.map (Equiv.mulLeft a).toEmbedding = U := by ext i; simp [U]
  have he := U.centroid_map ℝ (Equiv.mulLeft a).toEmbedding f
  rw [hs] at he
  rw [hm, hmap]
  exact he.symm

end DifferentialGeometry.CheegerNaber2015

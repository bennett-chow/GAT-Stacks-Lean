/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming scalar equation.
-/
import KltFrame
import AmbientAtlas
import AmbientAtlasSmooth

/-! # Put all Cartier weights in the normalized projective charts -/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial Filter Topology
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry.PDE.RicciFlow
open private ratio_at_line from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlines

namespace MMPCheck

open Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (grading n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

/-- Shrink the Cartier opens at every scheme point, including nonclosed points.
Use the very same projective embedding and linear tests as the potential atlas.
The local ambient realization of each weight may use a different embedding. -/
theorem klt_weights_of_smooth_germs {M : Scheme.{0}} {n : ℕ}
    (s : M ⟶ Sℂ) [TopologicalSpace (OverPoint s)] (i : M ⟶ Proj (grading n))
    (hi : i ≫ baseℂ n = s)
    (e : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hl : ∀ (y : OverPoint s) (g : MvPolynomial (Fin (n + 1)) ℂ), g.IsHomogeneous 1 →
      (g ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
          eval (e y).rep g = 0))
    (hw : RatioPatches (fun y => (e y).rep))
    (U : M → M.Opens) (hU : ∀ j, j ∈ U j) :
    ∃ (W : M → M.Opens) (a : M → Fin (n + 1)),
      (∀ j, j ∈ W j ∧ W j ≤ U j) ∧
      ∀ S : M → (Sℂ ⟶ M) → ℝ,
        (∀ j (y : OverPoint s), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
          0 < S j y.val ∧ AmbientSmoothGerm (fun t => (e t).rep) y (S j ∘ Subtype.val)) →
        KltWeights s i W a S := by
  have hpatch (j : M) : ∃ b, i j ∈ Proj.basicOpen (grading n) (X b) := by
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [Proj.iSup_basicOpen_eq_top' (grading n) X
      (fun b => ⟨1, isHomogeneous_X ℂ b⟩) (variables_generate n)]
    exact trivial
  choose a ha using hpatch
  let W := fun j => U j ⊓ i ⁻¹ᵁ Proj.basicOpen (grading n) (X (a j))
  refine ⟨W, a, fun j => ⟨⟨hU j, ha j⟩, inf_le_left⟩, ?_⟩
  intro S hS
  unfold KltWeights
  intro x Y hY Z j
  refine ⟨inf_le_right, ?_⟩
  intro g hg hj
  let y : OverPoint s := ⟨g, hg⟩
  obtain ⟨hp, hs⟩ := hS j y hj.1
  let w := fun t => (e t).rep
  let P := fun t l => (w t (a j))⁻¹ * w t l
  have he (t : OverPoint s) (ht : x t.val ∈ W j) :
      w t (a j) ≠ 0 ∧ Z (a j) t.val = P t := by
    have hv : t.val ≫ i ≫ baseℂ n = 𝟙 _ := by rw [hi]; exact t.property
    have h := ratio_at_line i (fun u : OverPoint s => u.val) t hv (w t) (hl t) (a j)
    exact ⟨h.1.mp ht.2, funext (h.2 ht.2)⟩
  obtain ⟨hb, hz⟩ := he y hj
  obtain ⟨f, hf⟩ := smooth_in_full_chart hw hb hs
  refine ⟨hp, f, ?_⟩
  rw [show Z (a j) g = P y from hz]
  filter_upwards [hf] with z ht
  refine ⟨ht.1, ?_⟩
  intro g' hg' hj' hz'
  let y' : OverPoint s := ⟨g', hg'⟩
  obtain ⟨hb', he'⟩ := he y' hj'
  exact ht.2 y' hb' (he'.symm.trans hz')

end MMPCheck
end

/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import GraphInverse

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


open private pulled_cover from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGraphImmersion

/-- The coordinate sections of the given closed embedding generate
the algebra of the graph over each affine base chart. -/
theorem projective_graph_charts [IsIntegral M] [IsIntegral X] (p : M ⟶ X)
    (s : X ⟶ Sℂ) [IsSeparated s] (n : ℕ) (j : M ⟶ Proj (gradeℂ n)) [IsClosedImmersion j]
    (hbase : j ≫ baseℂ n = p ≫ s) :
    ∃ (V : Fin (n + 1) → M.Opens) (z : ∀ k, Fin (n + 1) → Γ(M, V k)), GraphCharts p V z := by
  let 𝒢 := gradeℂ n
  let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  have hv : ∀ k, v k ∈ 𝒢 1 := MvPolynomial.isHomogeneous_X ℂ
  have hg := native_disc_marking_pointgrading n
  obtain ⟨_, _, ⟨b, sep, _, base⟩, _⟩ := hg.2.2.2.2.2 j p s hbase
  let P := fun k => Proj.basicOpen 𝒢 (v k)
  let V := fun k => j ⁻¹ᵁ P k
  let z := fun k l => j.app (P k) (Proj.awayToSection 𝒢 (v k)
    (Away.isLocalizationElem (hv k) (hv l)))
  refine ⟨V, z, pulled_cover j _ _ (native_disc_proj_cover 𝒢 v hv hg.2.1), ?_⟩
  intro U hu k Y
  have hp := Proj.isAffineOpen_basicOpen 𝒢 (v k) (hv k) Nat.one_pos
  obtain ⟨hy, span⟩ := native_disc_marking_span j p b (P k) U hp hu
  refine ⟨hy, ?_⟩
  let := (p.appLE U Y inf_le_right).hom.toAlgebra
  let r := M.presheaf.map (homOfLE (show Y ≤ V k from inf_le_left)).op
  let R := Algebra.adjoin Γ(X, U) (Set.range fun l => r (z k l))
  have gen (a : Γ(Proj 𝒢, P k)) : j.appLE (P k) Y inf_le_left a ∈ R := by
    obtain ⟨u, rfl⟩ := (Proj.basicOpenIsoAway 𝒢 (v k) (hv k)
      Nat.one_pos).commRingCatIsoToRingEquiv.surjective a
    let f := Proj.awayToSection 𝒢 (v k) ≫ j.appLE (P k) Y inf_le_left
    change f u ∈ R
    have mem : u ∈ Algebra.adjoin (𝒢 0)
        (Set.range fun l => Away.isLocalizationElem (hv k) (hv l)) := by
      rw [native_disc_proj_span 𝒢 v hv hg.2.1 k]
      exact Algebra.mem_top
    induction mem using Algebra.adjoin_induction with
    | mem u h =>
      obtain ⟨l, rfl⟩ := h
      exact Algebra.subset_adjoin ⟨l, rfl⟩
    | algebraMap a =>
      let d := (Scheme.ΓSpecIso (CommRingCat.of (𝒢 0))).inv a
      have hb := ConcreteCategory.congr_hom (native_disc_proj_base 𝒢 (v k) (hv k)).1 a
      have hc : (Proj.toSpecZero 𝒢).appLE ⊤ (P k) (by simp) ≫ j.appLE (P k) Y inf_le_left =
          b.appLE ⊤ U (by simp) ≫ p.appLE U Y inf_le_right := by
        refine (Scheme.Hom.appLE_comp_appLE j (Proj.toSpecZero 𝒢) ⊤ (P k) Y
          (by simp) inf_le_left).trans ?_
        refine Eq.trans ?_ (Scheme.Hom.appLE_comp_appLE p b ⊤ U Y
          (by simp) inf_le_right).symm
        exact congrArg (fun q => Scheme.Hom.appLE q ⊤ Y (by simp)) base.symm
      have he : f (algebraMap (𝒢 0) (Away 𝒢 (v k)) a) =
          p.appLE U Y inf_le_right (b.appLE ⊤ U (by simp) d) := by
        refine Eq.trans (congrArg (j.appLE (P k) Y inf_le_left) hb.symm) ?_
        exact ConcreteCategory.congr_hom hc d
      rw [he]
      exact R.algebraMap_mem _
    | add a c _ _ ha hc => rw [map_add]; exact R.add_mem ha hc
    | mul a c _ _ ha hc => rw [map_mul]; exact R.mul_mem ha hc
  apply top_unique
  intro u _
  exact span R.toSubring gen (fun a => R.algebraMap_mem a) u

/-- The inverse tuple required on all affine primes follows from
the chosen projective embedding and one nonempty isomorphism open. -/
theorem projective_inverse_row [IsIntegral M] [IsIntegral X] (p : M ⟶ X)
    (s : X ⟶ Sℂ) (n : ℕ) (j : M ⟶ Proj (gradeℂ n)) : ProjectiveInverseRow p s n j := by
  intro hj hs hbase iso
  obtain ⟨V, z, charts⟩ := projective_graph_charts p s n j hbase
  obtain ⟨x, row⟩ := chart_row charts.1 iso
  exact ⟨x, chart_inverse p V z x charts row⟩

end MMPCheck.Projective
end

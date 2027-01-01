/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.CategoryTheory.Groupoid.ConnectedFunctor

/-! # Transporting the triviality of deck paths from one point to every point -/

public section
noncomputable section

open CategoryTheory

namespace Smoothability

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X]

/-- For a map out of a simply connected space, the image of a path to a deck-related
point is trivial everywhere once it is trivial at one point. Naturality supplies the
basepoint conjugations explicitly, in the actual fundamental groupoid. -/
theorem pathClass_deck_trivial_of_one (f : C(X, Y)) (r : C(X, X))
    (hr : f.comp r = f) (u : X)
    (hu : f.pathClass u (r u) ≍ 𝟙 (FundamentalGroupoid.mk (f u))) (x : X) :
    f.pathClass x (r x) ≍ 𝟙 (FundamentalGroupoid.mk (f x)) := by
  let F := FundamentalGroupoid.map f
  let R := FundamentalGroupoid.map r
  let A : F ⟶ R ⋙ F :=
    { app a := F.map (default : a ⟶ R.obj a)
      naturality {a b} g := by
        change F.map g ≫ F.map (default : b ⟶ R.obj b) =
          F.map (default : a ⟶ R.obj a) ≫ F.map (R.map g)
        rw [← F.map_comp, ← F.map_comp]
        exact congrArg F.map (Subsingleton.elim _ _) }
  have hF : F = R ⋙ F := by
    rw [← FundamentalGroupoid.map_comp]
    exact congrArg FundamentalGroupoid.map hr.symm
  let B : F ⟶ R ⋙ F := eqToHom hF
  have hB (a : FundamentalGroupoid X) : B.app a ≍ 𝟙 (F.obj a) := by
    change (eqToHom hF).app a ≍ 𝟙 (F.obj a)
    rw [eqToHom_app]
    exact eqToHom_heq_id_dom _ _ _
  have hA (a : X) : A.app (FundamentalGroupoid.mk a) = f.pathClass a (r a) := by
    let γ := PathConnectedSpace.somePath a (r a)
    rw [f.pathClass_eq_mk γ]
    change F.map (default : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk (r a)) = _
    rw [Subsingleton.elim (default : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk (r a))
      (Path.Homotopic.Quotient.mk γ)]
    exact (Path.Homotopic.Quotient.mk_map γ f).symm
  have hAB : A = B := TauCeti.Groupoid.natTrans_ext
    (x₀ := FundamentalGroupoid.mk u) (fun a => ⟨default⟩)
    (eq_of_heq ((heq_of_eq (hA u)).trans (hu.trans (hB _).symm)))
  have h := congrArg (fun t : F ⟶ R ⋙ F => t.app (FundamentalGroupoid.mk x)) hAB
  exact (heq_of_eq (hA x).symm).trans ((heq_of_eq h).trans (hB _))

end Smoothability

namespace Smoothability

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X]

/-- The image path class may be computed from any homotopy class upstairs. -/
theorem pathClass_eq_map_quotient (f : C(X, Y)) {x y : X}
    (q : Path.Homotopic.Quotient x y) : f.pathClass x y = q.map f := by
  obtain ⟨γ, rfl⟩ := Quotient.exists_rep q
  exact (f.pathClass_eq_mk γ).trans (Path.Homotopic.Quotient.mk_map γ f)

/-- A path class equal to the identity up to its endpoints is the corresponding
equality morphism. -/
theorem pathClass_eq_eqToHom (f : C(X, Y)) {x y : X} (h : f x = f y)
    (hp : f.pathClass x y ≍ 𝟙 (FundamentalGroupoid.mk (f x))) :
    f.pathClass x y = eqToHom (congrArg FundamentalGroupoid.mk h) := by
  simpa only [eqToHom_refl, Category.id_comp] using
    (conj_eqToHom_iff_heq' (f.pathClass x y) (𝟙 (FundamentalGroupoid.mk (f x)))
      rfl (congrArg FundamentalGroupoid.mk h)).mpr hp

end Smoothability

/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming proof.
-/
import ProjectiveAtlas

/-! # Continuity on the original ordinary point sets -/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra ratioAlgebra
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Pulling back an ambient potential germ through a morphism uses ordinary
continuity of the induced map. The source and target are covered by their own
affine charts, with no regularity assumption at the marked point. -/
theorem ordinary_projective_morphism {M X : Scheme.{0}}
    (r : M ⟶ S) (s : X ⟶ S) (p : M ⟶ X) (hp : p ≫ s = r)
    {m n : ℕ} (i : M ⟶ Proj (grading m)) (j : X ⟶ Proj (grading n))
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ projectiveBase m = r) (hj : j ≫ projectiveBase n = s) :
    @Continuous (OverPoint r) (OverPoint s) (ordinaryTopology r) (ordinaryTopology s)
      (complexPointMap r s p hp) := by
  classical
  choose I f ho hr _hf hfi using projective_quotient_chart r i hi
  choose J g ho' hs _hg hgj using projective_quotient_chart s j hj
  let : ∀ b, IsOpenImmersion (f b) := ho
  let : ∀ b, IsOpenImmersion (g b) := ho'
  let A := fun b : Fin (m + 1) => RatioRing b ⧸ I b
  let B := fun b : Fin (n + 1) => RatioRing b ⧸ J b
  choose k P _hP _hp using fun b : Fin (m + 1) =>
    present_coordinates (quotientRatio b (I b)) (quotient_ratio_surjective b (I b))
  choose l Q _hQ _hq using fun b : Fin (n + 1) =>
    present_coordinates (quotientRatio b (J b)) (quotient_ratio_surjective b (J b))
  have hf := quotient_charts_cover i I f hr
  have hg := quotient_charts_cover j J g hs
  rw [ordinary_eq_family r A f hfi (fun _ => m + 1) k P hf,
    ordinary_eq_family s B g hgj (fun _ => n + 1) l Q hg]
  exact scheme_morphism_continuous s B g hgj (fun _ => n + 1) l Q hg
    r p hp A f hfi (fun _ => m + 1) k P

end MMPCheck.Projective

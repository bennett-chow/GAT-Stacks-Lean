/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming potential charts.
-/
import AmbientCover

/-! # Passing from an open cover to projective coordinates

Choose the projective map and all denominators before choosing any
ambient Kähler potentials. The chart expression recovers the original
germ on the variety, including at singular centers.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology Filter
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "S" => Spec (CommRingCat.of ℂ)

variable {M : Scheme.{0}} {n : ℕ}

/-- Each cover gives one projective potential atlas for the linear application. -/
theorem cover_projective_atlas (s : M ⟶ S) (j : M ⟶ Proj (grading n))
    [IsClosedImmersion j] (hj : j ≫ projectiveBase n = s) :
    letI := ordinaryTopology s
    ∃ (e : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
      (a : (S ⟶ M) → Fin (n + 1)), IsClosedEmbedding e ∧
      (∀ (y : OverPoint s) (g : MvPolynomial (Fin (n + 1)) ℂ), g.IsHomogeneous 1 →
        (g ∈ (j (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
          eval (e y).rep g = 0)) ∧
      ∀ {ι : Type*} (A : KahlerCover (fun y => (e y).rep) ι),
        ∃ Q : ∀ g, ({i // i ≠ a g} → ℂ) → ℝ,
          nativeDiscPointAtlas (grading n) s j X (isHomogeneous_X ℂ) a Q ∧
          ∀ y : OverPoint s, ∀ᶠ t in 𝓝 y,
            j (t.val (IsLocalRing.closedPoint ℂ)) ∈ Proj.basicOpen (grading n) (X (a y.val)) ∧
            Q y.val (schemeRatios j (a y.val) t.val) = A.atCenter y t := by
  let := ordinaryTopology s
  obtain ⟨e, a, he, hl, _, apply_cover⟩ := ordinary_ambient_atlas s j hj
  refine ⟨e, a, he, hl, ?_⟩
  intro ι A
  obtain ⟨m, C, P, hC, hP, hr, heq⟩ := cover_lifts A
  obtain ⟨Q, hQ, hg⟩ := apply_cover C P hC hP hr
  refine ⟨Q, hQ, ?_⟩
  intro y
  filter_upwards [hg y, heq y] with t ht ht'
  exact ⟨ht.1, ht.2.trans ht'⟩

end MMPCheck.Projective
end

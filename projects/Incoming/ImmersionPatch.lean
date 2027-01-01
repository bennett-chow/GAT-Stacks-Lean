/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the immersion coordinates and projective ratios.
-/
import AnalyticImmersion

/-! # Reading projective ratios from the immersion

Use the denominator chosen by the immersion itself. The linear tests
identify all its coordinate functions on one neighborhood of the center.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry DifferentialGeometry.PDE.RicciFlow
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Filter Set Manifold HomogeneousLocalization
open scoped Manifold ContDiff Topology
open private ratio_at_line from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlines

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {n : ℕ} {F Z : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace Z] [ChartedSpace F Z]
    [IsManifold 𝓘(ℂ, F) ∞ Z]

omit [IsManifold 𝓘(ℂ, F) ∞ Z] in
/-- The tuple in the given chart has injective derivative and agrees
locally with the projective ratios, including the denominator coordinate. -/
theorem immersion_patch (s : X ⟶ Sℂ)
    (i : X ⟶ Proj (grading n)) (hi : i ≫ projectiveBase n = s)
    (f : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hl : ∀ (y : OverPoint s) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous 1 →
      (P ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep P = 0))
    (p : Z → OverPoint s)
    (hg : nativeDiscPointImmersion (grading n) i MvPolynomial.X
      (MvPolynomial.isHomogeneous_X ℂ) F (fun z => (p z).val (IsLocalRing.closedPoint ℂ))
      (fun z => nativeDiscPointEvaluation (p z).val)) :
    ∀ z : Z, let c := chartAt F z
      ∃ b : Fin (n + 1), (f (p z)).rep b ≠ 0 ∧
        ∃ R : F → Fin (n + 1) → ℂ, ContDiffAt ℂ ∞ R (c z) ∧
          Function.Injective (fderiv ℂ R (c z)) ∧
          ∀ᶠ t in 𝓝 (c z), ∀ j, R t j =
            ((f (p (c.symm t))).rep b)⁻¹ * (f (p (c.symm t))).rep j := by
  intro z c
  obtain ⟨b, hp, hrank⟩ := hg z
  let q := fun t => (p (c.symm t)).val
  have hs (t : F) : q t ≫ i ≫ projectiveBase n = 𝟙 _ := by
    rw [hi]
    exact (p (c.symm t)).property
  let m := fun t => q t (IsLocalRing.closedPoint ℂ)
  let ε := fun t => nativeDiscPointEvaluation (q t)
  let hX := MvPolynomial.isHomogeneous_X ℂ (σ := Fin (n + 1))
  let R := fun t j => nativeDiscPatchEval (grading n) i m ε (MvPolynomial.X b)
    (Away.isLocalizationElem (𝒜 := grading n) (hX b) (hX j)) t
  have he (t : F) := ratio_at_line i q t (hs t) (f (p (c.symm t))).rep (hl _) b
  have hb : (f (p (c.symm (c z)))).rep b ≠ 0 := (he _).1.mp hp.1.self_of_nhds
  rw [c.left_inv (mem_chart_source F z)] at hb
  exact ⟨b, hb, R, contDiffAt_pi.mpr hp.2.2, hrank,
    hp.1.mono fun t ht => (he t).2 ht⟩

end MMPCheck.Projective
end

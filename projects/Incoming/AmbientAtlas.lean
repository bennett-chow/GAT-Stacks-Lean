/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming proof.
-/
import AmbientAtlasBase
import AmbientAtlasChange
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointatlas
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlines

/-! # Ambient Kähler potentials in the prescribed scheme ratio charts -/

noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology Filter HomogeneousLocalization
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry.PDE.RicciFlow
open private ratio_at_line from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlines

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (grading n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

variable {M : Scheme.{0}} {n : ℕ}

/-- The affine chart on scheme points, with the denominator deleted. -/
def schemeRatios (j : M ⟶ Proj (grading n)) (b : Fin (n + 1))
    (u : S ⟶ M) (l : {l // l ≠ b}) : ℂ :=
  let x := fun t : S ⟶ M => t (IsLocalRing.closedPoint ℂ)
  let hv := isHomogeneous_X ℂ (σ := Fin (n + 1))
  nativeDiscPatchEval (grading n) j x (fun t => nativeDiscPointEvaluation t) (X b)
    (Away.isLocalizationElem (𝒜 := grading n) (hv b) (hv l)) u

/-- The embedding and denominators are chosen before the ambient potentials.
The returned potentials give the original germs on every point of the variety.
Use this once for the source and once for the birational target. -/
theorem ordinary_ambient_atlas (s : M ⟶ S) (j : M ⟶ Proj (grading n))
    [IsClosedImmersion j] (hj : j ≫ baseℂ n = s) :
    letI := ordinaryTopology s
    ∃ (e : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
      (a : (S ⟶ M) → Fin (n + 1)), IsClosedEmbedding e ∧
      (∀ (y : OverPoint s) (g : MvPolynomial (Fin (n + 1)) ℂ), g.IsHomogeneous 1 →
        (g ∈ (j (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
          eval (e y).rep g = 0)) ∧ RatioPatches (fun y => (e y).rep) ∧
      ∀ {m : OverPoint s → ℕ} (C : ∀ y, OverPoint s → Fin (m y) → ℂ)
        (P : ∀ y, (Fin (m y) → ℂ) → ℝ),
        (∀ y, AmbientEmbedding (fun t => (e t).rep) y (C y)) →
        (∀ y, ∀ᶠ z in 𝓝 (C y y), AmbientPositive (P y) z) →
        RealPartChanges (fun t => (e t).rep) (fun y t => P y (C y t)) →
        ∃ Q : ∀ g, ({i // i ≠ a g} → ℂ) → ℝ,
          nativeDiscPointAtlas (grading n) s j X (isHomogeneous_X ℂ) a Q ∧
          ∀ y : OverPoint s, ∀ᶠ t in 𝓝 y,
            j (t.val (IsLocalRing.closedPoint ℂ)) ∈ Proj.basicOpen (grading n) (X (a y.val)) ∧
            Q y.val (schemeRatios j (a y.val) t.val) = P y (C y t) := by
  classical
  let := ordinaryTopology s
  have hs : j ≫ projectiveBase n = s := hj
  obtain ⟨e, a, he, hl, hw, ha⟩ := ordinary_atlas_base s n j hs
  refine ⟨e, a, he, hl, hw, ?_⟩
  intro m C P hc hp hr
  let w := fun y => (e y).rep
  let A := fun y : OverPoint s => a y.val
  let D := fun (b : Fin (n + 1)) (g : S ⟶ M) =>
    j (g (IsLocalRing.closedPoint ℂ)) ∈ Proj.basicOpen (grading n) (X b)
  have bridge (t : OverPoint s) (b : Fin (n + 1)) :
      (D b t.val ↔ w t b ≠ 0) ∧
      (D b t.val → schemeRatios j b t.val = affineRatios b (w t)) := by
    have h : t.val ≫ j ≫ baseℂ n = 𝟙 _ := by rw [hj]; exact t.property
    have ht := ratio_at_line j (fun y : OverPoint s => y.val) t h (w t) (hl t) b
    exact ⟨ht.1, fun hd => funext fun i => ht.2 hd i.val⟩
  obtain ⟨R, hR, hU⟩ := ratio_potentials hw A ha C P hc hp hr
  let Q : ∀ g, ({i // i ≠ a g} → ℂ) → ℝ := fun g =>
    if h : g ≫ s = 𝟙 _ then R ⟨g, h⟩ else fun _ => (0 : ℝ)
  have eq (y : OverPoint s) : Q y.val = R y := by
    unfold Q
    rw [dite_eq_left y.property]
  refine ⟨Q, ?_, ?_⟩
  · unfold nativeDiscPointAtlas
    intro x Z W g hg
    let y : OverPoint s := ⟨g, hg⟩
    have hd : W g g := (bridge y (a g)).1.mpr (ha y)
    have hy : Z g g = affineRatios (A y) (w y) := (bridge y (a g)).2 hd
    obtain ⟨U, hu, hpos, hov⟩ := hU y
    refine ⟨hd, U, ?_, ?_, ?_⟩
    · rw [hy]
      exact hu
    · intro z hz
      rw [show Q g = R y from eq y]
      exact hpos z hz
    intro t ht hgt hzt
    let p : OverPoint s := ⟨t, ht⟩
    have h₁ : Z g t = affineRatios (A y) (w p) := (bridge p (a g)).2 hgt
    have h₂ : Z t t = affineRatios (A p) (w p) :=
      (bridge p (a t)).2 ((bridge p (a t)).1.mpr (ha p))
    rw [h₁] at hzt
    obtain ⟨G, hG, B, hB, hsub⟩ := hov p ((bridge p (a g)).1.mp hgt) hzt
    refine ⟨G, ?_, B, ?_, ?_⟩
    · rw [h₂]
      exact hG
    · rw [h₂]
      exact hB
    intro u hu' hgu htu _ hzu
    let r : OverPoint s := ⟨u, hu'⟩
    have h₃ : Z g u = affineRatios (A y) (w r) := (bridge r (a g)).2 hgu
    have h₄ : Z t u = affineRatios (A p) (w r) := (bridge r (a t)).2 htu
    rw [h₄] at hzu
    rw [h₄, h₃, show Q t = R p from eq p, show Q g = R y from eq y]
    exact hsub r ((bridge r (a t)).1.mp htu) hzu
  intro y
  filter_upwards [(hw (A y)).1.eventually_mem (ha y), hR y] with t ht heq
  have hd := (bridge t (A y)).1.mpr ht
  refine ⟨hd, ?_⟩
  rw [eq y, (bridge t (a y.val)).2 hd]
  exact heq

end MMPCheck.Projective
end

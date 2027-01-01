/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the endpoint forms in the curve application.
-/
import AmbientCoverForm
import AmbientHolomorphic
import AmbientProjectiveCover
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurveforms

/-! # The prescribed ambient forms on the ordinary source curve

The linear tests determine projective point maps before either cover
is supplied. At each center the target potential is pulled back by the
given morphism. Holomorphic overlap germs then identify both forms on
every patch of the original covers.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Manifold
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry.PDE.RicciFlow ComplexManifold.PotentialCurrent
open scoped Manifold ContDiff

namespace MMPCheck.Projective

universe uChart

attribute [local instance] MvPolynomial.gradedAlgebra ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- Supply both projective atlases and identify any two forms returned by
the curve application, for every compatible source manifold structure. -/
theorem curve_covers {n t : ℕ} {X X' : Scheme.{0}} (π : X ⟶ X')
    (j : X ⟶ Proj (grading n)) [IsClosedImmersion j]
    (i' : X' ⟶ Proj (grading t)) [IsClosedImmersion i'] (s' : X' ⟶ Sℂ)
    (ht : i' ≫ projectiveBase t = s') (hj : j ≫ projectiveBase n = π ≫ s') :
    letI := ordinaryTopology (π ≫ s')
    letI := ordinaryTopology s'
    ∃ f : OverPoint (π ≫ s') → Projectivization ℂ (Fin (n + 1) → ℂ),
      Topology.IsClosedEmbedding f ∧
      (∀ (y : OverPoint (π ≫ s')) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous 1 →
        (P ∈ (j (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
          MvPolynomial.eval (f y).rep P = 0)) ∧
    ∃ f' : OverPoint s' → Projectivization ℂ (Fin (t + 1) → ℂ),
      Topology.IsClosedEmbedding f' ∧
      (∀ (y : OverPoint s') (P : MvPolynomial (Fin (t + 1)) ℂ), P.IsHomogeneous 1 →
        (P ∈ (i' (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
          MvPolynomial.eval (f' y).rep P = 0)) ∧
      ∀ {ι η : Type*} (A : KahlerCover (fun y => (f y).rep) ι)
        (B : KahlerCover (fun y => (f' y).rep) η),
      ∃ (aX : (Sℂ ⟶ X) → Fin (n + 1)) (PX : ∀ g, ({l // l ≠ aX g} → ℂ) → ℝ)
        (aY : (Sℂ ⟶ X') → Fin (t + 1)) (PY : ∀ g, ({l // l ≠ aY g} → ℂ) → ℝ),
      nativeDiscPointAtlas (grading n) (π ≫ s') j MvPolynomial.X
        (MvPolynomial.isHomogeneous_X ℂ) aX PX ∧
      nativeDiscPointAtlas (grading t) s' i' MvPolynomial.X
        (MvPolynomial.isHomogeneous_X ℂ) aY PY ∧
      ∀ (F : Type uChart) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
        [ChartedSpace F (OverPoint (π ≫ s'))] [IsManifold 𝓘(ℂ, F) ∞ (OverPoint (π ≫ s'))],
      nativeDiscPointCompatible n j F (fun y : OverPoint (π ≫ s') => y.val) →
      ∀ B₀ B₁ : Form F (OverPoint (π ≫ s')) 2,
      let m := fun y : OverPoint (π ≫ s') => y.val (IsLocalRing.closedPoint ℂ)
      let ε := fun y : OverPoint (π ≫ s') => nativeDiscPointEvaluation y.val
      nativeDiscPointCurveForms (F := F) n j m ε (fun x => aX x.val) (fun x => PX x.val) B₀ →
      nativeDiscPointCurveForms (F := F) t (π ≫ i') m ε (fun x => aY (x.val ≫ π))
        (fun x => PY (x.val ≫ π)) B₁ →
      ModelsCover A id B₀ ∧ ModelsCover B (complexPointMap (π ≫ s') s' π rfl) B₁ := by
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  obtain ⟨f, aX, hf, hl, HX⟩ := cover_projective_atlas (π ≫ s') j hj
  obtain ⟨f', aY, hf', hl', HY⟩ := cover_projective_atlas s' i' ht
  refine ⟨f, hf, hl, f', hf', hl', ?_⟩
  intro ι η A B
  obtain ⟨PX, hpx, hx⟩ := HX A
  obtain ⟨PY, hpy, hy⟩ := HY B
  refine ⟨aX, PX, aY, PY, hpx, hpy, ?_⟩
  intro F _ _ _ _ _ hc B₀ B₁ m ε h₀ h₁
  let r := fun y : OverPoint (π ≫ s') => y.val
  let q := complexPointMap (π ≫ s') s' π rfl
  have hq : Continuous q := ordinary_projective_morphism (π ≫ s') s' π rfl j i' hj ht
  have germs := ambient_pair_germs s' π j i' hj ht aX aY PX PY
    A.atCenter B.atCenter hx hy (id : OverPoint (π ≫ s') → _) continuous_id
  constructor
  · refine cover_form A id continuous_id ?_ ?_
    · intro x g hg
      exact ambient_holomorphic (π ≫ s') (𝟙 X) j hj f hl r hc.1 id
        (fun y => (Category.comp_id (r y)).symm) continuous_id hg
    exact ambient_model_germ h₀.1 (fun x => (germs x).1)
  · refine cover_form B q hq ?_ ?_
    · intro x g hg
      exact ambient_holomorphic s' π i' ht f' hl' r hc.1 q (fun _ => rfl) hq hg
    exact ambient_model_germ h₁.1 (fun x => (germs x).2)

end MMPCheck.Projective
end

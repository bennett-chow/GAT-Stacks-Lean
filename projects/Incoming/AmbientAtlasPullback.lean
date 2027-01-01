/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming proof.
-/
import AmbientAtlas
import AmbientAtlasDdc
import AmbientAtlasMorphism
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmodel

/-! # The prescribed source and target forms on the regular open -/

noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology Filter HomogeneousLocalization
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry.PDE.RicciFlow ComplexManifold.PotentialCurrent
open Manifold FCapacityReferenceVolumeRicciProof
open scoped ContDiff Manifold
open private atlas_patch from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointatlas

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra ComplexManifold.realIsManifold
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Both old potentials, the second one pulled back through the morphism,
agree as germs with the two scheme expressions on the regular source.
The regular locus can use the subtype inclusion for r. -/
theorem ambient_pair_germs {M X : Scheme.{0}} {m n : ℕ}
    (s : X ⟶ S) (p : M ⟶ X) (i : M ⟶ Proj (grading m)) (j : X ⟶ Proj (grading n))
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ projectiveBase m = p ≫ s) (hj : j ≫ projectiveBase n = s)
    (a : (S ⟶ M) → Fin (m + 1)) (b : (S ⟶ X) → Fin (n + 1))
    (Q : ∀ g, ({l // l ≠ a g} → ℂ) → ℝ) (R : ∀ g, ({l // l ≠ b g} → ℂ) → ℝ)
    (P : OverPoint (p ≫ s) → OverPoint (p ≫ s) → ℝ)
    (L : OverPoint s → OverPoint s → ℝ) :
    letI := ordinaryTopology (p ≫ s)
    letI := ordinaryTopology s
    (∀ y : OverPoint (p ≫ s), ∀ᶠ t in 𝓝 y,
      i (t.val (IsLocalRing.closedPoint ℂ)) ∈
        Proj.basicOpen (grading m) (MvPolynomial.X (a y.val)) ∧
      Q y.val (schemeRatios i (a y.val) t.val) = P y t) →
    (∀ y : OverPoint s, ∀ᶠ t in 𝓝 y,
      j (t.val (IsLocalRing.closedPoint ℂ)) ∈
        Proj.basicOpen (grading n) (MvPolynomial.X (b y.val)) ∧
      R y.val (schemeRatios j (b y.val) t.val) = L y t) →
    ∀ {V : Type*} [TopologicalSpace V] (r : V → OverPoint (p ≫ s)), Continuous r →
      let q := complexPointMap (p ≫ s) s p rfl ∘ r
      let H := fun y t => Q (r y).val (schemeRatios i (a (r y).val) (r t).val)
      let K := fun y t => R (q y).val (schemeRatios (p ≫ j) (b (q y).val) (r t).val)
      ∀ y, (H y =ᶠ[𝓝 y] (fun t => P (r y) (r t))) ∧
        (K y =ᶠ[𝓝 y] (fun t => L (q y) (q t))) := by
  let := ordinaryTopology (p ≫ s)
  let := ordinaryTopology s
  intro hQ hR V _ r hr q H K y
  have hq : Continuous q :=
    (ordinary_projective_morphism (p ≫ s) s p rfl i j hi hj).comp hr
  constructor
  · filter_upwards [hr.continuousAt.eventually (hQ (r y))] with t ht
    exact ht.2
  filter_upwards [hq.continuousAt.eventually (hR (q y))] with t ht
  have he : schemeRatios (p ≫ j) (b (q y).val) (r t).val =
      schemeRatios j (b (q y).val) (q t).val := by
    funext l
    let hv := isHomogeneous_X ℂ (σ := Fin (n + 1))
    exact atlas_patch (grading n) p j (r t).val _
      (Away.isLocalizationElem (𝒜 := grading n) (hv (b (q y).val)) (hv l))
  exact (congrArg (R (q y).val) he).trans ht.2

/-- In particular the model form returned by the linear application is the
form of the original representative. This works for either source or pullback. -/
theorem ambient_model_germ {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace V] [ChartedSpace E V]
    [IsManifold 𝓘(ℂ, E) ∞ V]
    {H P : V → V → ℝ} {C : Form E V 2} (hc : nativeDiscPointModel H C)
    (he : ∀ y, H y =ᶠ[𝓝 y] P y) : nativeDiscPointModel P C := by
  refine ⟨hc.1, ?_⟩
  intro y
  constructor
  · filter_upwards [(hc.2 y).1, (he y).eventually_nhds] with z hz hez
    exact hz.congr_of_eventuallyEq (EventuallyEq.symm hez)
  intro u w
  exact ((hc.2 y).2 u w).trans (localDdc_congr (he y) u w)

end MMPCheck.Projective
end

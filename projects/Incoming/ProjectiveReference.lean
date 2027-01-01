/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the ambient reference volume.
-/
import RegularProjection
import EqualProjectivePotentials
import LabelPullback

/-! # The reference measure on the entire regular target

The smooth target volume sees almost every label in the image of the
comparison open. The source metric is the metric of the pullback of
the prescribed target potentials, computed via the regular source.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Manifold MeasureTheory ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {M X Y : Scheme.{0}} [IsIntegral Y]
variable {E : Type*} {L V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace L] [ChartedSpace E L] [IsManifold 𝓘(ℂ, E) ∞ L] [T2Space L]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V] [T2Space V]
local notation "II" => 𝓘(ℝ, E)

set_option maxHeartbeats 1000000 in
-- The target is a dependent subtype of projective points with its regular atlas.
/-- The marked volume on the regular open equals the given ambient top
power on the entire regular target, extended by zero on its complement. -/
theorem projective_reference (π : X ⟶ Y) (p : M ⟶ Y) (s : Y ⟶ Sℂ)
    [TopologicalSpace (OverPoint s)] (n : ℕ) (j : Y ⟶ Proj (grading n)) [IsClosedImmersion j]
    (hj : j ≫ projectiveBase n = s) (hd : Order.krullDim Y = Module.finrank ℂ E)
    (r : L → (Sℂ ⟶ M))
    (hsec : nativeDiscPointSections E (fun x => r x (IsLocalRing.closedPoint ℂ))
      (fun x => nativeDiscPointEvaluation (r x)))
    (Ω : TopologicalSpace.Opens L) (W : TopologicalSpace.Opens Ω) [SigmaCompactSpace W]
    (ι : W → OverPoint s) (hι : Continuous ι) (inj : Function.Injective ι)
    (he : ∀ x, r x.val.val ≫ p = (ι x).val)
    (hr : ∀ x, IsRegularLocalRing (Y.presheaf.stalk (underlyingPoint s (ι x))))
    (cover : ∃ G : Y.Opens, Nonempty G ∧
      ∀ y : OverPoint s, underlyingPoint s y ∈ G → ∃ x, ι x = y)
    (rV : V → (Sℂ ⟶ X)) (i : Ω → V) (hi : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ i)
    (eq : ∀ x : W, (ι x).val = rV (i x) ≫ π)
    (a : (Sℂ ⟶ Y) → Fin (n + 1)) (P : ∀ g, ({l // l ≠ a g} → ℂ) → ℝ) :
    let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
    let hv : ∀ l, v l ∈ grading n 1 := MvPolynomial.isHomogeneous_X ℂ
    let z := fun y => rV y (IsLocalRing.closedPoint ℂ)
    let ev := fun y => nativeDiscPointEvaluation (rV y)
    let H := fun x y => P (rV x ≫ π) fun l => nativeDiscPatchEval (grading n) (π ≫ j) z ev
      (v (a (rV x ≫ π))) (Away.isLocalizationElem (hv (a (rV x ≫ π))) (hv l)) y
    let Z := {y : OverPoint s // IsRegularLocalRing (Y.presheaf.stalk (underlyingPoint s y))}
    let b := (Subtype.val : Z → OverPoint s)
    let rZ := fun y : Z => y.val.val
    let z' := fun y => rZ y (IsLocalRing.closedPoint ℂ)
    let ev' := fun y => nativeDiscPointEvaluation (rZ y)
    let K := fun x y => P (rZ x) fun l => nativeDiscPatchEval (grading n) j z' ev'
      (v (a (rZ x))) (Away.isLocalizationElem (hv (a (rZ x))) (hv l)) y
    ∀ [ChartedSpace E Z] [IsManifold 𝓘(ℂ, E) ∞ Z] [SigmaCompactSpace Z] [T2Space Z],
    nativeDiscPointCompatible n j E rZ →
    ∀ {B : Form E V 2} {C : Form E Z 2},
    nativeDiscPointModel H B → nativeDiscPointModel K C →
    ∀ (g : SmoothRiemannianMetric II W) (h : SmoothRiemannianMetric II Z),
    (∀ x v w, g.inner x v w =
      DifferentialForm.pullback (Subtype.val : W → Ω) contMDiff_subtype_val
        (DifferentialForm.pullback i (SchwarzPotential.contMDiff_real_of_complex hi) B)
          x ![v, canonicalRealTangentJ x w]) →
    (∀ x v w, h.inner x v w = C x ![v, canonicalRealTangentJ x w]) →
    letI : MeasurableSpace (OverPoint s) := borel _
    letI : MeasurableSpace Z := borel Z
    letI : MeasurableSpace W := borel W
    let F := ENNReal.ofReal ((Module.finrank ℂ E).factorial : ℝ)
    (F • riemannianVolumeMeasure II W g).map ι =
      (F • riemannianVolumeMeasure II Z h).map b := by
  intro v hv z ev H Z b rZ z' ev' K _ _ _ _ hc B C hB hC g h hg hh
  let : MeasurableSpace (OverPoint s) := borel _
  let : BorelSpace (OverPoint s) := ⟨rfl⟩
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  let : MeasurableSpace W := borel W
  let k : W → Z := fun x => ⟨ι x, hr x⟩
  have hk : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ k :=
    regular_projection p s j r hsec Ω W ι hι he hr hc
  have hinj : Function.Injective k := fun _ _ h => inj (congrArg b h)
  have heq := equal_projective_potentials (grading n) π j v hv a P rV rZ
    (fun x : W => i x) k eq
  have iso := label_pullback W i hi k hk hB hC heq g h hg hh
  apply full_label_volume g h ι b continuous_subtype_val.measurable k hk hinj (fun _ => rfl) iso
  obtain ⟨G, hG, hfull⟩ := cover
  filter_upwards [compatible_full s j hj b hc hd G hG h] with y hy
  obtain ⟨x, hx⟩ := hfull (b y) hy
  exact ⟨x, Subtype.ext hx⟩

end MMPCheck.Projective
end

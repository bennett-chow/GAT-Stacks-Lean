/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted construction of the comparison pole for the prescribed open.
-/
import OpenWeight
import AmbientCoverForm
import AmbientHolomorphic
import AmbientProjectiveCover
import AtlasLines
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtargetform
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgrading

/-! # The endpoint form and its pole on a prescribed resolution open

The ambient cover on the outgoing model gives a semipositive form B
on the compact resolution. Choose the open downstairs after fixing B.
The weight uses equations for the complement of this very open, so
its logarithm also tends to minus infinity at any extra deletions.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Set Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow FCapacityCanonicalApproximation
open DifferentialGeometry.DifferentialForm (pullback)
open scoped Manifold ContDiff _root_.Topology
open private atlas_patch from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointatlas
open private open_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenEndpoints

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra

variable {M X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

set_option maxHeartbeats 1600000 in
-- Identification of the restricted model compares two presentations of the chart ratios.
private theorem resolution_germ_pole {σ : Type*} {A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {β : Type*} [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (had : Algebra.adjoin (𝒜 0) (Set.range v) = ⊤)
    (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    (hs : nativeDiscPointSections E m ε)
    (a : Y → β) (P : ∀ y, ({l : β // l ≠ a y} → ℂ) → ℝ)
    (hg : nativeDiscPointGerms 𝒜 (p ≫ i) v hv m ε a P)
    (B : Form E Y 2) (hb : ∀ y, SemiposAt B y) :
    let K := fun y t => P y fun l => nativeDiscPatchEval 𝒜 (p ≫ i) m ε (v (a y))
      (Away.isLocalizationElem (hv (a y)) (hv l)) t
    nativeDiscPointModel K B →
    ∀ (V : X.Opens) (Ω : TopologicalSpace.Opens Y),
      (∀ y, y ∈ Ω ↔ p (m y) ∈ V) → Nonempty Ω →
      ∃ ℓ : C^∞⟮II, Ω; ℝ⟯, (∀ z : ℝ, IsCompact {x | z ≤ ℓ x}) ∧
        (∀ x, ℓ x ≤ 0) ∧ ∀ x, SemiposAt (manifoldDdc J ℓ ℓ.contMDiff +
          (1 : ℝ) • pullback (Subtype.val : Ω → Y) contMDiff_subtype_val B) x := by
  intro K hmodel V Ω hΩ hn
  let c := fun y : Y => chartAt E y
  have hc (y : Y) : c y ∈ IsManifold.maximalAtlas IC ∞ Y ∧ y ∈ (c y).source :=
    ⟨IsManifold.chart_mem_maximalAtlas y, mem_chart_source E y⟩
  obtain ⟨U, hu, hz, hglue⟩ :=
    native_disc_marking_pointambient 𝒜 (p ≫ i) v hv m ε a P c hs hc hg
  have hpatch (y : Y) : y ∈ (c y).source ∧ IsOpen (U y) ∧ U y ⊆ (c y).target ∧ c y y ∈ U y :=
    ⟨(hc y).2, hu y⟩
  obtain ⟨C, hC, _⟩ := native_disc_marking_pointforms c U (fun y => K y ∘ (c y).symm)
    (fun y => (hc y).1) hpatch (fun y z h => (hz y z h).2.2.2) hglue
  let R := fun H : Form E Y 2 => pullback (Subtype.val : Ω → Y) contMDiff_subtype_val H
  have hi : ContMDiff IC IC ∞ (Subtype.val : Ω → Y) := contMDiff_subtype_val
  have he : R B = R C := native_disc_marking_pointtargetform Ω Subtype.val hi c U K K B C
    hc (fun y => (hu y).2.2) hmodel hC (fun _ => rfl)
  have hpos (x : Ω) : SemiposAt (R B) x := by
    intro u
    unfold R
    rw [open_pair, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen Ω x u]
    exact hb x.val u
  refine open_comparison_pole 𝒜 v hv had p i V m ε Ω hs.1 hΩ hn (R B) hpos
    c U a P (fun y => (hc y).1) hpatch
    (fun y z h => (native_disc_marking_pointpatch 𝒜 (p ≫ i) v hv E m ε hs
      (c y) (hc y).1 z ((hu y).2.1 h) (a y) (hz y z h).1).1)
    (fun y z h => (hz y z h).2.1.of_le (by simp))
    (fun y => (hz y _ (hu y).2.2).2.2.1) ?_
  rw [he]
  exact hC.2.2 Ω hn

set_option maxHeartbeats 1800000 in
-- The projective germ and the smooth model share the same scheme evaluation.
/-- Pull the given cover through the actual morphism on complex points.
The comparison pole has coefficient one for the restriction of B to any
nonempty full inverse image of a Zariski open in the outgoing model. -/
theorem resolution_open_pole [IsIntegral M] (s : X ⟶ Sℂ) (p : M ⟶ X) {n : ℕ}
    (i : X ⟶ Proj (grading n)) [IsClosedImmersion i] (hi : i ≫ projectiveBase n = s)
    (r : Y → (Sℂ ⟶ M))
    (hs : nativeDiscPointSections E (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y)))
    (f : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hl : ∀ (y : OverPoint s) (g : MvPolynomial (Fin (n + 1)) ℂ), g.IsHomogeneous 1 →
      (g ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep g = 0)) :
    letI := ordinaryTopology s
    ∀ (q : Y → OverPoint s), (∀ y, (q y).val = r y ≫ p) → Continuous q →
    ∀ {ι : Type*} (A : KahlerCover (fun y => (f y).rep) ι),
      ∃ B : Form E Y 2, ModelsCover A q B ∧ (∀ y, SemiposAt B y) ∧
        ∀ (V : X.Opens) (Ω : TopologicalSpace.Opens Y),
          (∀ y, y ∈ Ω ↔ p (r y (IsLocalRing.closedPoint ℂ)) ∈ V) → Nonempty Ω →
          ∃ ℓ : C^∞⟮II, Ω; ℝ⟯, (∀ z : ℝ, IsCompact {x | z ≤ ℓ x}) ∧
            (∀ x, ℓ x ≤ 0) ∧ ∀ x, SemiposAt (manifoldDdc J ℓ ℓ.contMDiff +
              (1 : ℝ) • pullback (Subtype.val : Ω → Y) contMDiff_subtype_val B) x := by
  let := ordinaryTopology s
  intro q hq hcont ι A
  obtain ⟨f', a, _, hl', H⟩ := cover_projective_atlas s i hi
  have eq := atlas_lines_unique s i f' f hl' hl
  subst f'
  obtain ⟨P, hP, he⟩ := H A
  let m := fun y => r y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (r y)
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (r y)
  let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hv : ∀ b, v b ∈ grading n 1 := MvPolynomial.isHomogeneous_X ℂ
  let u := fun y => r y ≫ p
  have hu (y : Y) : u y ≫ s = 𝟙 _ := by
    change (r y ≫ p) ≫ s = 𝟙 _
    rw [← hq y]
    exact (q y).property
  have hg := (native_disc_marking_pointatlas (grading n) p s i v hv a P hP r hu hs).1
  let b := a ∘ u
  let Q := fun y => P (u y)
  obtain ⟨B, hB, _⟩ :=
    native_disc_marking_pointcurveforms n (p ≫ i) m ε b Q hs hg
  have had := (native_disc_marking_pointgrading n).2.1
  have hb := (native_disc_marking_pointpositive (grading n) (p ≫ i) v hv had
    E m ε B hs hB.2).1.2
  refine ⟨B, ?_, hb, resolution_germ_pole (grading n) v hv had p i m ε hs b Q hg B hb hB.1⟩
  refine cover_form A q hcont ?_ (ambient_model_germ hB.1 ?_)
  · intro y g h
    exact ambient_holomorphic s p i hi f hl r hs q hq hcont h
  intro y
  filter_upwards [hcont.continuousAt.eventually (he (q y))] with t ht
  change P (u y) (schemeRatios (p ≫ i) (a (u y)) (r t)) = A.atCenter (q y) (q t)
  have hrat : schemeRatios (p ≫ i) (a (u y)) (r t) =
      schemeRatios i (a (u y)) (q t).val := by
    rw [hq t]
    funext l
    exact atlas_patch (grading n) p i (r t) _
      (Away.isLocalizationElem (𝒜 := grading n) (hv (a (u y))) (hv l))
  rw [hrat, show u y = (q y).val from (hq y).symm]
  exact ht.2

end MMPCheck.Projective
end

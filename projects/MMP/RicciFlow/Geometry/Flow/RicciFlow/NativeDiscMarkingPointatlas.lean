/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlocaltrace
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Ambient Kähler germs on the projective models -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

/-- In a centered standard projective patch take a positive ambient
potential. On overlaps its change is locally a holomorphic real part on
the image. Only complex points over the specified structure map enter. -/
def nativeDiscPointAtlas {σ : Type*} {A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{0}}
    (s : X ⟶ Spec (CommRingCat.of ℂ)) (i : X ⟶ Proj 𝒜) {β : Type*}
    [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (a : (Spec (CommRingCat.of ℂ) ⟶ X) → β)
    (P : ∀ g, ({l : β // l ≠ a g} → ℂ) → ℝ) : Prop :=
  let x := fun g : Spec (CommRingCat.of ℂ) ⟶ X => g (IsLocalRing.closedPoint ℂ)
  let Z := fun g t (l : {l : β // l ≠ a g}) =>
    nativeDiscPatchEval 𝒜 i x (fun u => nativeDiscPointEvaluation u) (v (a g))
      (Away.isLocalizationElem (hv (a g)) (hv l)) t
  let W := fun g t => i (x t) ∈ Proj.basicOpen 𝒜 (v (a g))
  ∀ g, g ≫ s = 𝟙 _ → W g g ∧ ∃ U ∈ 𝓝 (Z g g),
    (∀ z ∈ U, ContDiffAt ℝ ∞ (P g) z ∧ ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P g) z w) ∧
    ∀ t, t ≫ s = 𝟙 _ → W g t → Z g t ∈ U →
      ∃ G : ({l : β // l ≠ a t} → ℂ) → ℂ, ContDiffAt ℂ 2 G (Z t t) ∧
        ∃ B ∈ 𝓝 (Z t t), ∀ u, u ≫ s = 𝟙 _ → W g u → W t u → Z g u ∈ U → Z t u ∈ B →
          P t (Z t u) - P g (Z g u) = (G (Z t u)).re

/-- Pull the actual potentials through a morphism. Chart membership,
the overlap formula and smoothness near each lifted point are conclusions. -/
def nativeDiscMarkingPointatlasContract : Prop :=
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {M X : Scheme.{0}}
    (p₀ : M ⟶ X) (s : X ⟶ Spec (CommRingCat.of ℂ)) (i : X ⟶ Proj 𝒜)
    {β : Type*} [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (a : (Spec (CommRingCat.of ℂ) ⟶ X) → β)
    (P : ∀ g, ({l : β // l ≠ a g} → ℂ) → ℝ),
    nativeDiscPointAtlas 𝒜 s i v hv a P →
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
      {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
      (r : Y → (Spec (CommRingCat.of ℂ) ⟶ M)),
      let m := fun y => r y (IsLocalRing.closedPoint ℂ)
      let ε := fun y => nativeDiscPointEvaluation (r y)
      let q := fun y => r y ≫ p₀
      (∀ y, q y ≫ s = 𝟙 _) → nativeDiscPointSections F m ε →
      nativeDiscPointGerms 𝒜 (p₀ ≫ i) v hv m ε (a ∘ q) (fun y => P (q y)) ∧
      ∀ y, ∀ᶠ t in 𝓝 y, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞
        (fun t => P (q y) fun l => nativeDiscPatchEval 𝒜 (p₀ ≫ i) m ε (v (a (q y)))
          (Away.isLocalizationElem (hv (a (q y))) (hv l)) t) t

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

private lemma atlas_patch {M X : Scheme.{0}} (p : M ⟶ X) (i : X ⟶ Proj 𝒜)
    (g : Spec (CommRingCat.of ℂ) ⟶ M) (f : A) (a : Away 𝒜 f) :
    nativeDiscPatchEval 𝒜 (p ≫ i)
      (fun t : Spec (CommRingCat.of ℂ) ⟶ M => t (IsLocalRing.closedPoint ℂ))
      (fun t => nativeDiscPointEvaluation t) f a g =
    nativeDiscPatchEval 𝒜 i
      (fun t : Spec (CommRingCat.of ℂ) ⟶ X => t (IsLocalRing.closedPoint ℂ))
      (fun t => nativeDiscPointEvaluation t) f a (g ≫ p) := by
  let y := g (IsLocalRing.closedPoint ℂ)
  let U := Proj.basicOpen 𝒜 f
  let b := i.app U (Proj.awayToSection 𝒜 f a)
  unfold nativeDiscPatchEval
  by_cases h : i (p y) ∈ U
  · rw [dite_eq_left (show (p ≫ i) y ∈ U from h),
      dite_eq_left (show i ((g ≫ p) (IsLocalRing.closedPoint ℂ)) ∈ U from h)]
    change nativeDiscPointEvaluation g
      (M.presheaf.germ (p ⁻¹ᵁ i ⁻¹ᵁ U) y h (p.app _ b)) = _
    rw [← p.germ_stalkMap_apply _ y h b]
    exact (ConcreteCategory.congr_hom (Scheme.stalkClosedPointTo_comp g p) _).symm
  · rw [dite_eq_right (show (p ≫ i) y ∉ U from h),
      dite_eq_right (show i ((g ≫ p) (IsLocalRing.closedPoint ℂ)) ∉ U from h)]

private lemma atlas_coords {M : Scheme.{0}} (i : M ⟶ Proj 𝒜)
    {β : Type*} [Fintype β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) (hs : nativeDiscPointSections F m ε)
    (b : β) [DecidableEq β] (y : Y) (hy : i (m y) ∈ Proj.basicOpen 𝒜 (v b)) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, {l : β // l ≠ b} → ℂ) ∞
      (fun t (l : {l : β // l ≠ b}) => nativeDiscPatchEval 𝒜 i m ε (v b)
        (Away.isLocalizationElem (hv b) (hv l)) t) y := by
  let U := Proj.basicOpen 𝒜 (v b)
  let Z := fun t (l : {l : β // l ≠ b}) => nativeDiscPatchEval 𝒜 i m ε (v b)
    (Away.isLocalizationElem (hv b) (hv l)) t
  have hc : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, {l : β // l ≠ b} → ℂ) ∞ Z y := by
    apply contMDiffAt_pi_space.mpr
    intro l
    let a := Away.isLocalizationElem (hv b) (hv l.val)
    apply hs.2 (i ⁻¹ᵁ U) _ hy (i.app U (Proj.awayToSection 𝒜 (v b) a))
    filter_upwards with t ht
    change nativeDiscPatchEval 𝒜 i m ε (v b) a t = _
    rw [nativeDiscPatchEval, dite_eq_left (show i (m t) ∈ Proj.basicOpen 𝒜 (v b) from ht)]
  rw [contMDiffAt_iff] at hc ⊢
  refine ⟨hc.1, ?_⟩
  simpa only [mfld_simps] using hc.2.restrict_scalars ℝ

/-- Every overlap is tested on the two actual charts. Shrinking inside
the first neighborhood keeps its potential defined around the second center. -/
theorem native_disc_marking_pointatlas : nativeDiscMarkingPointatlasContract := by
  intro σ A _ _ _ 𝒜 _ M X p₀ s i β _ _ v hv a P h F _ _ Y _ _ r m ε q hq hs
  let x := fun g : Spec (CommRingCat.of ℂ) ⟶ X => g (IsLocalRing.closedPoint ℂ)
  let Z := fun g t (l : {l : β // l ≠ a g}) =>
    nativeDiscPatchEval 𝒜 i x (fun u => nativeDiscPointEvaluation u) (v (a g))
      (Away.isLocalizationElem (hv (a g)) (hv l)) t
  let W := fun g t => i (x t) ∈ Proj.basicOpen 𝒜 (v (a g))
  let R := fun p y (l : {l : β // l ≠ a (q p)}) =>
    nativeDiscPatchEval 𝒜 (p₀ ≫ i) m ε (v (a (q p)))
      (Away.isLocalizationElem (hv (a (q p))) (hv l)) y
  have he (p y : Y) : R p y = Z (q p) (q y) := funext fun l =>
    atlas_patch 𝒜 p₀ i (r y) _ (Away.isLocalizationElem (hv (a (q p))) (hv l))
  have hd (p y : Y) (hy : W (q p) (q y)) :
      ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, {l : β // l ≠ a (q p)} → ℂ) ∞ (R p) y :=
    atlas_coords 𝒜 (p₀ ≫ i) v hv m ε hs _ _ hy
  have near (p : Y) {U : Set ({l : β // l ≠ a (q p)} → ℂ)} (hu : U ∈ 𝓝 (Z (q p) (q p))) :
      ∀ᶠ y in 𝓝 p, W (q p) (q y) ∧ Z (q p) (q y) ∈ U := by
    have hp : W (q p) (q p) := (h _ (hq p)).1
    have hc : Continuous (fun y => i (x (q y))) := (p₀ ≫ i).continuous.comp hs.1.1
    rw [← he] at hu
    filter_upwards [hc.continuousAt.eventually
      ((Proj.basicOpen 𝒜 (v (a (q p)))).isOpen.eventually_mem hp),
      (hd p p hp).continuousAt.eventually hu] with y hy hz
    exact ⟨hy, he p y ▸ hz⟩
  constructor
  · intro p
    obtain ⟨-, U, hu, hpos, hov⟩ := h _ (hq p)
    filter_upwards [(near p hu).eventually_nhds] with y hy
    obtain ⟨hw, hz⟩ := hy.self_of_nhds
    obtain ⟨hsm, hp⟩ := hpos _ hz
    obtain ⟨G, hG, B, hB, hg⟩ := hov _ (hq y) hw hz
    refine ⟨hw, ?_, ?_, G, ?_, ?_⟩
    · change ContDiffAt ℝ ∞ (P (q p)) (R p y)
      rwa [he]
    · change ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P (q p)) (R p y) w
      rwa [he]
    · change ContDiffAt ℂ 2 G (R y y)
      rwa [he]
    filter_upwards [hy, near y hB] with z h₁ h₂
    change P (q y) (R y z) - P (q p) (R p z) = (G (R y z)).re
    rw [he, he]
    exact hg _ (hq z) h₁.1 h₂.1 h₁.2 h₂.2
  intro p
  obtain ⟨-, U, hu, hpos, -⟩ := h _ (hq p)
  filter_upwards [near p hu] with y hy
  have hsm : ContDiffAt ℝ ∞ (P (q p)) (R p y) := (he p y).symm ▸ (hpos _ hy.2).1
  exact hsm.contMDiffAt.comp y (hd p y hy.1)

end DifferentialGeometry.PDE.RicciFlow
end

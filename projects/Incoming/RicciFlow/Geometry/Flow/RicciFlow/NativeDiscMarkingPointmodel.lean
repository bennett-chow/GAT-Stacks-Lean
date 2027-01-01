/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointatlas
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Regular reference forms in the prescribed affine gauge -/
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

/-- The form is the actual Levi form of the prescribed potentials
near their centers, on both real tangent slots. -/
def nativeDiscPointModel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℂ, F) ∞ V]
    (H : V → V → ℝ) (C : Form F V 2) : Prop :=
  IsClosedReal11 C ∧ ∀ y,
    (∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (H y) z) ∧
      ∀ u w : TangentSpace 𝓘(ℝ, F) y, C y ![u, w] = localDdc (H y) y u w

/-- Glue on the regular carrier itself, without compactness of that
carrier. Each actual projective atlas gives a unique closed form. -/
def nativeDiscMarkingPointmodelContract : Prop :=
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{0}} (i : X ⟶ Proj 𝒜)
    {β : Type*} [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type*} [TopologicalSpace V] [T2Space V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (m : V → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ)
    (a : V → β) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ),
    nativeDiscPointSections F m ε → nativeDiscPointGerms 𝒜 i v hv m ε a P →
    let H := fun p y => P p fun l => nativeDiscPatchEval 𝒜 i m ε (v (a p))
      (Away.isLocalizationElem (hv (a p)) (hv l)) y
    ∃! C : Form F V 2, nativeDiscPointModel H C

open private smooth_extension from RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest
open private forms_compare forms_glue from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointforms
open private atlas_coords from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointatlas
open private ambient_real_zero from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointambient

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)

private lemma model_glue [T2Space V] (H : V → V → ℝ)
    (hs : ∀ y, ∀ᶠ z in 𝓝 y, ContMDiffAt II 𝓘(ℝ) ∞ (H y) z)
    (ht : ∀ p, ∀ᶠ y in 𝓝 p, ∀ (c : OpenPartialHomeomorph V F),
      c ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ V → y ∈ c.source → ∀ w,
      nativeDiscLevi (H y ∘ c.symm - H p ∘ c.symm) (c y) w = 0) :
    ∃! C : Form F V 2, nativeDiscPointModel H C := by
  have he (y : V) : ∃ L : C^∞⟮II, V; ℝ⟯, ⇑L =ᶠ[𝓝 y] H y := by
    obtain ⟨O, hO, ho, hx⟩ := _root_.mem_nhds_iff.mp (hs y)
    obtain ⟨L, hL⟩ := smooth_extension (isCompact_singleton (x := y)) ho
      (singleton_subset_iff.mpr hx) (H y) (fun z hz => hO hz)
    exact ⟨L, hL y rfl⟩
  choose L hL using he
  let B := fun y => manifoldDdc J (L y) (L y).contMDiff
  have hover (p : V) : ∀ᶠ y in 𝓝 p, B y y = B p y := by
    filter_upwards [ht p, (hL p).eventually_nhds] with y hy hp
    change ⇑(L p) =ᶠ[𝓝 y] H p at hp
    let c := chartAt F y
    have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ V := IsManifold.chart_mem_maximalAtlas y
    have hcy : y ∈ c.source := mem_chart_source _ _
    have hct : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
      simpa only [ContinuousAt, c.left_inv hcy] using c.continuousAt_symm (c.map_source hcy)
    exact forms_compare (L y) (L p) c hc y hcy (H y ∘ c.symm) (H p ∘ c.symm)
      ((hL y).symm.comp_tendsto hct) (hp.symm.comp_tendsto hct) (hy c hc hcy)
  obtain ⟨C, hc, hb⟩ := forms_glue L B (fun _ => rfl) hover
  have pair (y : V) (u w : TangentSpace II y) : C y ![u, w] = localDdc (H y) y u w := by
    rw [hb, show B y = manifoldDdc J (L y) (L y).contMDiff from rfl,
      manifoldDdc_eq_localDdc, localDdc_congr (hL y)]
  refine ⟨C, ⟨hc, fun y => ⟨hs y, pair y⟩⟩, ?_⟩
  intro D hD
  apply ContMDiffSection.ext
  intro y
  ext t
  have hv : ![t 0, t 1] = t := by funext i; fin_cases i <;> rfl
  simpa only [hv] using ((hD.2 y).2 (t 0) (t 1)).trans (pair y (t 0) (t 1)).symm

private lemma model_bc {X : Scheme.{0}} {Y : Type*} (s : X ⟶ Spec (CommRingCat.of ℂ))
    (P : Y → (Spec (CommRingCat.of ℂ) ⟶ X)) (r : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (A : Form F V 2) (H : V → V → ℝ) (G : Y → (Spec (CommRingCat.of ℂ) ⟶ X) → ℝ)
    (hm : nativeDiscPointModel H A) (he : ∀ p v, r v = P p → H v = G p ∘ r) :
    nativeDiscPointBC s P r A G := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro g _
    exact ⟨⊤, 0, fun _ => 0, univ, fun _ => 0, by simp, isOpen_univ, mem_univ _,
      contDiffAt_const, fun _ _ _ _ => rfl⟩
  intro p v hz
  rw [← he p v hz]
  refine ⟨(hm.2 v).1, fun u w => ?_⟩
  change A v ![u, w] + localDdc (fun _ : V => (0 : ℝ)) v u w = _
  rw [localDdc_const, add_zero]
  exact (hm.2 v).2 _ _

/-- The overlap differences are real parts in regular projective coordinates.
This identifies the alternating forms in all directions and gives uniqueness. -/
theorem native_disc_marking_pointmodel : nativeDiscMarkingPointmodelContract := by
  intro σ A _ _ _ 𝒜 _ X i β _ _ v hv E _ _ _ Y _ _ _ _ m ε a P hs hg H
  let R := fun p y (l : {l : β // l ≠ a p}) =>
    nativeDiscPatchEval 𝒜 i m ε (v (a p)) (Away.isLocalizationElem (hv (a p)) (hv l)) y
  apply model_glue H
  · intro p
    filter_upwards [hg p] with y hy
    exact (contMDiffAt_iff_contDiffAt.mpr hy.2.1).comp y
      (atlas_coords 𝒜 i v hv m ε hs (a p) y hy.1)
  intro p
  filter_upwards [hg p] with y hy
  intro c hc hcy
  have hd : ContDiffAt ℂ ∞ (R y ∘ c.symm) (c y) := by
    have hd' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, {l : β // l ≠ a y} → ℂ) ∞ (R y) y := by
      apply contMDiffAt_pi_space.mpr
      intro l
      let U := Proj.basicOpen 𝒜 (v (a y))
      let e := Away.isLocalizationElem (hv (a y)) (hv l.val)
      apply hs.2 (i ⁻¹ᵁ U) _ (hg y).self_of_nhds.1 (i.app U (Proj.awayToSection 𝒜 _ e))
      filter_upwards with t ht
      change nativeDiscPatchEval 𝒜 i m ε (v (a y)) e t = _
      rw [nativeDiscPatchEval, dite_eq_left (show i (m t) ∈ U from ht)]
    have hd'' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, {l : β // l ≠ a y} → ℂ) ∞ (R y)
        (c.symm (c y)) := by rwa [c.left_inv hcy]
    exact contMDiffAt_iff_contDiffAt.mp
      (hd''.comp _ (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hcy)))
  obtain ⟨G, hG, he⟩ := hy.2.2.2
  have hz : (R y ∘ c.symm) (c y) = R y y := by rw [Function.comp_apply, c.left_inv hcy]
  change ContDiffAt ℂ 2 G (R y y) at hG
  rw [← hz] at hG
  apply ambient_real_zero (G ∘ R y ∘ c.symm) _ _ (hG.comp _ (hd.of_le (by simp)))
  have hct : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
    simpa only [ContinuousAt, c.left_inv hcy] using c.continuousAt_symm (c.map_source hcy)
  exact hct.eventually he

end DifferentialGeometry.PDE.RicciFlow
end

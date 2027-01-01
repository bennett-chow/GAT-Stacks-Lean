/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointforms
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Ambient potential germs in actual projective coordinates -/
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

/-- A smooth positive ambient potential around each image point. Transitions
on the image are locally real parts of holomorphic functions. -/
def nativeDiscPointGerms {σ : Type*} {A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {M : Scheme.{0}}
    (i : M ⟶ Proj 𝒜) {β : Type*} [Fintype β] [DecidableEq β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    {Y : Type*} [TopologicalSpace Y] (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (a : Y → β) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ) : Prop :=
  let Z := fun p y (l : {l : β // l ≠ a p}) =>
    nativeDiscPatchEval 𝒜 i m ε (v (a p)) (Away.isLocalizationElem (hv (a p)) (hv l)) y
  ∀ p, ∀ᶠ y in 𝓝 p, i (m y) ∈ Proj.basicOpen 𝒜 (v (a p)) ∧
    ContDiffAt ℝ ∞ (P p) (Z p y) ∧ (∀ w, w ≠ 0 → 0 < nativeDiscLevi (P p) (Z p y) w) ∧
    ∃ G : ({l : β // l ≠ a y} → ℂ) → ℂ, ContDiffAt ℂ 2 G (Z y y) ∧
      ∀ᶠ x in 𝓝 y, P y (Z y x) - P p (Z p x) = (G (Z y x)).re

/-- Pull back the ambient germs using the actual ratios. No derivative
of the projective morphism is assumed to be injective. -/
def nativeDiscMarkingPointambientContract : Prop :=
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {M : Scheme.{0}} (i : M ⟶ Proj 𝒜)
    {β : Type*} [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ∞ Y] (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (a : Y → β) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
    (c : Y → OpenPartialHomeomorph Y E),
    nativeDiscPointSections E m ε →
    (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ p ∈ (c p).source) →
    nativeDiscPointGerms 𝒜 i v hv m ε a P →
    let Z := fun p z (l : {l : β // l ≠ a p}) =>
      nativeDiscPatchEval 𝒜 i (m ∘ (c p).symm) (fun y => ε ((c p).symm y))
        (v (a p)) (Away.isLocalizationElem (hv (a p)) (hv l)) z
    let H := fun p => P p ∘ Z p
    ∃ U : Y → Set E, (∀ p, IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) ∧
      (∀ p, ∀ z ∈ U p, i (m ((c p).symm z)) ∈ Proj.basicOpen 𝒜 (v (a p)) ∧
        ContDiffAt ℝ ∞ (P p) (Z p z) ∧ (∀ w, w ≠ 0 → 0 < nativeDiscLevi (P p) (Z p z) w) ∧
        ContDiffAt ℝ ∞ (H p) z) ∧
      ∀ y p, y ∈ (c p).source → c p y ∈ U p → ∀ w,
        nativeDiscLevi (H y - H p ∘ c p ∘ (c y).symm) (c y y) w = 0

private lemma ambient_real_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E → ℂ) (f : E → ℝ) (x : E) (hf : ContDiffAt ℂ 2 F x)
    (he : f =ᶠ[𝓝 x] Complex.reCLM ∘ F) (v : E) : nativeDiscLevi f x v = 0 := by
  have h : nativeDiscLevi f x v = nativeDiscLevi (Complex.reCLM ∘ F) x v := by
    unfold nativeDiscLevi
    rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq]
  rw [h, (native_disc_pullback F Complex.reCLM x hf Complex.reCLM.contDiff.contDiffAt).2]
  have heq : fderiv ℝ Complex.reCLM = fun _ => Complex.reCLM :=
    funext fun _ => Complex.reCLM.hasFDerivAt.fderiv
  simp [nativeDiscLevi, heq]

/-- The overlap calculation takes place in the chart centered at the
intersection point. Only the ambient real part is differentiated there. -/
theorem native_disc_marking_pointambient : nativeDiscMarkingPointambientContract := by
  intro σ A _ _ _ 𝒜 _ M i β _ _ v hv E _ _ Y _ _ _ _ m ε a P c hs hc hp Z H
  let R := fun p y (l : {l : β // l ≠ a p}) =>
    nativeDiscPatchEval 𝒜 i m ε (v (a p)) (Away.isLocalizationElem (hv (a p)) (hv l)) y
  let good := fun p y => i (m y) ∈ Proj.basicOpen 𝒜 (v (a p)) ∧
    ContDiffAt ℝ ∞ (P p) (R p y) ∧ (∀ w, w ≠ 0 → 0 < nativeDiscLevi (P p) (R p y) w) ∧
    ∃ G : ({l : β // l ≠ a y} → ℂ) → ℂ, ContDiffAt ℂ 2 G (R y y) ∧
      ∀ᶠ x in 𝓝 y, P y (R y x) - P p (R p x) = (G (R y x)).re
  have hg : ∀ p, ∀ᶠ y in 𝓝 p, good p y := hp
  have ht (p) : Tendsto (c p).symm (𝓝 (c p p)) (𝓝 p) := by
    simpa only [ContinuousAt, (c p).left_inv (hc p).2] using
      (c p).continuousAt_symm ((c p).map_source (hc p).2)
  have hn (p) : ∀ᶠ z in 𝓝 (c p p), z ∈ (c p).target ∧ good p ((c p).symm z) :=
    ((c p).open_target.eventually_mem ((c p).map_source (hc p).2)).and
      ((ht p).eventually (hg p))
  choose U hu ho hx using fun p => _root_.mem_nhds_iff.mp (hn p)
  have hu' (p) (z) (hz : z ∈ U p) : z ∈ (c p).target ∧ good p ((c p).symm z) := hu p hz
  have hd (p) (z) (hz : z ∈ U p) : ContDiffAt ℂ ∞ (Z p) z := by
    have b := native_disc_marking_pointpatch 𝒜 i v hv E m ε hs (c p) (hc p).1
      z (hu' p z hz).1 (a p) (hu' p z hz).2.1
    exact contDiffAt_pi.mpr fun l => b.1.2.2 l
  refine ⟨U, fun p => ⟨ho p, fun _ h => (hu' p _ h).1, hx p⟩, ?_, ?_⟩
  · intro p z hz
    obtain ⟨hi, hP, hpos, -⟩ := (hu' p z hz).2
    exact ⟨hi, hP, hpos, hP.comp z ((hd p z hz).restrict_scalars ℝ)⟩
  intro y p hy hpy w
  have h : good p y := by
    simpa only [(c p).left_inv hy] using (hu' p _ hpy).2
  obtain ⟨G, hG, he⟩ := h.2.2.2
  have hz : Z y (c y y) = R y y := by
    change R y ((c y).symm (c y y)) = _
    rw [(c y).left_inv (hc y).2]
  rw [← hz] at hG
  apply ambient_real_zero (G ∘ Z y) _ _ (hG.comp _ ((hd y _ (hx y)).of_le (by simp)))
  filter_upwards [(ht y).eventually he, (ht y).eventually
    ((c p).open_source.eventually_mem hy)] with z h₁ h₂
  let x := (c y).symm z
  change P y (R y x) - P p (R p ((c p).symm (c p x))) = (G (R y x)).re
  rw [(c p).left_inv h₂]
  exact h₁

end DifferentialGeometry.PDE.RicciFlow
end

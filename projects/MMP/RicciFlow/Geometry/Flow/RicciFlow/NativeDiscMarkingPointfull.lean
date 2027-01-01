/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointretain

/-! # Retention on the full regular carrier -/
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

/-- Mark the terminal open in the positive-time carrier and its
further Zariski restrictions by the same target map and heat gaps. -/
def nativeDiscPointFull {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℂ, F) ∞ V] [T2Space V] [SigmaCompactSpace V]
    {X X' : Scheme.{0}} (p : X ⟶ X') (r : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (Z : TopologicalSpace.Opens V) [PreconnectedSpace Z]
    {N : Type*} [TopologicalSpace N] (q : Z → N) (h : SmoothRiemannianMetric 𝓘(ℝ, F) Z)
    (T : ℝ) (G : ℝ → N → N → ℝ) : Prop :=
  letI : SigmaCompactSpace Z := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) Z.isOpen)
  let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace Z := h.toPseudoMetricSpace
  nativeDiscMarkedLimit (fun z : Z => (z : Completion Z)) q T G ∧
    nativeDiscPointRetained (fun z : Z => p (r z.val (IsLocalRing.closedPoint ℂ))) q h T G

/-- The terminal parameterization may be any surjection from the
smaller regular comparison carrier. Agreeing there determines the
algebraic marking on the actual full regular open. -/
def nativeDiscMarkingPointfullContract : Prop :=
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {X X' : Scheme.{0}} (p : X ⟶ X') (i : X ⟶ Proj 𝒜)
    [IsClosedImmersion i] {β : Type*} [Fintype β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
      [T2Space V] [SigmaCompactSpace V] (r : V → (Spec (CommRingCat.of ℂ) ⟶ X))
      (Z : TopologicalSpace.Opens V) [PreconnectedSpace Z]
      {W : Type*} (j : W → Z) {N : Type*} [TopologicalSpace N] [T2Space N]
      (q₀ : W → N) (q : Z → N) (h : SmoothRiemannianMetric 𝓘(ℝ, F) Z)
      (T : ℝ) (G : ℝ → N → N → ℝ),
      nativeDiscPointCharts 𝒜 i v hv F r → Function.Surjective j →
      (∀ x, q (j x) = q₀ x) → 0 < T →
      (let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
       let : PseudoMetricSpace Z := h.toPseudoMetricSpace
       nativeDiscMarkedLimit (fun x => (j x : Completion Z)) q₀ T G) →
      nativeDiscPointFull p r Z q h T G

private lemma full_sections {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    {X : Scheme.{0}} (m : V → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ)
    (hs : nativeDiscPointSections F m ε) (Z : TopologicalSpace.Opens V) :
    nativeDiscPointSections F (fun z : Z => m z.val) (fun z => ε z.val) := by
  refine ⟨⟨hs.1.1.comp continuous_subtype_val, ?_⟩, ?_⟩
  · intro U z hz
    obtain ⟨E, hc, he⟩ := hs.1.2 U z.val hz
    exact ⟨E ∘ Subtype.val, fun a => (hc a).comp continuous_subtype_val.continuousAt,
      fun y => he y.val⟩
  intro U z hz a f hf
  obtain ⟨E, -, he⟩ := hs.1.2 U z.val hz
  have hE := hs.2 U z.val hz a (fun t => E t a) (Eventually.of_forall fun t ht => he t ht a)
  apply (hE.comp z (contMDiff_subtype_val (U := Z) z)).congr_of_eventuallyEq
  have hnear : ∀ᶠ y : Z in 𝓝 z, m y.val ∈ U :=
    (hs.1.1.comp continuous_subtype_val).continuousAt.eventually (U.isOpen.eventually_mem hz)
  filter_upwards [hf, hnear] with y hy hu
  exact (hy hu).trans (he y.val hu a).symm

private lemma full_mark {Z W N : Type*} [PseudoMetricSpace Z] [TopologicalSpace N]
    (j : W → Z) (hj : Function.Surjective j) (q₀ : W → N) (q : Z → N)
    (hq : ∀ x, q (j x) = q₀ x) (T : ℝ) (G : ℝ → N → N → ℝ)
    (hl : nativeDiscMarkedLimit (fun x => (j x : Completion Z)) q₀ T G) :
    nativeDiscMarkedLimit (fun z : Z => (z : Completion Z)) q T G := by
  obtain ⟨e, he, hu, h⟩ := hl
  refine ⟨e, ?_, fun f hf h' => hu f hf (fun x => (h' (j x)).trans (hq x)), h⟩
  intro z
  obtain ⟨x, rfl⟩ := hj z
  exact (he x).trans (hq x).symm

/-- First put the original marking on the full terminal open. The point
charts of the proper carrier provide all regular section evaluations,
so the deletion theorem applies to the same completion and rows. -/
theorem native_disc_marking_pointfull : nativeDiscMarkingPointfullContract := by
  intro σ A _ _ _ 𝒜 _ X X' p i _ β _ v hv ha F _ _ _ V _ _ _ _ _ r Z _ W j N _ _
    q₀ q h T G hr hj hq ht hl
  let m := fun y => r y (IsLocalRing.closedPoint ℂ)
  obtain ⟨-, ε, he, hc⟩ := hr
  have hs : nativeDiscPointSections F m ε := by
    apply native_disc_marking_pointsections 𝒜 i v hv ha F m ε
    intro y
    let c := chartAt F y
    have hy : y ∈ c.source := mem_chart_source _ _
    obtain ⟨b, hb⟩ := hc y (c y) (c.map_source hy)
    exact ⟨c, b, IsManifold.chart_mem_maximalAtlas y, hy, hb.self_of_nhds⟩
  let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace Z := h.toPseudoMetricSpace
  let : SigmaCompactSpace Z := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) Z.isOpen)
  have hmark := full_mark j hj q₀ q hq T G hl
  have : ∀ z : Z, IsLocalHom (ε z.val) := fun z => he z.val
  exact ⟨hmark, native_disc_marking_pointretain p (fun z : Z => m z.val)
    (fun z => ε z.val) q h T G (full_sections m ε hs Z) ht hmark⟩

end DifferentialGeometry.PDE.RicciFlow
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted matching on the projective common open.
-/
import CommonRegularOpen
import CommonHeat
import MatchedPair
import ProperMarkedSlices
import IncomingAmbientHeat
import OpenShortCurves
import ResolvedCenters

/-! # The paired theorem at the interface of the two model constructions

Use the incoming completion on the common open. Retain the full outgoing
intrinsic metric and the original morphism. The metric comparisons still
required are stated only on regular labels. The simultaneous cover follows
under an alternative set of uniform analytic hypotheses.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.AffineComplexCoordinates
open AlgebraicGeometry.ProjectiveComplexPoints
open Filter Metric Set Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace MMPCheck
open Projective

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Z V : Type} [TopologicalSpace Z] [TopologicalSpace V]
    [ChartedSpace F Z] [ChartedSpace E V]
    [IsManifold 𝓘(ℂ, F) ∞ Z] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space Z] [T2Space V] [ConnectedSpace Z] [ConnectedSpace V]
    [SigmaCompactSpace Z] [SigmaCompactSpace V]
    {X : Type} [TopologicalSpace X]

private local instance : MeasurableSpace Z := borel Z
private local instance : BorelSpace Z := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

local notation "vol" => riemannianVolumeMeasure 𝓘(ℝ, E) V

set_option maxHeartbeats 1500000 in
-- Match the dependent instances of the two regular manifolds and the common completion.
/-- Use the incoming probability rows and the proper outgoing slices
on one open. Keep both the reduction to three regular comparisons and
a sufficient condition for the finite centers in terms of smooth volumes. -/
theorem paired_models :
    ∀ {Y N : Scheme.{0}} [IsIntegral Y] [IsIntegral N]
    (r : Y ⟶ N) (s : N ⟶ Sℂ) (sY : Y ⟶ Sℂ) (hr : r ≫ s = sY)
    {m n : ℕ} (u : Y ⟶ Proj (grading m)) (v : N ⟶ Proj (grading n))
    [IsClosedImmersion u] [IsClosedImmersion v],
    u ≫ projectiveBase m = sY → v ≫ projectiveBase n = s →
    ∀ (G : N.Opens) [Nonempty G] [IsIso (r ∣_ G)],
    letI := ordinaryTopology sY
    letI := ordinaryTopology s
    let rC := complexPointMap sY s r hr
    let S := {y : OverPoint s | y.val (IsLocalRing.closedPoint ℂ) ∈ G}
    ∀ [CompactSpace (OverPoint sY)] [ChartedSpace F S]
      [IsManifold 𝓘(ℂ, F) ∞ S] [T2Space S] [ConnectedSpace S]
      (g₀ : SmoothRiemannianMetric 𝓘(ℝ, F) S),
    let : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace S := g₀.toPseudoMetricSpace
    let P := UniformSpace.Completion S
    let i := fun x : S => (x : P)
    let l := (Subtype.val : S → OverPoint s)
    ∀ {T τ L : ℝ} (hτ : τ ∈ Ioo 0 T), 0 < L →
    ∀ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Z) (p : Z → X) (π : X → OverPoint s)
      (ρ : ℝ → OverPoint s → Measure Z) (D : OverPoint s → OverPoint s → ℝ),
    CommonHeat hτ g p π ρ D → PrescribedHeat hτ g p π i l →
    ∀ (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V) (q : V → OverPoint sY),
    nativeDiscPointSource h L q id →
    ∀ f : OverPoint sY → Projectivization ℂ (Fin (m + 1) → ℂ),
    Topology.IsClosedEmbedding f →
    (∀ (y : OverPoint sY) (H : MvPolynomial (Fin (m + 1)) ℂ), H.IsHomogeneous 1 →
      (H ∈ (u (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep H = 0)) →
    AnalyticGerms E (fun y => (f y).rep) q → Order.krullDim Y = Module.finrank ℂ E →
    range q = {x : OverPoint sY | IsRegularLocalRing
      (Y.presheaf.stalk (x.val (IsLocalRing.closedPoint ℂ)))} →
    (∀ x : OverPoint sY, r (x.val (IsLocalRing.closedPoint ℂ)) ∈ G →
      IsRegularLocalRing (Y.presheaf.stalk (x.val (IsLocalRing.closedPoint ℂ)))) →
    RowDistance hτ g (π ∘ p) ρ D ∧ HasShortCurves i ∧
    ∃ _ : CompactSpace P, ∃ _ : Nonempty P, ∃ e : P ≃ₜ OverPoint s,
      (∀ x, e (i x) = l x) ∧ (∀ w : P → OverPoint s, Continuous w → (∀ x, w (i x) = l x) → w = e) ∧
      (∀ y z, dist (e.symm y) (e.symm z) = D y z) ∧
      ∃ k : S → V, Topology.IsOpenEmbedding k ∧ DenseRange k ∧ (∀ x, rC (q (k x)) = l x) ∧
      range k = {z : V | (q z).val (IsLocalRing.closedPoint ℂ) ∈ r ⁻¹ᵁ G} ∧
      (∀ t, ∀ᵐ z ∂vol (h t), z ∈ range k) ∧
      ∃ (A B : ℝ → Slice.{0} P) (a : ∀ t, S → (B t).space),
        (∀ t ∈ Ioo (-T) 0, Represents (g (T + t)) p π e (A t)) ∧
        markedAt (fun t => (A t).map) (𝓝[<] 0) ∧
        let d := fun t x y => (riemannianEDistOf (h t) (k x) (k y)).toReal
        let D₀ := fun x y => D (l x) (l y)
        (∀ x y, dist (i x) (i y) = D₀ x y) ∧
        (∀ t ∈ Ioo 0 L, Represents (h t) q rC e (B t) ∧
          OutgoingLift (h t) q rC e k (B t) (a t) ∧
          Continuous (a t) ∧ DenseRange (a t) ∧ HasShortCurves (a t) ∧
          (∀ x, (B t).map (a t x) = i x) ∧
          (∀ x y, dist (a t x) (a t y) = d t x y)) ∧
        (RegularCenters d D₀ → PairUpper d D₀ → PairLower d D₀ → SignedBounds A B) ∧
        (∀ {Q : Type*} [MetricSpace Q] (j : OverPoint s → Q), Continuous j → Function.Injective j →
          ∀ C : ℝ, 0 < C →
          (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x y, dist (j (l x)) (j (l y)) ≤ C * d t x y) →
          ∀ ν : Measure V, IsFiniteMeasure ν →
          (∀ᶠ t in 𝓝[>] (0 : ℝ), vol (h t) ≤ ν) →
          ∀ S' q' : ℝ, 0 < S' → 1 < q' →
          (∀ᶠ t in 𝓝[>] (0 : ℝ), OutgoingSobolev (h t) S' q') →
          PairUpper d D₀ → RegularCenters d D₀) := by
  intro Y N _ _ r s sY hr m n u v _ _ hu hv G _ _
  let := ordinaryTopology sY
  let := ordinaryTopology s
  intro rC S _ _ _ _ _ g₀ lc ms P i l T τ L hτ hL g p π ρ D heat prescribed
    h q hq f hf hl hg hd hreg hpre
  have left := heat.2.2.2 i l prescribed
  have hW : Nonempty (r ⁻¹ᵁ G) := ⟨inv (r ∣_ G) (Classical.choice inferInstance)⟩
  have den := regular_open_dense sY u hu f hf hl q hg hd (r ⁻¹ᵁ G) hW
  have hrange (x : OverPoint sY) (hx : r (x.val (IsLocalRing.closedPoint ℂ)) ∈ G) :
      x ∈ range q := by
    rw [hreg]
    exact hpre x hx
  have shifts (t : ℝ) (ht : t ∈ Ioo 0 L) : ∃ a b : ℝ, a < t ∧ t < a + b ∧
      nativeDiscPointSource (fun z => h (a + z)) b q id := by
    exact ⟨0, L, ht.1, by simpa only [zero_add] using ht.2, by simpa only [zero_add] using hq⟩
  obtain ⟨cp, np, e, he, hw, hD, k, ck, dk, hk, A, B, a, hA, ha, hi, hb, hbds⟩ :=
    matched_pair hL g p π h q rC i l continuous_subtype_val D left
      (fun e => outgoing_open r s sY hr u v hu hv G e h L hL q hrange den shifts)
  have hc := ordinary_projective_morphism sY s r hr u v hu hv
  obtain ⟨emb, eq⟩ := lift_range r s sY hr G q (source_embedding hL hq) hc k ck hk
  obtain ⟨ho, _⟩ := regular_open_length sY u hu f hf hl q hg hd (r ⁻¹ᵁ G) hW (h (L / 2))
  have hop : Topology.IsOpenEmbedding k := ⟨emb, eq.symm ▸ ho⟩
  have full : ∀ t, ∀ᵐ z ∂vol (h t), z ∈ range k := by
    intro t
    rw [eq]
    exact regular_open_full sY u hu f hf hl q hg hd (r ⁻¹ᵁ G) hW (h t)
  refine ⟨heat.1, completion_short_curves g₀, cp, np, e, he, hw, hD,
    k, hop, dk, hk, eq, full, A, B, a, hA, ha, hi, ?_, hbds, ?_⟩
  · intro t ht
    obtain ⟨rep, lift, ca, da, mark, dista⟩ := hb t ht
    obtain ⟨ho', conn, len⟩ := regular_open_length sY u hu f hf hl q hg hd (r ⁻¹ᵁ G) hW (h t)
    exact ⟨rep, lift, ca, da, open_short_curves (h t) ⟨_, ho'⟩ len k emb eq (a t) dista,
      mark, dista⟩
  apply volume_centers h k hop full e l D hD B a
  filter_upwards [Ioo_mem_nhdsGT hL] with t ht
  obtain ⟨_, _, ca, da, mark, dista⟩ := hb t ht
  refine ⟨ca, da, ?_, dista⟩
  intro x
  rw [mark, ← he, e.symm_apply_apply]

end MMPCheck
end

/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Convergence.Balls
import CheegerColdingNaber.Geometry.Manifold.EmbeddingTransport
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scaling

/-!
# Smooth compact-core transport under pointed convergence

For rescalings of one actual manifold, a fixed compact limit set has image radius
tending to zero in the original metric. Separated basepoints then give infinitely
many disjoint copies of any fixed compact smoothly embedded core. Every finite
family can also be transported through one common convergence chart.

The embedding output is Mathlib's canonical `IsSmoothEmbedding`, including its
local immersion normal form. The source core model may have corners. Sources:
CFSZ arXiv v2, proof of Proposition 7, p. 7; Chow, GSM245,
`tex/chow-lecture07.tex`, label `convergence definition`.
-/

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable (Q : PointedRiemannianManifold.{u, uE, uH} I) (p : ℕ → Q.M)
  (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
  {P : PointedRiemannianManifold.{u, uE, uH} I} {phi : ℕ → ℕ}

/-- A fixed compact set in a complete connected smooth limit has images inside
any prescribed positive unscaled radius when the metric factors tend to infinity. -/
theorem PointedRiemannianConvergenceMaps.eventually_image_compact_subset_unscaled_ball
    [PreconnectedSpace P.M]
    (F : PointedRiemannianConvergenceMaps
      ⟨fun i => (Q.repoint (p i)).scaleMetric (c i) (hc i)⟩ P phi) (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete P) (hscale : Tendsto (fun i => c (phi i)) atTop atTop)
    {K : Set P.M} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in atTop, K ⊆ F.source i ∧
      F.map i '' K ⊆ riemannianBallOf (I := I) (M := Q.M) Q.metric (p (phi i)) r := by
  have href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    intro i
    rw [hcanonical]
    rfl
  obtain ⟨A, hA, himage⟩ := F.exists_eventually_image_compact_subset_ball C href hcomplete hK
  have hlarge : ∀ᶠ i in atTop, A < Real.sqrt (c (phi i)) * r :=
    ((Real.tendsto_sqrt_atTop.comp hscale).atTop_mul_const hr).eventually
      (eventually_gt_atTop A)
  filter_upwards [himage, hlarge] with i hi hAi
  refine ⟨hi.1, ?_⟩
  intro y hy
  have hclosed := hi.2 hy
  change riemannianEDistOf (DifferentialGeometry.scaleMetric (c (phi i)) (hc (phi i)) Q.metric)
    (p (phi i)) y ≤ ENNReal.ofReal A at hclosed
  have hopen : y ∈ riemannianBallOf
      (DifferentialGeometry.scaleMetric (c (phi i)) (hc (phi i)) Q.metric)
      (p (phi i)) (Real.sqrt (c (phi i)) * r) :=
    hclosed.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hA.trans hAi)).mpr hAi)
  rwa [riemannianBallOf_scaleMetric] at hopen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
  {Ω : Type*} [TopologicalSpace Ω] [ChartedSpace G Ω] [CompactSpace Ω]

/-- Actual rescaling convergence maps give disjoint smooth copies of a fixed
compact core when the original centers are separated. The maps are the prescribed
tail of the convergence maps, not arbitrarily chosen embeddings. -/
theorem PointedRiemannianConvergenceMaps.exists_disjoint_smooth_core_copies
    [PreconnectedSpace P.M]
    (F : PointedRiemannianConvergenceMaps
      ⟨fun i => (Q.repoint (p i)).scaleMetric (c i) (hc i)⟩ P phi) (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete P) (hscale : Tendsto c atTop atTop) (hphi : StrictMono phi)
    (ι : Ω → P.M) (hι : Manifold.IsSmoothEmbedding J I ∞ ι) {r : ℝ} (hr : 0 < r)
    (hsep : Pairwise fun i j => 2 * r < (riemannianEDistOf Q.metric (p i) (p j)).toReal) :
    ∃ N : ℕ,
      (∀ n, range ι ⊆ F.source (n + N) ∧
        Manifold.IsSmoothEmbedding J I ∞ (F.map (n + N) ∘ ι : Ω → Q.M) ∧
        range (F.map (n + N) ∘ ι : Ω → Q.M) ⊆
          riemannianBallOf (I := I) (M := Q.M) Q.metric (p (phi (n + N))) r) ∧
      Pairwise fun i j => Disjoint (range (F.map (i + N) ∘ ι : Ω → Q.M))
        (range (F.map (j + N) ∘ ι : Ω → Q.M)) := by
  have hK : IsCompact (range ι) := isCompact_range hι.isEmbedding.continuous
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (F.eventually_image_compact_subset_unscaled_ball Q p c hc C hcanonical hcomplete
      (hscale.comp hphi.tendsto_atTop) hK hr)
  have hsource (n : ℕ) (x : Ω) : ι x ∈ F.source (n + N) :=
    (hN (n + N) (Nat.le_add_left N n)).1 (mem_range_self x)
  have hball (n : ℕ) : range (F.map (n + N) ∘ ι : Ω → Q.M) ⊆
      riemannianBallOf (I := I) (M := Q.M) Q.metric (p (phi (n + N))) r := by
    rintro _ ⟨x, rfl⟩
    exact (hN (n + N) (Nat.le_add_left N n)).2 ⟨ι x, mem_range_self x, rfl⟩
  refine ⟨N, ?_, ?_⟩
  · intro n
    exact ⟨(hN (n + N) (Nat.le_add_left N n)).1,
      (F.partialDiffeomorph (n + N)).comp_isSmoothEmbedding ι hι (hsource n), hball n⟩
  · intro i j hij
    rw [disjoint_range_iff]
    intro x y hxy
    have hi := hball i (mem_range_self x)
    have hj := hball j (mem_range_self y)
    change riemannianEDistOf Q.metric (p (phi (i + N))) (F.map (i + N) (ι x)) <
      ENNReal.ofReal r at hi
    change riemannianEDistOf Q.metric (p (phi (j + N))) (F.map (j + N) (ι y)) <
      ENNReal.ofReal r at hj
    change F.map (i + N) (ι x) = F.map (j + N) (ι y) at hxy
    rw [← hxy] at hj
    have hdist := riemannianEDistOf_triangle Q.metric (p (phi (i + N)))
      (F.map (i + N) (ι x)) (p (phi (j + N)))
    rw [riemannianEDistOf_comm Q.metric (F.map (i + N) (ι x))] at hdist
    have hle := hdist.trans (add_le_add hi.le hj.le)
    rw [← ENNReal.ofReal_add hr.le hr.le] at hle
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    have hne : phi (i + N) ≠ phi (j + N) :=
      fun hh => hij (Nat.add_right_cancel (hphi.injective hh))
    linarith [hsep hne]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- One actual convergence chart transports any finite family of compact smooth
embedded cores, preserving every composite map and pairwise disjointness. -/
theorem PointedRiemannianConvergenceMaps.exists_finite_smooth_family_transport
    {X : PointedRiemannianSeq.{u, uE, uH} I} {α : Type*} [Finite α]
    (F : PointedRiemannianConvergenceMaps X P phi) (ψ : α → Ω → P.M)
    (hψ : ∀ i, Manifold.IsSmoothEmbedding J I ∞ (ψ i))
    (hdisjoint : Pairwise fun i j => Disjoint (range (ψ i)) (range (ψ j))) :
    ∃ k : ℕ,
      (∀ i, range (ψ i) ⊆ F.source k ∧
        Manifold.IsSmoothEmbedding J I ∞ (F.map k ∘ ψ i)) ∧
      Pairwise fun i j => Disjoint (range (F.map k ∘ ψ i)) (range (F.map k ∘ ψ j)) := by
  have hcompact : IsCompact (⋃ i, range (ψ i)) :=
    isCompact_iUnion fun i => isCompact_range (hψ i).isEmbedding.continuous
  obtain ⟨k, hk⟩ := F.source_subset hcompact
  have hsource (i : α) (x : Ω) : ψ i x ∈ F.source k :=
    hk k le_rfl (mem_iUnion.mpr ⟨i, mem_range_self x⟩)
  refine ⟨k, ?_, ?_⟩
  · intro i
    refine ⟨?_, (F.partialDiffeomorph k).comp_isSmoothEmbedding (ψ i) (hψ i) (hsource i)⟩
    rintro _ ⟨x, rfl⟩
    exact hsource i x
  · intro i j hij
    rw [disjoint_range_iff]
    intro x y hxy
    exact (disjoint_range_iff.mp (hdisjoint hij) x y)
      ((F.partialDiffeomorph k).toPartialEquiv.injOn (hsource i x) (hsource j y) hxy)
end DifferentialGeometry.CheegerGromovCompactness

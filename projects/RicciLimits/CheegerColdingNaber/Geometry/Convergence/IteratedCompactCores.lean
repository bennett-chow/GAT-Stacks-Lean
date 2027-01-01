/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Convergence.CompactCores

/-!
# Two-stage smooth transport of compact cores

Compose the prescribed maps for a diverging rescaling limit with one common
chart for any finite family in a second pointed limit. The source core may
have corners. This is the two-level map composition in CFSZ arXiv v2, proof of
Proposition 7, p. 7. Existence of an ALE core remains a separate input.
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

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
  {Ω : Type*} [TopologicalSpace Ω] [ChartedSpace G Ω] [CompactSpace Ω]

/-- Actual maps for two pointed convergences carry every finite collection of
one compact core into a common approximating manifold, with disjoint images. -/
theorem PointedRiemannianConvergenceMaps.exists_finite_disjoint_core_composites
    [PreconnectedSpace P.M]
    (F : PointedRiemannianConvergenceMaps
      ⟨fun i => (Q.repoint (p i)).scaleMetric (c i) (hc i)⟩ P phi)
    (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete P) (hscale : Tendsto c atTop atTop) (hphi : StrictMono phi)
    (ι : Ω → P.M) (hι : Manifold.IsSmoothEmbedding J I ∞ ι)
    {r : ℝ} (hr : 0 < r)
    (hsep : Pairwise fun i j => 2 * r < (riemannianEDistOf Q.metric (p i) (p j)).toReal)
    {Y : PointedRiemannianSeq.{u, uE, uH} I} {χ : ℕ → ℕ}
    (G : PointedRiemannianConvergenceMaps Y Q χ) (m : ℕ) :
    ∃ N k : ℕ,
      (∀ i : Fin m, range ι ⊆ F.source (i + N) ∧
        range (F.map (i + N) ∘ ι) ⊆ G.source k ∧
        Manifold.IsSmoothEmbedding J I ∞ (G.map k ∘ F.map (i + N) ∘ ι)) ∧
      Pairwise fun i j : Fin m =>
        Disjoint (range (G.map k ∘ F.map (i + N) ∘ ι))
          (range (G.map k ∘ F.map (j + N) ∘ ι)) := by
  obtain ⟨N, hN, hdis⟩ := F.exists_disjoint_smooth_core_copies
    Q p c hc C hC hcomplete hscale hphi ι hι hr hsep
  let ψ (i : Fin m) : Ω → Q.M := F.map (i + N) ∘ ι
  have hψ (i : Fin m) : Manifold.IsSmoothEmbedding J I ∞ (ψ i) := (hN i).2.1
  have hpair : Pairwise fun i j : Fin m => Disjoint (range (ψ i)) (range (ψ j)) := by
    intro i j hij
    exact hdis (fun heq => hij (Fin.ext heq))
  obtain ⟨k, hk, hdk⟩ := G.exists_finite_smooth_family_transport ψ hψ hpair
  exact ⟨N, k, fun i => ⟨(hN i).1, (hk i).1, (hk i).2⟩, hdk⟩
end DifferentialGeometry.CheegerGromovCompactness

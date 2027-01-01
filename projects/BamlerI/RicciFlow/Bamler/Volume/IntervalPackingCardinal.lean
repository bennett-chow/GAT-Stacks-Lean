/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.IntervalFiniteSlab
import RicciFlow.Bamler.Volume.PackingCardinal
import RicciFlow.Geometry.Flow.RicciFlow.Interval

/-!
# Finite transport packing on an arbitrary Ricci flow time interval

Each finite packing is placed in its own admitted closed restriction.
The same actual kernel, metric, volumes and dimensional coefficient are
retained. No closed slab containing the whole original neighborhood or
an arbitrary subset of it is assumed.

This is the actual-Ricci cardinality dependency for the general-interval
version of Bamler I, arXiv:2008.07093v3, `Thm_covering`. The broader printed
super-Ricci scope and ambient convention obligations remain separate.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Volume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same dimensional bound holds for every finite disjoint packing
on an arbitrary actual Ricci flow interval. The lower buffer is admitted;
no global upper endpoint or common closed restriction is supplied. -/
theorem card_transportPackingOn_le
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hJ : OrdConnected J) (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    (p₀ : TimePoint M J) {r A Tminus Tplus Λ lam : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hTm : 0 ≤ Tminus) (hTp : 0 ≤ Tplus)
    (hΛ : 0 < Λ) (hpast : p₀.2.1 - (Tminus + Λ ^ 2) * r ^ 2 ∈ J)
    (hlam : 0 < lam) (hlammax : lam ≤ Λ)
    (hn : 0 < Module.finrank ℝ E) (F : Finset (TimePoint M J))
    (hF : (F : Set (TimePoint M J)) ⊆ transportNeighborhoodOn g K hK hJ p₀
      (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2))
    (hdis : Set.PairwiseDisjoint (F : Set (TimePoint M J))
      (fun p => transportBallOn g K hK hJ p (lam * r / 3))) :
    (F.card : ℝ) ≤ transportCoveringConstant (Module.finrank ℝ E) A Tminus Tplus Λ /
      lam ^ (Module.finrank ℝ E + 2) := by
  classical
  let L := p₀.2.1 - (Tminus + Λ ^ 2) * r ^ 2
  let ℓ := lam * r / 3
  have hLp₀ : L < p₀.2.1 := by
    dsimp only [L]
    exact sub_lt_self _ (mul_pos
      (add_pos_of_nonneg_of_pos hTm (sq_pos_of_pos hΛ)) (sq_pos_of_pos hr))
  have hLsource : L ≤ p₀.2.1 - Tminus * r ^ 2 := by
    dsimp only [L]
    nlinarith only [mul_nonneg (sq_nonneg Λ) (sq_nonneg r)]
  have hlower (p : TimePoint M J) (hp : p ∈ F) : L ≤ p.2.1 := by
    obtain ⟨_, _, ht, _, _⟩ := hF hp
    exact hLsource.trans ht
  obtain ⟨B, hLB, hsub, hp₀time, htimes⟩ :=
    TimePoint.exists_common_closed_slab hJ p₀ hpast hLp₀ F hlower
  let D := RealTimeInterval.closed L B hLB.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hS : IsSolutionOn S :=
    (hflow.mono hsub).isSolutionOn (D := D) (uniqueDiffOn_Icc hLB)
  have hg : MetricFamilyLocallySmoothOn g L B :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hsub
  have hKclosed : IsEvolvingHeatKernel g L B K := hK L B hLB hsub
  let p₀' : SlabPoint M L B := ⟨p₀.1, ⟨p₀.2.1, hp₀time⟩⟩
  let e : {p // p ∈ F} ↪ SlabPoint M L B :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2.1, htimes p.1 p.2⟩⟩
      inj' := by
        intro p q hpq
        apply Subtype.ext
        apply Prod.ext
        · exact congrArg (fun z : SlabPoint M L B => z.1) hpq
        · apply Subtype.ext
          exact congrArg (fun z : SlabPoint M L B => z.2.1) hpq }
  let F' := F.attach.map e
  have he (p : {p // p ∈ F}) : timePointEmbedding hsub (e p) = p.1 := rfl
  have hp₀eq : timePointEmbedding hsub p₀' = p₀ := rfl
  have hF' : (F' : Set (SlabPoint M L B)) ⊆
      transportNeighborhood g K hKclosed p₀'
        (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2) := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
    have hmem : e q ∈ timePointEmbedding hsub ⁻¹'
        transportNeighborhoodOn g K hK hJ (timePointEmbedding hsub p₀')
          (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2) := by
      change timePointEmbedding hsub (e q) ∈
        transportNeighborhoodOn g K hK hJ (timePointEmbedding hsub p₀')
          (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)
      rw [he, hp₀eq]
      exact hF q.2
    rw [transportNeighborhoodOn_preimage g K hK hJ hsub hKclosed p₀'
      (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2) hLsource] at hmem
    exact hmem
  have hℓscale : ℓ ^ 2 ≤ Λ ^ 2 * r ^ 2 := by
    have hscale : (lam * r) ^ 2 ≤ Λ ^ 2 * r ^ 2 := by
      rw [mul_pow]
      gcongr
    dsimp only [ℓ]
    nlinarith only [hscale, sq_nonneg (lam * r)]
  have hsmallpast (p : {p // p ∈ F}) : L ≤ (e p).2.1 - ℓ ^ 2 := by
    obtain ⟨_, _, ht, _, _⟩ := hF p.2
    change L ≤ p.1.2.1 - ℓ ^ 2
    dsimp only [L]
    nlinarith only [ht, hℓscale]
  have hdis' : Set.PairwiseDisjoint (F' : Set (SlabPoint M L B))
      (fun p => transportBall g K hKclosed p ℓ) := by
    intro p hp q hq hpq
    obtain ⟨p', _, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨q', _, rfl⟩ := Finset.mem_map.mp hq
    have hne : p'.1 ≠ q'.1 := by
      intro h
      exact hpq (congrArg e (Subtype.ext h))
    have hd := hdis p'.2 q'.2 hne
    rw [← he p', ← he q'] at hd
    have hpre := hd.preimage (timePointEmbedding hsub)
    rw [transportBallOn_preimage g K hK hJ hsub hKclosed (e p') ℓ (hsmallpast p'),
      transportBallOn_preimage g K hK hJ hsub hKclosed (e q') ℓ (hsmallpast q')] at hpre
    exact hpre
  have hbound := card_transportPacking_le S hS hKclosed hg
    (fun _ ht => ht) (fun _ ht => ht) p₀' hr hA hTm hTp hΛ
    (show L ≤ p₀'.2.1 - (Tminus + Λ ^ 2) * r ^ 2 from le_rfl)
    hlam hlammax hn F' hF' hdis'
  simpa only [F', Finset.card_map, Finset.card_attach] using hbound

end RicciFlow.Bamler.Volume

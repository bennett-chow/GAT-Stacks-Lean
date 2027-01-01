/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.RefinedBufferedStrongStratificationCover
import RicciFlow.Bamler.MetricFlow.RicciFlowOn
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-! # Refined strong source covers in the original full metric flow -/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open Bamler.MetricFlow
open scoped Manifold ContDiff NNReal ENNReal
namespace Bamler.SmoothFlow
universe u
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Refined strong covers in the same original full metric flow. -/
theorem exists_finset_refined_strong_cover_of_ricciFlowOn
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {a T Y τ₀ ε : ℝ} (hT : IsGreatest J.carrier T) (ha : a ∈ J.carrier)
    (p : M) (k : ℕ) (A Tm σ ρ : ℝ≥0)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hσ : (σ : ℝ) ∈ Ioo (0 : ℝ) ε)
    (hρ : (ρ : ℝ) ∈ Ioc (0 : ℝ) 1) (hτ₀ : 0 < τ₀)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - τ₀) T p)
    (hanchor : a ≤ T - τ₀) (hpast : a ≤ T - (Tm : ℝ) - ε ^ 2 / 4) :
    let F := metricFlowOfRicciFlowOn hinterval hf hK
    let o : F.SpaceTime := ⟨⟨T, hT.1⟩, p⟩
    let hbase : T - (Tm : ℝ) ∈ J.carrier :=
      hinterval.out ha hT.1
        ⟨by nlinarith only [hpast, sq_nonneg ε], sub_le_self _ Tm.coe_nonneg⟩
    let Q : Set F.SpaceTime :=
      {z | (z.point, (z.time : ℝ)) ∈
        scaleNormalizedStrongQuantitativeStratum S K ε k σ (ENNReal.ofReal ε)} ∩
        F.parabolicNeighborhood o A Tm 0 hbase
    ∃ c : Finset F.SpaceTime, (c : Set F.SpaceTime) ⊆ Q ∧
      (c.card : ℝ) ≤ continuousRefinedBufferedStrongCoverConstant
        (Module.finrank ℝ E) (((Y, ⟨τ₀, hτ₀⟩), (A, Tm, 0), ⟨ε, hε.1⟩), ⟨ρ, hρ.1⟩) *
        (σ : ℝ) ^ (-(k : ℝ) - ε) ∧
      ∀ z ∈ Q, ∃ q ∈ c,
        ∃ hq : (q.time : ℝ) - ((ρ * (σ / 8)) ^ 2 : ℝ≥0) ∈ J.carrier,
          z ∈ F.parabolicNeighborhood q (ρ * (σ / 8)) ((ρ * (σ / 8)) ^ 2) ((ρ * (σ / 8)) ^ 2) hq
    := by
  classical
  intro F o hbase Q
  have haT : a < T := lt_of_le_of_lt hanchor (sub_lt_self T hτ₀)
  have hcarrier : Icc a T ⊆ J.carrier := hinterval.out ha hT.1
  have hS : IsSolutionOn S := hf.isSolutionOn_of_ordConnected hinterval haT hcarrier
  have hg : MetricFamilyLocallySmoothOn S.base.metric a T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hf.metric_local_extension hcarrier
  have hflow : Ioo a T ⊆ J.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hcarrier)).trans hregular
  let hKs := hK a T haT hcarrier
  have hiff (x y : F.SpaceTime) (hx : (x.time : ℝ) ∈ Icc a T)
      (hy : (y.time : ℝ) ∈ Icc a T) (B m l : ℝ≥0)
      (hxm : a ≤ (x.time : ℝ) - m) :
      y ∈ F.parabolicNeighborhood x B m l
        (hcarrier ⟨hxm, (sub_le_self _ m.coe_nonneg).trans hx.2⟩) ↔
      (y.point, (y.time : ℝ)) ∈ kernelParabolicNeighborhood hKs
        (x.point, (x.time : ℝ)) B m l := by
    let x' : SlabPoint M a T := (x.point, ⟨x.time, hx⟩)
    let y' : SlabPoint M a T := (y.point, ⟨y.time, hy⟩)
    refine Iff.trans (b := y' ∈ transportNeighborhood S.base.metric K hKs x' B m l) ?_ ?_
    · exact mem_parabolicNeighborhood_evolvingMetricFlowOfSuperRicciFlowOn_iff
        hinterval _ _ _ haT.le ha hT.1 x' y' B m l hxm
    · exact (Set.ext_iff.mp
        (preimage_kernelParabolicNeighborhood_slab hKs x' B m l) y').symm
  let Q' : Set (M × ℝ) := scaleNormalizedStrongQuantitativeStratum S K ε k σ
    (ENNReal.ofReal ε) ∩ kernelParabolicNeighborhood hKs (p, T) A Tm 0
  have hpast0 : a ≤ T - (Tm : ℝ) := by nlinarith only [hpast, sq_nonneg ε]
  have hQtime (z : M × ℝ) (hz : z ∈ Q') : z.2 ∈ Icc a T := by
    have htime := kernelParabolicNeighborhood_time_bounds hKs hz.2
    exact ⟨hpast0.trans htime.2.2.1, htime.2.2.2.1⟩
  have htarget (z : F.SpaceTime) (hz : z ∈ Q) :
      (z.point, (z.time : ℝ)) ∈ Q' := by
    have hztime : (z.time : ℝ) ∈ Icc a T :=
      ⟨hpast0.trans hz.2.choose, hT.2 z.time.2⟩
    exact ⟨hz.1, (hiff o z ⟨haT.le, le_rfl⟩ hztime A Tm 0 hpast0).mp hz.2⟩
  obtain ⟨u, huQ, hcard, hcover⟩ :=
    exists_finset_refined_buffered_strong_cover
      k (p, T) A Tm 0 σ ρ hε hσ hρ hτ₀ hS hKs hg hflow hcarrier Q' subset_rfl
      hN hanchor hpast
  let lift : {z // z ∈ u} → F.SpaceTime := fun z =>
    ⟨⟨z.val.2, hcarrier (hQtime z.val (huQ z.property))⟩, z.val.1⟩
  let c : Finset F.SpaceTime := u.attach.image lift
  have hctime (q : {z // z ∈ u}) : ((lift q).time : ℝ) ∈ Icc a T :=
    hQtime q.val (huQ q.property)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
    have hw := huQ w.property
    exact ⟨hw.1, (hiff o (lift w) ⟨haT.le, le_rfl⟩ (hctime w) A Tm 0 hpast0).mpr hw.2⟩
  · have hcu : c.card ≤ u.card := by
      exact (Finset.card_image_le).trans_eq Finset.card_attach
    exact (Nat.cast_le.mpr hcu).trans hcard
  · intro z hz
    have hz' := htarget z hz
    obtain ⟨w, hw, hball⟩ := Set.mem_iUnion₂.mp (hcover hz')
    let w' : {z // z ∈ u} := ⟨w, hw⟩
    have htime := kernelParabolicNeighborhood_time_bounds hKs hball
    have hp : ((lift w').time : ℝ) - ((ρ * (σ / 8)) ^ 2 : ℝ≥0) ∈ J.carrier :=
      hcarrier ⟨htime.1, (sub_le_self _ ((ρ * (σ / 8)) ^ 2).coe_nonneg).trans (hctime w').2⟩
    refine ⟨lift w', Finset.mem_image.mpr ⟨w', Finset.mem_attach _ _, rfl⟩, hp, ?_⟩
    exact (hiff (lift w') z (hctime w') (hQtime _ hz')
      (ρ * (σ / 8)) ((ρ * (σ / 8)) ^ 2) ((ρ * (σ / 8)) ^ 2) htime.1).mpr hball

end Bamler.SmoothFlow

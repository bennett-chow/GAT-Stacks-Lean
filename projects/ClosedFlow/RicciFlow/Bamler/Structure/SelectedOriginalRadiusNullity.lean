/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalRadiusNullity
import RicciFlow.Bamler.Structure.TerminalNeighborhoodNullity
import RicciFlow.Bamler.Structure.CanonicalOriginalRadiusSourceCoverAtlas

/-! # Nullity for the radius on the original selected limit

The local estimates keep the atlas centers on their original terminal cylinder.
Only the measured set is restricted to a smaller closed time band. A countable
exhaustion gives a common exceptional set for all later conjugate kernels.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlow Bamler.SmoothFlow Bamler.MetricFlow.Correspondence
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u v
namespace RicciFlow.Bamler.Structure

private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf

/-- The original selected limit has a common conull set of slice times when its
same radius satisfies the source-exponent covers. This is the assembly engine;
the canonical application below obtains the covers from the Δ = 1 theorem. -/
theorem radius_zero_ae_measureZeroSubset_of_original_source_covers
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    {D : ℕ → RealTimeInterval} (S : ∀ i, SolutionOn (I := 𝓡 n) (M := M i) (D i))
    (hi : ∀ i, OrdConnected (D i).carrier)
    (hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
    (hf : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (S i).base.metric (D i).carrier)
    {K : ∀ i, KernelFunction (M i)}
    (hK : ∀ i, IsEvolvingHeatKernelOn (S i).base.metric (D i).carrier (K i))
    {T τ₀ Y : ℝ} (hT : ∀ i, IsGreatest (D i).carrier T)
    (hτ₀ : 0 < τ₀) (hanchor : ∀ᶠ i in atTop, T - τ₀ ∈ (D i).carrier)
    (p : ∀ i, M i)
    (hN : ∀ᶠ i in atTop, -Y ≤
      pointedNashEntropy (S i).base.metric (K i) (T - τ₀) T (p i)) :
    ∀ {Iinf 𝓐 J : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf),
      let sources : ∀ i, MetricFlowPair.{u} (D i).carrier := fun i =>
        MetricFlowPair.ofConjugateHeatFlowSupport
          ((metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)).conjugateHeatKernelOfGreatest
            (hT i) (p i))
      let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun i => (D i).carrier)
      let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o =>
        match o with | none => Pinf | some i => sources i
      ∀ (C : Correspondence.{u, v} (fun o => (P o).flow) 𝓐),
        MetricFlowPair.ConvergesWithinOnCompacts P C J →
        OrdConnected Iinf → OrdConnected Pinf.times →
        (∀ t ∈ Pinf.times, ∃ s ∈ Pinf.times, s < t) →
        Pinf.flow.IsHConcentrated (bamlerHn n) →
        ∀ (hTInf : IsGreatest Pinf.times T)
          (pInf : Pinf.flow.Slice ⟨T, hTInf.1⟩)
          (R : Pinf.flow.SpaceTime → ℝ≥0∞),
          (∀ (A Tm : ℝ≥0) (η : Ioi (0 : ℝ)),
            T - (Tm : ℝ) - (η : ℝ) ^ 2 ∈ Pinf.times →
            ∃ r₀ C₀ : ℝ, 0 < r₀ ∧ 0 ≤ C₀ ∧
              ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
              ∀ hbase : T - (Tm : ℝ) ∈ Pinf.times,
                let V : Set Pinf.flow.SpaceTime :=
                  {z | (z.time : ℝ) < T ∧ R z ≤ (r : ℝ≥0∞)} ∩
                    Pinf.flow.parabolicNeighborhood ⟨⟨T, hTInf.1⟩, pInf⟩ A Tm 0 hbase
                ∃ c : Finset Pinf.flow.SpaceTime, (c : Set _) ⊆ V ∧
                  (c.card : ℝ) ≤ C₀ *
                    (r : ℝ) ^ (-(n : ℝ) - 2 + 1 - (η : ℝ)) ∧
                  ∀ z ∈ V, ∃ q ∈ c,
                    ∃ hq : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times,
                      z ∈ Pinf.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hq) →
          ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
            ∀ t : Pinf.times, (t : ℝ) < T → (t : ℝ) ∈ G →
              Pinf.flow.IsMeasureZeroSubset t
                {y | R (⟨t, y⟩ : Pinf.flow.SpaceTime) = 0} := by
  intro Iinf 𝓐 J Pinf sources domains P C hconv hIinf hTimes hleft hH hTInf pInf R hcover
  let E : Set Pinf.flow.SpaceTime := {z | R z = 0 ∧ (z.time : ℝ) < T}
  have hlocal : ∀ a b u v : ℝ, a ∈ Pinf.times → a < b → b < u → u ≤ v → v < T →
      ∀ A : ℝ≥0, ∀ hb : b ∈ Pinf.times,
        let Tm : ℝ≥0 := ⟨T - b, sub_nonneg.mpr (hTInf.2 hb)⟩
        ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
          ∀ t : Pinf.times, (t : ℝ) ∈ Icc u v → (t : ℝ) ∈ G →
            (Pinf.conjugate.probability t : Measure (Pinf.flow.Slice t)) {y |
              (⟨t, y⟩ : Pinf.flow.SpaceTime) ∈ E ∩
                Pinf.flow.parabolicNeighborhood ⟨⟨T, hTInf.1⟩, pInf⟩ A Tm 0
                  (by
                    change T - (T - b) ∈ Pinf.times
                    simpa only [sub_sub_self] using hb)} = 0 := by
    intro a b u v ha hab hbu huv hvT A hb Tm
    let η : ℝ := min (1 / 2) ((b - a) / 2)
    have hη : 0 < η := lt_min (by norm_num) (by linarith only [hab])
    have hηone : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hηsq : η ^ 2 < b - a := by
      have hsmall : η ≤ (b - a) / 2 := min_le_right _ _
      nlinarith only [hη, hηone, hsmall]
    have hpast : T - (Tm : ℝ) - η ^ 2 ∈ Pinf.times := by
      apply hTimes.out ha hTInf.1
      change a ≤ T - (T - b) - η ^ 2 ∧ T - (T - b) - η ^ 2 ≤ T
      constructor <;> nlinarith only [hηsq, hTInf.2 hb, sq_nonneg η]
    obtain ⟨r₀, C₀, hr₀, hC₀, hcov⟩ := hcover A Tm ⟨η, hη⟩ hpast
    have hbase : T - (Tm : ℝ) ∈ Pinf.times := by
      change T - (T - b) ∈ Pinf.times
      simpa only [sub_sub_self] using hb
    let U : Set Pinf.flow.SpaceTime := {z | (z.time : ℝ) < T} ∩
      Pinf.flow.parabolicNeighborhood ⟨⟨T, hTInf.1⟩, pInf⟩ A Tm 0 hbase
    have hU : ∀ z ∈ U, a + (b - a) ≤ (z.time : ℝ) := by
      intro z hz
      have hbound := hz.2.1
      change T - (T - b) ≤ (z.time : ℝ) at hbound
      linarith only [hbound]
    have hcovU : ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
        ∃ c : Finset Pinf.flow.SpaceTime,
          (c : Set _) ⊆ {z | z ∈ U ∧ R z ≤ (r : ℝ≥0∞)} ∧
          (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + (1 : ℕ) - η) ∧
          ∀ z ∈ U, R z ≤ (r : ℝ≥0∞) →
            ∃ q ∈ c, ∃ hq : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times,
              z ∈ Pinf.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hq := by
      intro r hr
      obtain ⟨c, hc, hcard, hcp⟩ := hcov r hr hbase
      refine ⟨c, ?_, by simpa only [Nat.cast_one] using hcard, ?_⟩
      · intro z hz
        exact ⟨⟨(hc hz).1.1, (hc hz).2⟩, (hc hz).1.2⟩
      · intro z hz hR
        exact hcp z ⟨⟨hz.1, hR⟩, hz.2⟩
    obtain ⟨⟨G, hG, hGc, hzero⟩, _⟩ :=
      radius_zero_local_nullity_of_eventual_original_sequence_sublevel_covers
        S hi hregular hf hK hT hτ₀ hanchor huv
        (show 0 < u - a by linarith only [hab, hbu]) le_rfl le_rfl
        (show 0 < T - v from sub_pos.mpr hvT) le_rfl (sub_pos.mpr hab) p hN
        hr₀ hC₀ hη (by simpa only [Nat.cast_one] using hηone) Pinf C hconv hIinf hTimes ha hTInf hH
        ⟨T, hTInf.1⟩ hvT R U hU hcovU
    refine ⟨G, hG, hGc, ?_⟩
    intro t ht hGt
    simpa only [E, U, mem_inter_iff, mem_ofPred_eq, and_assoc, and_left_comm, and_comm]
      using hzero t ht hGt
  obtain ⟨G, hG, hGc, hzero⟩ :=
    exists_conull_measureZeroSubset_of_terminal_neighborhoods Pinf.flow Pinf.conjugate
      hH hTimes hleft hTInf pInf E (fun z hz => hz.2) hlocal
  refine ⟨G, hG, hGc, ?_⟩
  intro t htT htG
  simpa only [E, mem_ofPred_eq, htT, and_true] using hzero t htG

/-- Bamler III §15.5, `Thm_SS_dimension_bound_limit_b`, at Δ = 1:
select the original smooth radius once, then obtain nullity for the original
terminal probability almost everywhere in time. The same conull set works for
every later backward kernel via `IsMeasureZeroSubset`. All covers and mass
bounds are derived from the original smooth sequence. -/
theorem exists_canonical_original_radius_ae_nullity
    {n : ℕ} [NeZero n] :
  ∀
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow)
    (_hfuture : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.IsFutureContinuous)
    (_hiInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times.OrdConnected)
    (_hleftInf : ∀ t ∈ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, ∃ s ∈
      (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, s < t)
    (_hHInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.IsHConcentrated (bamlerHn n))
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (_hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (_hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hTInf : IsGreatest (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times T)
    (hT : ∀ k, IsGreatest (D k).carrier T) (_hτ₀ : 0 < τ₀)
    (_hpoint : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).HasSingletonSlice T)
    (_hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (_hincl : ∀ a b, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times → ∀ᶠ k in
      atTop, Icc a b ⊆ (D k).carrier)
    (_pInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M
      k)
    (_hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k)) ,
    let F : ∀ k, MetricFlow.{u} (D k).carrier :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (p k)
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with
        | none => (MetricFlowPair.ofConjugateHeatFlowSupport νInf)
        | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with
        | none => (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow
        | some k => F k
    ∀ C : Correspondence.{u, v} full (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times,
      (∀ a b : ℝ, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left :
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times ∩ Icc a b ⊆
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times)).fDistanceWithin
          (some k) none (μ k) (MetricFlowPair.ofConjugateHeatFlowSupport νInf).conjugate ∅) atTop
            (𝓝 0)) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
        let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
        let Cρ := reindexOriginalSources Pinf F μ ρ C
        let domainsρ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (ρ k)).carrier)
        let Pρ : ∀ o, MetricFlowPair.{u} (domainsρ o) := fun o => match o with
          | none => Pinf | some k => sources (ρ k)
        ∃ C1 : Correspondence.{u, v} (fun o => (Pρ o).flow) Iinf,
          HEq C1 (Cρ.restrictSourceSupport (fun k => μ (ρ k))) ∧ C1.times = Cρ.times ∧
          MetricFlowPair.ConvergesWithinOnCompacts Pρ C1 ∅ ∧
          ∃ (hI : ∀ o, (Pρ o).times.OrdConnected)
            (hIn : ∀ o, (Pρ o).times.Nontrivial) (hcompat : RegularPartsCompatible Pρ),
          ∃ R : Pinf.flow.SpaceTime → ℝ≥0∞,
            ContinuousOn R {z | (z.time : ℝ) < T} ∧
            (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
              (R z = 0 ↔ z ∉ smoothSet C1 ∅ hI hIn hcompat)) ∧
            (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
              (0 < R z ↔ z ∈ smoothSet C1 ∅ hI hIn hcompat)) ∧
            (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
              ∀ xs : ∀ k, (Pρ (some k)).flow.SpaceTime,
                C1.PointConvergesWithin (fun o => (extend z xs o).time)
                  (fun o => (extend z xs o).point) ∅ →
                Tendsto (fun k => curvatureRadius (S (ρ k)) (xs k).point.val (xs k).time)
                  atTop (𝓝 (R z))) ∧
            (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
              ∀ (t : ∀ k, (D (ρ k)).carrier) (x : ∀ k, M (ρ k)),
                Cρ.PointConvergesWithin
                  (fun o => match o with | none => z.time | some k => t k)
                  (fun o => match o with | none => z.point | some k => x k) ∅ →
                Tendsto (fun k => curvatureRadius (S (ρ k)) (x k) (t k)) atTop (𝓝 (R z))) ∧
            ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
              ∀ t : Pinf.times, (t : ℝ) < T → (t : ℝ) ∈ G →
                (Pinf.conjugate.probability t : Measure (Pinf.flow.Slice t))
                  {y | R (⟨t, y⟩ : Pinf.flow.SpaceTime) = 0} = 0 ∧
                Pinf.flow.IsMeasureZeroSubset t
                  {y | (⟨t, y⟩ : Pinf.flow.SpaceTime) ∉
                    smoothSet C1 ∅ hI hIn hcompat}
 := by
  classical
  obtain ⟨r₀, C₀, hpos, hcover⟩ :=
    (canonicalSplittingRegularity_one.{u} n).exists_canonical_original_radius_source_cover_atlas
      (by norm_num)
  intro M _ _ _ _ _ _ Iinf FInf νInf hfuture hiInf hleftInf hHInf D S hi hreg hleft hf
    K hK T τ₀ Y hTInf hT hτ₀ hpoint hanchor hincl pInf p hN F μ sources domains P full C hdist
  let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
  obtain ⟨ρ, hρ, C1, heC1, htC1, hconv, hI, hIn, hcompat, R, hcont, hz, hp,
      hlim, hfull, _hslice, _hworld, _hgeom, _hcompact, hcov, _hatlas⟩ :=
    hcover FInf νInf hfuture hiInf hleftInf hHInf
      S hi hreg hleft hf hK hTInf hT hτ₀ hpoint hanchor hincl pInf p hN C hdist
  have hcov' : ∀ (A Tm : ℝ≥0) (η : Ioi (0 : ℝ)),
      T - (Tm : ℝ) - (η : ℝ) ^ 2 ∈ Pinf.times →
      ∃ r₀ C₀ : ℝ, 0 < r₀ ∧ 0 ≤ C₀ ∧
        ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
        ∀ hbase : T - (Tm : ℝ) ∈ Pinf.times,
          let V : Set Pinf.flow.SpaceTime :=
            {z | (z.time : ℝ) < T ∧ R z ≤ (r : ℝ≥0∞)} ∩
              Pinf.flow.parabolicNeighborhood ⟨⟨T, hTInf.1⟩, pInf⟩ A Tm 0 hbase
          ∃ c : Finset Pinf.flow.SpaceTime, (c : Set _) ⊆ V ∧
            (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + 1 - (η : ℝ)) ∧
            ∀ z ∈ V, ∃ q ∈ c,
              ∃ hq : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times,
                z ∈ Pinf.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hq := by
    intro A Tm η hpast
    let q : (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ) :=
      ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), η)
    refine ⟨r₀ q, C₀ q, (hpos q).1.1, le_trans zero_le_one (hpos q).2.le, ?_⟩
    simpa only [q, Nat.cast_one] using hcov A Tm η hpast
  obtain ⟨G, hG, hGc, hzero⟩ :=
    radius_zero_ae_measureZeroSubset_of_original_source_covers
      (fun k => S (ρ k)) (fun k => hi (ρ k)) (fun k => hreg (ρ k))
      (fun k => hf (ρ k)) (fun k => hK (ρ k)) (fun k => hT (ρ k)) hτ₀
      (hρ.tendsto_atTop.eventually hanchor) (fun k => p (ρ k))
      (hρ.tendsto_atTop.eventually hN)
      Pinf C1 hconv hiInf hiInf hleftInf hHInf hTInf pInf R hcov'
  refine ⟨ρ, hρ, C1, heC1, htC1, hconv, hI, hIn, hcompat, R,
    hcont, hz, hp, hlim, hfull, G, hG, hGc, ?_⟩
  intro t htT htG
  have hRzero := hzero t htT htG
  constructor
  · exact (Pinf.conjugate.measure_eq_zero_iff_isMeasureZeroSubset
      (s := ⟨T, hTInf.1⟩) htT _).mpr hRzero
  · have heq : {y | R (⟨t, y⟩ : Pinf.flow.SpaceTime) = 0} =
        {y | (⟨t, y⟩ : Pinf.flow.SpaceTime) ∉ smoothSet C1 ∅ hI hIn hcompat} := by
      ext y
      exact hz ⟨t, y⟩ htT
    rwa [← heq]

end RicciFlow.Bamler.Structure

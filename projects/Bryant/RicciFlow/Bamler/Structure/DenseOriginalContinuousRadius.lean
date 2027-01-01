/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.DenseCurvatureRadiusParabolicLimits
import RicciFlow.Bamler.Structure.DenseOriginalRadiusStability
import RicciFlow.Bamler.Structure.SelectedOriginalRadiusZeroExtension
/-! # One dense selection and one continuous radius with a stable native locus
The complete dense original parabolic packet is retained. Its SAME family supplies
the canonical proofs, dense support limits and stability used by the continuous
radius construction; the final native and inherited strict-past loci agree.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal Topology
universe u v
namespace RicciFlow.Bamler.Structure
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.PDE.RicciFlow
open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlow.Correspondence
open _root_.Bamler.MetricFlow.SmoothConvergence _root_.Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
  :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
private local instance {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] (k : ℕ) :
    MeasurableSpace (M k) := borel (M k)
private local instance {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] (k : ℕ) :
    BorelSpace (M k) := ⟨rfl⟩

open Classical in
/-- One dense original selection yields one continuous radius and an equal final native locus,
retaining the complete dense original parabolic packet and all full-source limits. -/
theorem exists_dense_original_continuous_radius_with_stable_locus
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow)
    (hiInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times.OrdConnected)
    (hleftInf : ∀ t ∈ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, ∃ s ∈
      (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, s < t)
    (hHInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.IsHConcentrated (bamlerHn n))
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hTInf : IsGreatest (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times T)
    (hT : ∀ k, IsGreatest (D k).carrier T) (hτ₀ : 0 < τ₀)
    (hpoint : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).HasSingletonSlice T)
    (hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (hincl : ∀ a b, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times → ∀ᶠ k in
      atTop, Icc a b ⊆ (D k).carrier)
    (pInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M
      k)
    (hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k)) :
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
      ∃ Q : Set (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime, Q.Countable ∧
        Q ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart ∩
          {z | (z.time : ℝ) < T} ∧
        (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart ∩
          {z | (z.time : ℝ) < T} ⊆ closure Q ∧
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        ∃ R : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime → ℝ≥0∞,
        let Cκ := reindexOriginalSources (MetricFlowPair.ofConjugateHeatFlowSupport νInf) F μ κ C
        let domainsκ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (κ k)).carrier)
        let Pκ : ∀ o, MetricFlowPair.{u} (domainsκ o) := fun o => match o with
          | none => MetricFlowPair.ofConjugateHeatFlowSupport νInf
          | some k => sources (κ k)
        (∀ z, z ∈ Q ∪ {z | (z.time : ℝ) < T ∧
            z ∉ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart} →
          (∃ (t : ∀ k, (D (κ k)).carrier) (x : ∀ k, M (κ k)),
            Cκ.PointConvergesWithin (fun o => match o with | none => z.time | some k => t k)
              (fun o => match o with | none => z.point | some k => x k) ∅ ∧
            Tendsto (fun k => curvatureRadius (S (κ k)) (x k) (t k)) atTop (𝓝 (R z))) ∧
          (∀ (t : ∀ k, (D (κ k)).carrier) (x : ∀ k, M (κ k)),
            Cκ.PointConvergesWithin
              (fun o => match o with | none => z.time | some k => t k)
              (fun o => match o with | none => z.point | some k => x k) ∅ →
            Tendsto (fun k => curvatureRadius (S (κ k)) (x k) (t k)) atTop (𝓝 (R z)))) ∧
        (∀ z, (z.time : ℝ) < T →
          z ∉ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart → R z = 0) ∧
        (∀ z, 0 < R z → ∃ C' : Correspondence.{u, v} (fun o => (Pκ o).flow) Iinf,
          HEq C' (Cκ.restrictSourceSupport (fun k => μ (κ k))) ∧
          ∃ (hI : ∀ o, (Pκ o).times.OrdConnected) (hIn : ∀ o, (Pκ o).times.Nontrivial)
            (hcompat : RegularPartsCompatible Pκ), IsSmoothAt C' ∅ hI hIn hcompat z) ∧
        ∃ C0 : Correspondence.{u, v} (fun o => (Pκ o).flow) Iinf,
          HEq C0 (Cκ.restrictSourceSupport (fun k => μ (κ k))) ∧ C0.times = Cκ.times ∧
          (∀ z ∈ Q, 0 < R z →
            ∃ (tm : ∀ o, T ∈ (Pκ o).times)
              (hsub : ∀ o, Subsingleton ((Pκ o).flow.Slice ⟨T, tm o⟩)),
              let C' := C0.insertPoint T subset_rfl hTInf.1 tm hsub
              ∃ (hOI : ∀ o, (Pκ o).times.OrdConnected) (hOIn : ∀ o, (Pκ o).times.Nontrivial)
                (hOC : RegularPartsCompatible Pκ),
                Setting Pκ C' {T} (bamlerHn n) ∧ z ∈ smoothSet C' {T} hOI hOIn hOC ∧
                ∃ h : z ∈ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart,
                  ∃ Tstar ∈ Ioc 0 (T - z.time), ENNReal.ofReal Tstar ≤ (R z) ^ (2 : ℕ) ∧
                    let S :=
                      (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPartSpacetime
                      (hOI none) (hOIn none) (hOC none)
                    Subtype.val '' S.extendedOpenParabolicNbhd ⟨z, h⟩ (R z) Tstar ⊆
                      smoothSet C' {T} hOI hOIn hOC ∧
                    S.IsExtendedOpenUnscathed ⟨z, h⟩ (R z) Tstar ∧
                    S.RmBoundedOn (S.extendedOpenParabolicNbhd ⟨z, h⟩ (R z) Tstar)
                      (((R z) ^ (2 : ℕ))⁻¹).toReal ∧
                    (ENNReal.ofReal Tstar < (R z) ^ (2 : ℕ) → (z.time : ℝ) + Tstar < T →
                      (∀ y ∈ S.extendedOpenParabolicNbhd ⟨z, h⟩ (R z) Tstar,
                        (z.time : ℝ) + Tstar ∉ S.survivalTimes y) ∧
                      ∀ xt : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime,
                        (z.time : ℝ) + Tstar < xt.time →
                        ∀ R' : ℝ, ENNReal.ofReal R' < (R z) →
                          S.SupTendstoZero (S.sliceBall ⟨z, h⟩ R') ((z.time : ℝ) + Tstar)
                            (fun z =>
                              (MetricFlowPair.ofConjugateHeatFlowSupport
                                νInf).flow.regularPartHeatKernel
                                xt z.val))) ∧
          ∃ (hI : ∀ o, (Pκ o).times.OrdConnected)
            (hIn : ∀ o, (Pκ o).times.Nontrivial) (hcompat : RegularPartsCompatible Pκ),
          let U := smoothSet C0 ∅ hI hIn hcompat ∩ {z | (z.time : ℝ) < T}
          ∃ σ : ℕ → ℕ, StrictMono σ ∧
            smoothSet (P := fun o => Pκ (Option.map σ o)) (C0.reindex (Option.map σ)) ∅
              (fun o => hI (Option.map σ o)) (fun o => hIn (Option.map σ o))
              (fun o => hcompat (Option.map σ o)) ∩ {z | (z.time : ℝ) < T} = U ∧
            ∃! g : C(U, ℝ≥0∞),
            ((((∀ z : U, z.val ∈ Q → g z = R z.val) ∧
              ∀ (z : U) (xs : ∀ k, (Pκ (some (σ k))).flow.SpaceTime),
                (C0.reindex (Option.map σ)).PointConvergesWithin
                  (fun o => (extend (P := fun o => Pκ (Option.map σ o)) z.val xs o).time)
                  (fun o => (extend (P := fun o => Pκ (Option.map σ o)) z.val xs o).point) ∅ →
                Tendsto (fun k => curvatureRadius (S (κ (σ k))) (xs k).point.val (xs k).time)
                  atTop (𝓝 (g z))) ∧
            ContinuousOn (fun z => if hz : z ∈ U then g ⟨z, hz⟩ else 0)
              {z | (z.time : ℝ) < T}) ∧
            ∀ (z : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime),
              (z.time : ℝ) < T →
              ∀ xs : ∀ k, (Pκ (some (σ k))).flow.SpaceTime,
                (C0.reindex (Option.map σ)).PointConvergesWithin
                  (fun o => (extend (P := fun o => Pκ (Option.map σ o)) z xs o).time)
                  (fun o => (extend (P := fun o => Pκ (Option.map σ o)) z xs o).point) ∅ →
                Tendsto (fun k => curvatureRadius (S (κ (σ k))) (xs k).point.val (xs k).time)
                  atTop (𝓝 (if hz : z ∈ U then g ⟨z, hz⟩ else 0))) ∧
            ∀ (z : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime),
              (z.time : ℝ) < T →
              ∀ (t : ∀ k, (D (κ (σ k))).carrier) (x : ∀ k, M (κ (σ k))),
                (Cκ.reindex (Option.map σ)).PointConvergesWithin
                  (fun o => match o with | none => z.time | some k => t k)
                  (fun o => match o with | none => z.point | some k => x k) ∅ →
                Tendsto (fun k => curvatureRadius (S (κ (σ k))) (x k) (t k))
                  atTop (𝓝 (if hz : z ∈ U then g ⟨z, hz⟩ else 0)) := by
  classical
  intro F μ sources domains P full C hdist
  let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
  obtain ⟨Q, hQ, hQsub, hQdense, κ, hκ, R, hdata, hzero, hsmooth,
    C0, heC0, htimes, hgeometry⟩ :=
    exists_dense_countable_subsequence_parabolic_limits
      FInf νInf hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hpoint
      hanchor hincl pInf p hN C hdist
  let Cκ := reindexOriginalSources Pinf F μ κ C
  let domainsκ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (κ k)).carrier)
  let Pκ : ∀ o, MetricFlowPair.{u} (domainsκ o) := fun o => match o with
    | none => Pinf | some k => sources (κ k)
  have hd_all (a b : ℝ) (hab : Icc a b ⊆ Iinf) :
      Tendsto (fun k => (Cκ.restrictTime
        (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
        (some k) none (μ (κ k)) Pinf.conjugate ∅) atTop (𝓝 0) := by
    exact ((hdist a b hab).comp hκ.tendsto_atTop).congr'
      (Eventually.of_forall fun k =>
        (fDistanceWithin_reindexOriginalSources_restrictTime
          Pinf F μ C κ k (μ (κ k)) Pinf.conjugate ∅ (Icc a b)).symm)
  have hI : ∀ o, (Pκ o).times.OrdConnected := by
    intro o
    cases o with
    | none => exact hiInf
    | some k => exact hi (κ k)
  have hIn : ∀ o, (Pκ o).times.Nontrivial := by
    intro o
    cases o with
    | none =>
      obtain ⟨s, hs, hst⟩ := hleftInf T hTInf.1
      exact ⟨s, hs, T, hTInf.1, hst.ne⟩
    | some k =>
      obtain ⟨s, hs, hst⟩ := hleft (κ k) T (hT (κ k)).1
      exact ⟨s, hs, T, (hT (κ k)).1, hst.ne⟩
  have hH : ∀ o, (Pκ o).flow.IsHConcentrated (bamlerHn n) := by
    intro o
    cases o with
    | none => exact hHInf
    | some k =>
      have hh : (F (κ k)).IsHConcentrated (bamlerHn n) := by
        simpa only [finrank_euclideanSpace_fin] using
          isHConcentrated_metricFlowOfRicciFlowOn (hi (κ k)) (hf (κ k)) (hK (κ k))
      exact hh.restrictSupport (μ (κ k))
  have hcompat : RegularPartsCompatible Pκ := fun o =>
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated RicciFlow.Analysis.Heat.localInitialRegularity
        (hH o))
  obtain ⟨C1, he1, _ht, _hc, hp⟩ :=
    exists_restrictSourceSupport_pairConvergence Pinf (fun k => F (κ k))
      (fun k => μ (κ k)) Cκ
  have he : C1 = C0 := eq_of_heq (he1.trans heC0.symm)
  subst C1
  have hsupported (z : Pinf.flow.SpaceTime) (hz : z ∈ Q)
      (xs : ∀ k, (Pκ (some k)).flow.SpaceTime)
      (hx : C0.PointConvergesWithin (fun o => (extend (P := Pκ) z xs o).time)
        (fun o => (extend (P := Pκ) z xs o).point) ∅) :
      Tendsto (fun k => curvatureRadius (S (κ k)) (xs k).point.val (xs k).time)
        atTop (𝓝 (R z)) := by
    let tm : ∀ o, (Pκ o).times := fun o => match o with
      | none => z.time | some k => (xs k).time
    let pts : ∀ o, (Pκ o).flow.Slice (tm o) := fun o => match o with
      | none => z.point | some k => (xs k).point
    have hx0 : C0.PointConvergesWithin tm pts ∅ := by
      apply hx.congr_eventually (y := fun o => ⟨tm o, pts o⟩) rfl
      exact Eventually.of_forall fun _ => rfl
    exact (hdata z (Or.inl hz)).2 (fun k => (xs k).time)
      (fun k => (xs k).point.val) ((hp tm z.point (fun k => (xs k).point) ∅).mp hx0)
  have hfullP : Pinf.IsFullyDefinedOn Iinf :=
    MetricFlowPair.isFullyDefinedOn_ofConjugateHeatFlowSupport νInf subset_rfl
  obtain ⟨_ht, _hg, hstable⟩ :=
    smoothSet_reindex_stability_and_dense_original_parabolic_limits
      (fun k => S (κ k)) (fun k => hi (κ k)) (fun k => hreg (κ k))
      (fun k => hleft (κ k)) (fun k => hf (κ k)) (fun k => hK (κ k))
      hτ₀ (fun k => hT (κ k)) (fun k => p (κ k))
      (hκ.tendsto_atTop.eventually hanchor) (hκ.tendsto_atTop.eventually hN)
      Pinf hfullP hiInf hleftInf hHInf hTInf hpoint Cκ C0 heC0 hI hIn hcompat
      (fun a b hab => hκ.tendsto_atTop.eventually (hincl a b hab)) hd_all
      Q R (fun _ hz => (hQsub hz).2) hQdense hsupported
  obtain ⟨σ, hσ, g, hg, hu⟩ :=
    exists_continuous_original_full_source_radius_limit_of_dense_data
      FInf νInf hiInf hleftInf hHInf (fun k => S (κ k)) (fun k => hi (κ k))
      (fun k => hreg (κ k)) (fun k => hleft (κ k)) (fun k => hf (κ k))
      (fun k => hK (κ k)) hTInf (fun k => hT (κ k)) hτ₀ hpoint
      (hκ.tendsto_atTop.eventually hanchor)
      (fun a b hab => hκ.tendsto_atTop.eventually (hincl a b hab))
      pInf (fun k => p (κ k)) (hκ.tendsto_atTop.eventually hN)
      Cκ hd_all C0 heC0 hI hIn hcompat hstable Q R hQdense hsupported
  refine ⟨Q, hQ, hQsub, hQdense, κ, hκ, R, hdata, hzero, hsmooth, C0, heC0,
    htimes, hgeometry, hI, hIn, hcompat, σ, hσ, ?_, g, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · intro z hz
      exact ⟨hstable σ hσ hz, hz.2⟩
    · intro z hz
      exact ⟨smoothSet_subset_comp_strictMono hσ hz.1, hz.2⟩
  · refine ⟨⟨hg.1.1, ?_⟩, ?_⟩
    · intro z hz xs hx
      convert! hg.1.2 z hz xs hx using 2
      congr 1
    · intro z hz tm xs hx
      convert! hg.2 z hz tm xs hx using 2
      congr 1
  · intro g' hg'
    apply hu g'
    refine ⟨⟨hg'.1.1, ?_⟩, ?_⟩
    · intro z hz xs hx
      convert! hg'.1.2 z hz xs hx using 2
      congr 1
    · intro z hz tm xs hx
      convert! hg'.2 z hz tm xs hx using 2
      congr 1
end RicciFlow.Bamler.Structure

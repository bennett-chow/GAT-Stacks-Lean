/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalUniversalRadiusParabolicGeometry
import RicciFlow.Bamler.Structure.CurvatureRadiusSuperlevelCompactness
import RicciFlow.Bamler.MetricFlow.PairTerminalPointConvergence

/-!
# Native radius superlevel compactness from original-source convergence

The actual canonical support correspondence produces one singleton-terminal setting.
Its point-convergence equivalence identifies the native smooth locus, transfers the
universal original-radius law and supplies genuine terminal point convergence. The
full parabolic geometry then gives the finite cover and compact closure in the caller's
original regular-slice topology, with one setting chosen before all time buffers.
-/

set_option autoImplicit false
noncomputable section
universe u v
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Bamler.Structure

/-- One genuine terminal setting preserves the native radius data and yields compact
closure of every positive strict superlevel in the original regular time slice.
The setting precedes the source time buffers and the entire range of target times. -/
theorem exists_original_radius_superlevel_compactness_setting
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (Q : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, (D k).carrier.OrdConnected)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (Q k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (Q k).base.metric (D k).carrier (K k))
    {T : ℝ}
    (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    (hfull : Pinf.IsFullyDefinedOn Iinf) (hiInf : Iinf.OrdConnected)
    (hleftInf : ∀ s ∈ Iinf, ∃ q ∈ Iinf, q < s)
    (hHInf : Pinf.flow.IsHConcentrated (bamlerHn n))
    (hTInf : IsGreatest Iinf T) (hsingle : Pinf.HasSingletonSlice T)
    (pInf : Pinf.flow.Slice ⟨T, hfull hTInf.1⟩) :
    let F : ∀ k, MetricFlow.{u} (D k).carrier :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (pole k)
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with | none => Pinf.flow | some k => F k
    ∀ (C : Correspondence.{u, v} full Iinf)
      (C0 : Correspondence.{u, v} (fun o => (P o).flow) Iinf),
      HEq C0 (C.restrictSourceSupport μ) →
      ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
        (hcompat : RegularPartsCompatible P),
      (∀ a b, Icc a b ⊆ Iinf → ∀ᶠ k in atTop, Icc a b ⊆ (D k).carrier) →
      (∀ a b, Icc a b ⊆ Iinf →
        Tendsto (fun k => (C.restrictTime (inter_subset_left : Iinf ∩ Icc a b ⊆
          Iinf)).fDistanceWithin (some k) none (μ k) Pinf.conjugate ∅) atTop (𝓝 0)) →
      ∀ R : Pinf.flow.SpaceTime → ℝ≥0∞,
        (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
          z ∉ smoothSet C0 ∅ hI hIn hcompat → R z = 0) →
        (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
          ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
            C0.PointConvergesWithin (fun o => (extend z xs o).time)
              (fun o => (extend z xs o).point) ∅ →
            Tendsto (fun k => curvatureRadius (Q k) (xs k).point.val (xs k).time)
              atTop (𝓝 (R z))) →
        let 𝓢 := regularSpacetime (P := P) hI hIn hcompat
        let x : ∀ o, (P o).flow.SpaceTime := fun o => match o with
          | none => ⟨⟨T, hfull hTInf.1⟩, pInf⟩
          | some k => ⟨⟨T, (hT k).1⟩,
              Classical.choice ((sources k).nonempty_slice ⟨T, (hT k).1⟩)⟩
        ∃ C' : Correspondence.{u, v} (fun o => (P o).flow) Iinf,
          ∃ hS : Setting P C' {T} (bamlerHn n),
          (∀ (κ : ℕ → ℕ) (tm : ∀ o, (P (Option.map κ o)).times)
              (xs : ∀ o, (P (Option.map κ o)).flow.Slice (tm o)),
            (C'.reindex (Option.map κ)).PointConvergesWithin tm xs {T} ↔
              (C0.reindex (Option.map κ)).PointConvergesWithin tm xs ∅) ∧
          smoothSet C' {T} hI hIn hcompat = smoothSet C0 ∅ hI hIn hcompat ∧
          C'.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) {T} ∧
          C'.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅ ∧
          ∀ {a₀ τ₀ Y : ℝ} (A₀ A₁ m₀ m₁ δ θ : ℝ≥0),
            0 < δ → 0 < θ → A₀ + θ / 4 < A₁ →
            ∀ hm : m₀ < m₁,
            (∀ᶠ k in atTop, Icc a₀ T ⊆ (D k).carrier) →
            a₀ ≤ T - m₁ - 2 * δ → (δ : ℝ) ≤ τ₀ → a₀ ≤ T - τ₀ →
            (∀ᶠ k in atTop,
              -Y ≤ pointedNashEntropy (Q k).base.metric (K k) (T - τ₀) T (pole k)) →
            ∀ hbase₁ : T - m₁ ∈ Pinf.times,
            let hb₀ : T - m₀ ∈ Pinf.times :=
              (hS.ordConnected_times none).out hbase₁ (hfull hTInf.1)
                ⟨sub_le_sub_left (by exact_mod_cast hm.le) T, sub_le_self _ m₀.coe_nonneg⟩
            ∀ t : ℝ, T - m₀ ≤ t → t < T →
            let S : Set Pinf.flow.regularPart := {q | ENNReal.ofReal (θ : ℝ) < R q.val ∧
              q.val ∈ Pinf.flow.parabolicNeighborhood (x none) A₀ m₀ 0 hb₀ ∧
              q ∈ (𝓢 none).slice t}
            (∃ Z : Set Pinf.flow.regularPart, Z ⊆ S ∧ Z.Finite ∧
              S ⊆ ⋃ q ∈ Z, (𝓢 none).sliceBall q ((θ : ℝ) / 2)) ∧
            IsCompact (closure (((↑) : (𝓢 none).slice t → Pinf.flow.regularPart) ⁻¹' S)) := by
  classical
  intro F μ sources domains P full C C0 heC0 hI hIn hcompat hincl hdist R hzero hlim 𝓢 x
  obtain ⟨C1, heC1, _htimes, hcompact, _hpoints⟩ :=
    Correspondence.exists_restrictSourceSupport_pairConvergence Pinf F μ C
  have heq : C1 = C0 := eq_of_heq (heC1.trans heC0.symm)
  subst C1
  have hconv : MetricFlowPair.ConvergesWithinOnCompacts P C0 ∅ := by
    apply hcompact ∅
    intro a b hab
    refine ⟨?_, hincl a b hab, ?_⟩
    · rw [sdiff_eq_empty.mpr hab, measure_empty]
    · simp only [empty_inter]
      convert hdist a b hab using 1
      funext k
      rfl
  obtain ⟨C', hS, hiff⟩ := exists_original_singleton_terminal_setting
    hi hleft hf hK hT pole Pinf hfull hiInf hleftInf hHInf hTInf hsingle C0 hconv
  have hpoint : ∀ (tm : ∀ o, (P o).times) (xs : ∀ o, (P o).flow.Slice (tm o)),
      C'.PointConvergesWithin tm xs {T} ↔ C0.PointConvergesWithin tm xs ∅ := by
    have hh := hiff id
    rw [Option.map_id] at hh
    exact hh
  have hsmooth : smoothSet C' {T} hI hIn hcompat = smoothSet C0 ∅ hI hIn hcompat :=
    smoothSet_congr_pointConvergence C' C0 hI hIn hcompat hpoint
  have hgreatest : ∀ o, IsGreatest (P o).times T := by
    intro o
    cases o with
    | none => exact ⟨hfull hTInf.1, fun _ hs => hTInf.2 (Pinf.subset hs)⟩
    | some k => exact hT k
  have hsub : ∀ o, Subsingleton ((P o).flow.Slice ⟨T, (hgreatest o).1⟩) := by
    intro o
    cases o with
    | none => exact hsingle.choose_spec
    | some k =>
      exact
        (MetricFlowPair.hasSingletonSlice_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest
          (F := F k) (hT k) (pole k)).choose_spec
  have hterminal (J : Set ℝ) (hc : MetricFlowPair.ConvergesWithinOnCompacts P C' J) :
      C'.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) J := by
    let pts : ∀ o, (P o).flow.Slice ⟨T, (hgreatest o).1⟩ := fun o => match o with
      | none => pInf
      | some k => Classical.choice ((sources k).nonempty_slice ⟨T, (hT k).1⟩)
    have hp := hc.pointConvergesWithin_of_singleton_terminal hgreatest hsub pts
    apply hp.congr_eventually (y := x) rfl
    exact Eventually.of_forall fun _ => rfl
  have hx := hterminal {T} hS.converges
  have hxempty := hterminal ∅ (hS.converges.mono (empty_subset _))
  refine ⟨C', hS, hiff, hsmooth, hx, hxempty, ?_⟩
  intro a₀ τ₀ Y A₀ A₁ m₀ m₁ δ θ hδ hθ hA hm hslab hwait hτ hpast hN hbase₁ hb₀
  have hτ₀ : 0 < τ₀ := (show (0 : ℝ) < δ by exact_mod_cast hδ).trans_le hτ
  have hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier :=
    hslab.mono fun _ hk => hk ⟨hpast, sub_le_self _ hτ₀.le⟩
  have hg := (original_universal_radius_regular_parabolic_geometry Q hi hreg hleft hf hK
    hτ₀ hT pole hanchor hN Pinf hfull hiInf hleftInf hHInf hTInf hsingle
    C C0 heC0 hI hIn hcompat hincl hdist R hlim).2
  have hz' : ∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
      z ∉ smoothSet C' {T} hI hIn hcompat → R z = 0 := by
    intro z hzt hz
    exact hzero z hzt (hsmooth ▸ hz)
  have hlim' : ∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
      ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
        C'.PointConvergesWithin (fun o => (extend z xs o).time)
          (fun o => (extend z xs o).point) {T} →
        Tendsto (fun k => curvatureRadius (Q k) (xs k).point.val (xs k).time)
          atTop (𝓝 (R z)) := by
    intro z hzt xs hxs
    exact hlim z hzt xs ((hpoint _ _).mp hxs)
  have hgeom : ∀ q : Pinf.flow.regularPart,
      q.val ∈ smoothSet C' {T} hI hIn hcompat → (q.val.time : ℝ) < T → 0 < R q.val →
      ∃ Tp : ℝ, 0 < Tp ∧
        (𝓢 none).IsExtendedOpenUnscathed q (R q.val) Tp ∧
        Subtype.val '' (𝓢 none).extendedOpenParabolicNbhd q (R q.val) Tp ⊆
          smoothSet C' {T} hI hIn hcompat := by
    intro q hq hqt hRq
    obtain ⟨hr, Tp, hTp, _hcap, himage, hu, _hRm, _hend⟩ :=
      hg q.val (hsmooth ▸ hq) hqt hRq
    refine ⟨Tp, hTp.1, hu, ?_⟩
    exact himage.trans hsmooth.symm.subset
  intro t ht htt S
  exact isCompact_closure_radius_superlevel_of_original_sequence Q hi hreg hleft hf hK
    A₀ A₁ m₀ m₁ δ θ hδ hθ hA hm hT pole hslab hwait hτ hpast hN ht htt
    Pinf (hfull hTInf.1) pInf hbase₁ C' hS hxempty R hz' hlim' hgeom

end RicciFlow.Bamler.Structure

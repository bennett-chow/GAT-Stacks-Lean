/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalConvergenceChartRadiusGluing
import RicciFlow.Bamler.MetricFlow.OriginalSingletonTerminalSetting
import RicciFlow.Bamler.MetricFlow.PointConvergencePadding
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas
/-! # Original radius limits on the original smooth locus
The actual terminal setting and atlas construct a further subsequence and a
continuous original-radius limit on the entire original smooth locus below T.
The given dense set and its values remain unchanged throughout the construction.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u v w
namespace Bamler.SmoothFlow
open MetricFlow.SmoothConvergence
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
private theorem retained_terminal_iff
    {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} F A)
    (t : ∀ o, I o) (x : ∀ o, (F o).Slice (t o)) {T : ℝ} (ht : (t none : ℝ) ≤ T) :
    C.PointConvergesWithin t x (insert T J) ↔ C.PointConvergesWithin t x J := by
  unfold MetricFlow.Correspondence.PointConvergesWithin
    MetricFlow.Correspondence.MeasureConvergesWithin
    MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts
  apply and_congr_right
  intro _
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hab
  have heq : (insert T J) ∩ Icc a b = J ∩ Icc a b := by
    ext z
    constructor
    · rintro ⟨hz, hzw⟩
      rcases hz with rfl | hz
      · exact False.elim ((lt_irrefl _) ((hab hzw).2.trans_le ht))
      · exact ⟨hz, hzw⟩
    · exact fun hz => ⟨Or.inr hz.1, hz.2⟩
  rw [heq]

private theorem smoothSet_congr_pointConvergence
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J J' : Set ℝ}
    (C C' : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P)
    (h : ∀ (t : ∀ o, (P o).times) (x : ∀ o, (P o).flow.Slice (t o)),
      C.PointConvergesWithin t x J ↔ C'.PointConvergesWithin t x J') :
    smoothSet C J hI hIn hcompat = smoothSet C' J' hI hIn hcompat := by
  ext z
  constructor
  · rintro ⟨w⟩
    exact ⟨{ w with converges := (h _ _).mp w.converges }⟩
  · rintro ⟨w⟩
    exact ⟨{ w with converges := (h _ _).mpr w.converges }⟩

theorem exists_original_radius_limit_on_smoothSet_of_dense_data
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    (hfull : Pinf.IsFullyDefinedOn Iinf) (hiInf : OrdConnected Iinf)
    (hleftInf : ∀ t ∈ Iinf, ∃ s ∈ Iinf, s < t)
    (hHInf : Pinf.flow.IsHConcentrated (bamlerHn n))
    (hTInf : IsGreatest Iinf T) (hsingle : Pinf.HasSingletonSlice T) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) Iinf)
      (E : Set Pinf.flow.SpaceTime) (R : Pinf.flow.SpaceTime → ℝ≥0∞),
      MetricFlowPair.ConvergesWithinOnCompacts P C ∅ →
      Pinf.flow.regularPart ∩ {z | (z.time : ℝ) < T} ⊆ closure E →
      (∀ z ∈ E, ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
        C.PointConvergesWithin (fun o => (extend z xs o).time)
          (fun o => (extend z xs o).point) ∅ →
        Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
          atTop (𝓝 (R z))) →
      ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
        (hcompat : RegularPartsCompatible P),
      let U := smoothSet C ∅ hI hIn hcompat ∩ {z | (z.time : ℝ) < T}
      ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃! g : C(U, ℝ≥0∞),
        (∀ z : U, z.val ∈ E → g z = R z) ∧
        ∀ (z : U) (xs : ∀ k, (P (some (κ k))).flow.SpaceTime),
          (C.reindex (Option.map κ)).PointConvergesWithin
            (fun o => (extend (P := fun o => P (Option.map κ o)) z.val xs o).time)
            (fun o => (extend (P := fun o => P (Option.map κ o)) z.val xs o).point) ∅ →
          Tendsto (fun k => curvatureRadius (S (κ k)) (xs k).point.val (xs k).time)
            atTop (𝓝 (g z)) := by
  classical
  intro sources domains P C E R hconv hDense hdata hI hIn hcompat U
  obtain ⟨C', hS, hiff⟩ := exists_original_singleton_terminal_setting
    hi hleft hf hK hT pole Pinf hfull hiInf hleftInf hHInf hTInf hsingle C hconv
  have hb : ∀ (t : ∀ o, (P o).times) (x : ∀ o, (P o).flow.Slice (t o)),
      C'.PointConvergesWithin t x {T} ↔ C.PointConvergesWithin t x ∅ := by
    have hh := hiff id
    rw [Option.map_id] at hh
    exact hh
  have hsmooth : smoothSet C' {T} hI hIn hcompat = smoothSet C ∅ hI hIn hcompat :=
    smoothSet_congr_pointConvergence C' C hI hIn hcompat hb
  have hdata' (κ : ℕ → ℕ) (hκ : StrictMono κ) (z : Pinf.flow.SpaceTime) (hz : z ∈ E)
      (ys : ∀ k, (P (some (κ k))).flow.SpaceTime)
      (hy : (C'.reindex (Option.map κ)).PointConvergesWithin
        (fun o => (extend (P := fun o => P (Option.map κ o)) z ys o).time)
        (fun o => (extend (P := fun o => P (Option.map κ o)) z ys o).point) ∅) :
      Tendsto (fun k => curvatureRadius (S (κ k)) (ys k).point.val (ys k).time)
        atTop (𝓝 (R z)) := by
    let d : ∀ k, (P (some k)).flow.SpaceTime := fun k =>
      ⟨⟨T, (hT k).1⟩, Classical.choice ((sources k).nonempty_slice ⟨T, (hT k).1⟩)⟩
    obtain ⟨xs, hxs⟩ := hS.exists_pointConvergesWithin_extend z d
    have hzT : (z.time : ℝ) ≤ T := hTInf.2 (Pinf.subset z.time.2)
    have he (ws : ∀ k, (P (some k)).flow.SpaceTime) :
        C'.PointConvergesWithin (fun o => (extend (P := P) z ws o).time)
          (fun o => (extend (P := P) z ws o).point) {T} ↔
        C'.PointConvergesWithin (fun o => (extend (P := P) z ws o).time)
          (fun o => (extend (P := P) z ws o).point) ∅ := by
      simpa only [insert_empty_eq] using retained_terminal_iff (J := ∅) C'
        (fun o => (extend (P := P) z ws o).time)
        (fun o => (extend (P := P) z ws o).point) hzT
    let ws : ∀ k, (P (some k)).flow.SpaceTime := padSubseq (κ := κ) ys xs
    have hp : C'.PointConvergesWithin (fun o => (extend (P := P) z ws o).time)
        (fun o => (extend (P := P) z ws o).point) ∅ :=
      pointConvergesWithin_padSubseq C' z xs hκ ys ((he xs).mp hxs) hy
    have hh := (hdata z hz ws ((hb _ _).mp ((he ws).mpr hp))).comp hκ.tendsto_atTop
    apply hh.congr'
    exact Eventually.of_forall fun k =>
      congrArg (fun w : (P (some (κ k))).flow.SpaceTime =>
        curvatureRadius (S (κ k)) w.point.val w.time) (padSubseq_apply hκ ys xs k)
  obtain ⟨ns, hns, ι, hι, Q, hcover, hLF, htrans, hheat, htime, hopen⟩ :=
    thm921_atlas_of_setting_isOpen hS hI hIn hcompat id strictMono_id
  let κ := id ∘ ns
  have hκ : StrictMono κ := strictMono_id.comp hns
  let domainsκ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (κ k)).carrier)
  let Pκ : ∀ o, MetricFlowPair.{u} (domainsκ o) := fun o => match o with
    | none => Pinf
    | some k => sources (κ k)
  let Cκ : MetricFlow.Correspondence.{u, v} (fun o => (Pκ o).flow) Iinf := {
    Space := C'.Space
    metric := C'.metric
    times := fun o => C'.times (Option.map κ o)
    subset_domain := by intro o; cases o <;> exact C'.subset_domain _
    subset_ambient := fun o => C'.subset_ambient (Option.map κ o)
    embedding := fun o => match o with
      | none => C'.embedding none
      | some k => C'.embedding (some (κ k))
    isometry_embedding := by intro o; cases o <;> exact C'.isometry_embedding _ }
  let Qκ : ι → ConvergenceChart Pκ Cκ {T} := fun a => {
    lim := (Q a).lim
    chart := (Q a).chart
    toCarrier := (Q a).toCarrier
    eventually_embedding := (Q a).eventually_embedding
    metric_tendsto := (Q a).metric_tendsto
    converges_iff := (Q a).converges_iff
    conjugate_tendsto := by
      intro σ hσ tm htm μ v J0 hc hd
      apply (Q a).conjugate_tendsto σ hσ tm htm
        (fun o => match o with | none => μ none | some k => μ (some k))
        (fun o => match o with | none => v none | some k => v (some k)) J0
      · intro a b hab
        exact hc a b hab
      · intro o
        cases o with
        | none => exact hd none
        | some k => exact hd (some k) }
  have hdataκ (z : Pinf.flow.SpaceTime) (hz : z ∈ E)
      (xs : ∀ k, (Pκ (some k)).flow.SpaceTime)
      (hx : Cκ.PointConvergesWithin (fun o => (extend (P := Pκ) z xs o).time)
        (fun o => (extend (P := Pκ) z xs o).point) ∅) :
      Tendsto (fun k => curvatureRadius (S (κ k)) (xs k).point.val (xs k).time)
        atTop (𝓝 (R z)) :=
    hdata' κ hκ z hz xs ⟨hx.1, fun a b hab => hx.2 a b hab⟩
  have hglue := exists_continuous_original_radius_on_chart_union
    (fun k => S (κ k)) (fun k => hi (κ k)) (fun k => hleft (κ k))
    (fun k => hreg (κ k)) (fun k => hf (κ k)) (fun k => hK (κ k))
    (fun k => hT (κ k)) (fun k => pole (κ k)) Pinf Cκ Qκ E R hDense hdataκ
  let Ω : ι → Type u := fun a =>
    ↥(interior (Qκ a).lim.times ∩ Iio T) × (Qκ a).lim.Carrier
  let e : ∀ a, Ω a → Pinf.flow.SpaceTime := fun a z =>
    (Qκ a).lim.toSpaceTime (z.2, ⟨z.1, interior_subset z.1.2.1⟩)
  let V : Set Pinf.flow.SpaceTime := ⋃ a, range (e a)
  have hcover' : (⋃ a, range (Qκ a).lim.toSpaceTime) = U := by
    change (⋃ a, range (Q a).lim.toSpaceTime) = U
    rw [hcover, hsmooth]
    ext z
    constructor
    · rintro ⟨hz, t, ht, hzt⟩
      exact ⟨hz, hzt.trans_le (hTInf.2 ht)⟩
    · intro hz
      exact ⟨hz.1, T, hTInf.1, hz.2⟩
  have hVU : V = U := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, w, hw⟩ := mem_iUnion.mp hz
      rw [← hcover']
      exact mem_iUnion_of_mem a ⟨(w.2, ⟨w.1, interior_subset w.1.2.1⟩), hw⟩
    · intro hz
      have hzf : z ∈ ⋃ a, range (Qκ a).lim.toSpaceTime := hcover'.symm ▸ hz
      obtain ⟨a, ⟨p, t⟩, hpt⟩ := mem_iUnion.mp hzf
      have ht : (t : ℝ) < T := by
        change (((Qκ a).lim.toSpaceTime (p, t)).time : ℝ) < T
        rw [hpt]
        exact hz.2
      exact mem_iUnion_of_mem a ⟨(⟨t, by rw [(hopen a).interior_eq]; exact t.2, ht⟩, p), hpt⟩
  change ∃! g : C(V, ℝ≥0∞),
    (∀ z : V, z.val ∈ E → g z = R z) ∧
    ∀ (z : V) (xs : ∀ k, (Pκ (some k)).flow.SpaceTime),
      Cκ.PointConvergesWithin (fun o => (extend (P := Pκ) z.val xs o).time)
        (fun o => (extend (P := Pκ) z.val xs o).point) {T} →
      Tendsto (fun k => curvatureRadius (S (κ k)) (xs k).point.val (xs k).time)
        atTop (𝓝 (g z)) at hglue
  rw [hVU] at hglue
  have hpoint (z : U) (xs : ∀ k, (Pκ (some k)).flow.SpaceTime) :
      Cκ.PointConvergesWithin (fun o => (extend (P := Pκ) z.val xs o).time)
        (fun o => (extend (P := Pκ) z.val xs o).point) {T} ↔
      (C.reindex (Option.map κ)).PointConvergesWithin
        (fun o => (extend (P := fun o => P (Option.map κ o)) z.val xs o).time)
        (fun o => (extend (P := fun o => P (Option.map κ o)) z.val xs o).point) ∅ := by
    exact hiff κ
      (fun o => (extend (P := fun o => P (Option.map κ o)) z.val xs o).time)
      (fun o => (extend (P := fun o => P (Option.map κ o)) z.val xs o).point)
  obtain ⟨g, hg, hu⟩ := hglue
  refine ⟨κ, hκ, g, ⟨hg.1, ?_⟩, ?_⟩
  · intro z xs hx
    exact hg.2 z xs ((hpoint z xs).mpr hx)
  · intro g' hg'
    apply hu g'
    exact ⟨hg'.1, fun z xs hx => hg'.2 z xs ((hpoint z xs).mp hx)⟩
end Bamler.SmoothFlow

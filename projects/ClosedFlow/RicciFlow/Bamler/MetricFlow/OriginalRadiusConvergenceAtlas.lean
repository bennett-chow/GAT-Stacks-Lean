/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalHereditaryRadiusLimits
import RicciFlow.Bamler.MetricFlow.OriginalUniversalRadiusChartLimits
import RicciFlow.Bamler.MetricFlow.SmoothSetOpenness
/-! # An actual original convergence atlas with the same universal radius
Terminal insertion and hereditary original-source limits permit a genuine atlas
subsequence without reselecting the radius. All atlas conclusions are retained.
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
/-- Construct a genuine atlas of the original strict-past native smooth locus,
retaining its full compatibility packet and the SAME universal original radius. -/
theorem exists_original_convergence_atlas_with_same_radius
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
      (R : Pinf.flow.SpaceTime → ℝ≥0∞),
      MetricFlowPair.ConvergesWithinOnCompacts P C ∅ →
      (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
        ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
          C.PointConvergesWithin (fun o => (extend z xs o).time)
            (fun o => (extend z xs o).point) ∅ →
          Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
            atTop (𝓝 (R z))) →
      ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
        (hcompat : RegularPartsCompatible P),
      ∃ C' : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) Iinf,
        Setting P C' {T} (bamlerHn n) ∧
        (∀ (κ : ℕ → ℕ) (t : ∀ o, (P (Option.map κ o)).times)
          (x : ∀ o, (P (Option.map κ o)).flow.Slice (t o)),
          (C'.reindex (Option.map κ)).PointConvergesWithin t x {T} ↔
            (C.reindex (Option.map κ)).PointConvergesWithin t x ∅) ∧
        ∃ κ : ℕ → ℕ, StrictMono κ ∧
          ∃ (ι : Type) (_ : Countable ι)
            (Q : ι → ConvergenceChart (fun o => P (Option.map κ o))
              (C'.reindex (Option.map κ)) {T}),
            let U := smoothSet C ∅ hI hIn hcompat ∩ {z | (z.time : ℝ) < T}
            IsOpen U ∧ (⋃ a, range (Q a).lim.toSpaceTime) = U ∧
            LocallyFinite (fun a => (Subtype.val : U → _) ⁻¹' range (Q a).lim.toSpaceTime) ∧
            (∀ a b, TransitionsTendstoId (Q a) (Q b)) ∧
            (∀ a b, HeatKernelPairTendsto (Q a) (Q b)) ∧
            (∀ a, TimewiseTendsto (Q a)) ∧ (∀ a, IsOpen (Q a).lim.times) ∧
            (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
              ∀ xs : ∀ k, (P (some (κ k))).flow.SpaceTime,
              (C'.reindex (Option.map κ)).PointConvergesWithin
                (fun o => (extend (P := fun o => P (Option.map κ o)) z xs o).time)
                (fun o => (extend (P := fun o => P (Option.map κ o)) z xs o).point) ∅ →
              Tendsto (fun k => curvatureRadius (S (κ k)) (xs k).point.val (xs k).time)
                atTop (𝓝 (R z))) ∧
          ∃ N : ι → ℕ,
            ∃ hadm : ∀ a k, N a ≤ k → interior (Q a).lim.times ⊆ ((Q a).chart k).openTimes,
              let F : ∀ a, ℕ → (↥(interior (Q a).lim.times ∩ Iio T) ×
                  (Q a).lim.Carrier) → ℝ≥0∞ :=
                fun a k z => if hk : N a ≤ k then
                  curvatureRadius (S (κ k))
                    (((Q a).chart k).slice ⟨z.1, (hadm a k hk z.1.2.1).1⟩
                      ((Q a).toCarrier k z.2)).val z.1
                else 0
              let e : ∀ a, (↥(interior (Q a).lim.times ∩ Iio T) ×
                  (Q a).lim.Carrier) → Pinf.flow.SpaceTime :=
                fun a z => (Q a).lim.toSpaceTime (z.2, ⟨z.1, interior_subset z.1.2.1⟩)
              let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
              ∀ a, Continuous (R ∘ e a) ∧
                (∀ z, Tendsto (fun k => F a k z) atTop (𝓝 (R (e a z)))) ∧
                ∀ K : Set (↥(interior (Q a).lim.times ∩ Iio T) × (Q a).lim.Carrier),
                  IsCompact K → TendstoUniformlyOn (F a) (R ∘ e a) atTop K := by
  classical
  intro sources domains P C R hconv hdata hI hIn hcompat
  obtain ⟨C', hS, hiff, hdata'⟩ :=
    exists_original_terminal_setting_with_hereditary_radius_limits
      S hi hleft hf hK hT pole Pinf hfull hiInf hleftInf hHInf hTInf hsingle C R hconv hdata
  have hb := hiff id
  rw [Option.map_id] at hb
  have hsmooth : smoothSet C' {T} hI hIn hcompat = smoothSet C ∅ hI hIn hcompat :=
    smoothSet_congr_pointConvergence C' C hI hIn hcompat hb
  obtain ⟨ns, hns, ι, hι, Q, hcover, hLF, htrans, hheat, htime, hopen⟩ :=
    thm921_atlas_of_setting_isOpen hS hI hIn hcompat id strictMono_id
  let κ := id ∘ ns
  have hκ : StrictMono κ := strictMono_id.comp hns
  let U := smoothSet C ∅ hI hIn hcompat ∩ {z | (z.time : ℝ) < T}
  have heq : smoothSet C' {T} hI hIn hcompat ∩
      {z | ∃ s ∈ Iinf, (z.time : ℝ) < s} = U := by
    rw [hsmooth]
    ext z
    constructor
    · rintro ⟨hz, t, ht, hzt⟩
      exact ⟨hz, hzt.trans_le (hTInf.2 ht)⟩
    · intro hz
      exact ⟨hz.1, T, hTInf.1, hz.2⟩
  have hcover' : (⋃ a, range (Q a).lim.toSpaceTime) = U := hcover.trans heq
  have hLF' : LocallyFinite (fun a =>
      (Subtype.val : U → _) ⁻¹' range (Q a).lim.toSpaceTime) := by
    change LocallyFinite (fun a =>
      (Subtype.val : ↥(smoothSet C' {T} hI hIn hcompat ∩
        {z | ∃ s ∈ Iinf, (z.time : ℝ) < s}) → _) ⁻¹'
          range (Q a).lim.toSpaceTime) at hLF
    rw [heq] at hLF
    exact hLF
  have hopenU : IsOpen U := by
    rw [← hcover']
    exact isOpen_iUnion fun a => (Q a).lim.isOpen_range_toSpaceTime
  refine ⟨C', hS, hiff, κ, hκ, ι, hι, Q, hopenU, hcover', hLF',
    htrans, hheat, htime, hopen, hdata' κ hκ, ?_⟩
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
  have hdataκ (z : Pinf.flow.SpaceTime) (hz : (z.time : ℝ) < T)
      (xs : ∀ k, (Pκ (some k)).flow.SpaceTime)
      (hx : Cκ.PointConvergesWithin (fun o => (extend (P := Pκ) z xs o).time)
        (fun o => (extend (P := Pκ) z xs o).point) ∅) :
      Tendsto (fun k => curvatureRadius (S (κ k)) (xs k).point.val (xs k).time)
        atTop (𝓝 (R z)) :=
    hdata' κ hκ z hz xs ⟨hx.1, fun a b hab => hx.2 a b hab⟩
  obtain ⟨N, hadm, hlimits⟩ := exists_original_atlas_radius_limits_of_universal_convergence
    (fun k => S (κ k)) (fun k => hi (κ k)) (fun k => hleft (κ k))
    (fun k => hreg (κ k)) (fun k => hf (κ k)) (fun k => hK (κ k))
    (fun k => hT (κ k)) (fun k => pole (κ k)) Pinf Cκ Qκ R hdataκ
  exact ⟨N, hadm, hlimits⟩
end Bamler.SmoothFlow

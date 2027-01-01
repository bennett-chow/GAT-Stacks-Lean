/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalRadiusConvergenceAtlas
import RicciFlow.Bamler.MetricFlow.OriginalRadiusNativeStability
/-! # A genuine radius atlas on the exact final native smooth locus
The same universal original radius prevents enlargement of the native smooth locus
along the actual atlas subsequence. Every convergence and chart-radius field stays.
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
/-- Construct the genuine atlas with its full convergence packet and SAME radius;
its final strict-past native locus equals the original one and has the exact zero law. -/
theorem exists_original_native_radius_atlas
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
      (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
        (R z = 0 ↔ z ∉ smoothSet C ∅ hI hIn hcompat)) →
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
            (smoothSet (P := fun o => P (Option.map κ o)) (C'.reindex (Option.map κ)) {T}
              (fun o => hI (Option.map κ o)) (fun o => hIn (Option.map κ o))
              (fun o => hcompat (Option.map κ o)) ∩ {z | (z.time : ℝ) < T} = U) ∧
            (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
              (R z = 0 ↔ z ∉ smoothSet (P := fun o => P (Option.map κ o))
                (C'.reindex (Option.map κ)) {T} (fun o => hI (Option.map κ o))
                (fun o => hIn (Option.map κ o)) (fun o => hcompat (Option.map κ o)))) ∧
            (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
              (0 < R z ↔ z ∈ smoothSet (P := fun o => P (Option.map κ o))
                (C'.reindex (Option.map κ)) {T} (fun o => hI (Option.map κ o))
                (fun o => hIn (Option.map κ o)) (fun o => hcompat (Option.map κ o)))) ∧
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
  intro sources domains P C R hconv hdata hI hIn hcompat hzero
  obtain ⟨C', hS, hiff, κ, hκ, ι, hι, Q, hopenU, hcover, hLF,
      htrans, hheat, htime, hopen, hdata', hcharts⟩ :=
    exists_original_convergence_atlas_with_same_radius
      S hi hleft hreg hf hK hT pole Pinf hfull hiInf hleftInf hHInf hTInf hsingle
      C R hconv hdata hI hIn hcompat
  have hstable := smoothSet_reindex_eq_of_original_radius_zero_law
    S hi hleft hf hK hT pole Pinf hfull hiInf hleftInf hHInf hTInf hsingle
    C R hconv hdata hI hIn hcompat hzero κ hκ
  have heq := smoothSet_congr_pointConvergence
    (C'.reindex (Option.map κ)) (C.reindex (Option.map κ))
    (fun o => hI (Option.map κ o)) (fun o => hIn (Option.map κ o))
    (fun o => hcompat (Option.map κ o)) (hiff κ)
  have hsame :
      smoothSet (P := fun o => P (Option.map κ o)) (C'.reindex (Option.map κ)) {T}
        (fun o => hI (Option.map κ o)) (fun o => hIn (Option.map κ o))
        (fun o => hcompat (Option.map κ o)) ∩ {z | (z.time : ℝ) < T} =
        smoothSet C ∅ hI hIn hcompat ∩ {z | (z.time : ℝ) < T} := by
    rw [heq]
    exact hstable.2
  have hmem (z : Pinf.flow.SpaceTime) (hz : (z.time : ℝ) < T) :
      z ∈ smoothSet (P := fun o => P (Option.map κ o)) (C'.reindex (Option.map κ)) {T}
        (fun o => hI (Option.map κ o)) (fun o => hIn (Option.map κ o))
        (fun o => hcompat (Option.map κ o)) ↔ z ∈ smoothSet C ∅ hI hIn hcompat := by
    have hm := Set.ext_iff.mp hsame z
    exact ⟨fun hx => (hm.mp ⟨hx, hz⟩).1, fun hx => (hm.mpr ⟨hx, hz⟩).1⟩
  refine ⟨C', hS, hiff, κ, hκ, ι, hι, Q, hopenU, hcover, hLF,
    htrans, hheat, htime, hopen, hsame, ?_, ?_, hdata', hcharts⟩
  · intro z hz
    exact (hzero z hz).trans (not_congr (hmem z hz).symm)
  · intro z hz
    rw [hmem z hz]
    constructor
    · intro hp
      by_contra hn
      exact (ne_of_gt hp) ((hzero z hz).mpr hn)
    · intro hs
      exact pos_iff_ne_zero.mpr (fun hz0 => ((hzero z hz).mp hz0) hs)
end Bamler.SmoothFlow

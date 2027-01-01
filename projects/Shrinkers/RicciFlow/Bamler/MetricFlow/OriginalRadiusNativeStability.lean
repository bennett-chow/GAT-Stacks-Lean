/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalHereditaryRadiusLimits
import RicciFlow.Bamler.MetricFlow.OriginalSupportCurvatureRadiusLower
import RicciFlow.Bamler.MetricFlow.PointConvergencePadding
/-! # The same original radius prevents growth of the strict-past smooth locus
Original universal limits and their exact native zero law survive every strict
subsequence. Smooth Witness positivity excludes new native points.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u v
namespace Bamler.SmoothFlow
open MetricFlow.SmoothConvergence
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
/-- Universal original-radius limits and their native zero law imply exact
strict-past stability and preserve that SAME radius along every strict subsequence. -/
theorem smoothSet_reindex_eq_of_original_radius_zero_law
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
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
      ∀ κ : ℕ → ℕ, StrictMono κ →
        (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
          ∀ xs : ∀ k, (P (some (κ k))).flow.SpaceTime,
            (C.reindex (Option.map κ)).PointConvergesWithin
              (fun o => (extend (P := fun o => P (Option.map κ o)) z xs o).time)
              (fun o => (extend (P := fun o => P (Option.map κ o)) z xs o).point) ∅ →
            Tendsto (fun k => curvatureRadius (S (κ k)) (xs k).point.val (xs k).time)
              atTop (𝓝 (R z))) ∧
        smoothSet (P := fun o => P (Option.map κ o)) (C.reindex (Option.map κ)) ∅
          (fun o => hI (Option.map κ o)) (fun o => hIn (Option.map κ o))
          (fun o => hcompat (Option.map κ o)) ∩ {z | (z.time : ℝ) < T} =
          smoothSet C ∅ hI hIn hcompat ∩ {z | (z.time : ℝ) < T} := by
  classical
  intro sources domains P C R hconv hdata hI hIn hcompat hzero κ hκ
  obtain ⟨C', hS, hiff⟩ := exists_original_singleton_terminal_setting
    hi hleft hf hK hT pole Pinf hfull hiInf hleftInf hHInf hTInf hsingle C hconv
  have hb := hiff id
  rw [Option.map_id] at hb
  have hdata' (z : Pinf.flow.SpaceTime) (hz : (z.time : ℝ) < T)
      (ys : ∀ k, (P (some (κ k))).flow.SpaceTime)
      (hy : (C.reindex (Option.map κ)).PointConvergesWithin
        (fun o => (extend (P := fun o => P (Option.map κ o)) z ys o).time)
        (fun o => (extend (P := fun o => P (Option.map κ o)) z ys o).point) ∅) :
      Tendsto (fun k => curvatureRadius (S (κ k)) (ys k).point.val (ys k).time)
        atTop (𝓝 (R z)) := by
    let d : ∀ k, (P (some k)).flow.SpaceTime := fun k =>
      ⟨⟨T, (hT k).1⟩, Classical.choice ((sources k).nonempty_slice ⟨T, (hT k).1⟩)⟩
    obtain ⟨xs, hxs⟩ := hS.exists_pointConvergesWithin_extend z d
    let ws : ∀ k, (P (some k)).flow.SpaceTime := padSubseq (κ := κ) ys xs
    have hp : C'.PointConvergesWithin (fun o => (extend (P := P) z ws o).time)
        (fun o => (extend (P := P) z ws o).point) {T} :=
      pointConvergesWithin_padSubseq C' z xs hκ ys hxs ((hiff κ _ _).mpr hy)
    have hh := (hdata z hz ws ((hb _ _).mp hp)).comp hκ.tendsto_atTop
    apply hh.congr'
    exact Eventually.of_forall fun k =>
      congrArg (fun w : (P (some (κ k))).flow.SpaceTime =>
        curvatureRadius (S (κ k)) w.point.val w.time) (padSubseq_apply hκ ys xs k)
  let domainsκ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (κ k)).carrier)
  let Pκ : ∀ o, MetricFlowPair.{u} (domainsκ o) := fun o => match o with
    | none => Pinf
    | some k => sources (κ k)
  let Cκ : MetricFlow.Correspondence.{u, v} (fun o => (Pκ o).flow) Iinf := {
    Space := C.Space
    metric := C.metric
    times := fun o => C.times (Option.map κ o)
    subset_domain := by intro o; cases o <;> exact C.subset_domain _
    subset_ambient := fun o => C.subset_ambient (Option.map κ o)
    embedding := fun o => match o with
      | none => C.embedding none
      | some k => C.embedding (some (κ k))
    isometry_embedding := by intro o; cases o <;> exact C.isometry_embedding _ }
  let hiκ : ∀ o, (Pκ o).times.OrdConnected := by
    intro o
    cases o with
    | none => exact hI none
    | some k => exact hI (some (κ k))
  let hnκ : ∀ o, (Pκ o).times.Nontrivial := by
    intro o
    cases o with
    | none => exact hIn none
    | some k => exact hIn (some (κ k))
  let hcκ : RegularPartsCompatible Pκ := by
    intro o
    cases o with
    | none => exact hcompat none
    | some k => exact hcompat (some (κ k))
  have hdataκ (z : Pinf.flow.SpaceTime) (hz : (z.time : ℝ) < T)
      (xs : ∀ k, (Pκ (some k)).flow.SpaceTime)
      (hx : Cκ.PointConvergesWithin (fun o => (extend (P := Pκ) z xs o).time)
        (fun o => (extend (P := Pκ) z xs o).point) ∅) :
      Tendsto (fun k => curvatureRadius (S (κ k)) (xs k).point.val (xs k).time)
        atTop (𝓝 (R z)) := hdata' z hz xs ⟨hx.1, fun a b hab => hx.2 a b hab⟩
  refine ⟨hdata', ?_⟩
  apply Subset.antisymm
  · intro z hz
    have hsm : IsSmoothAt Cκ ∅ hiκ hnκ hcκ z := by
      obtain ⟨w⟩ := hz.1
      exact ⟨{ w with
        converges := ⟨w.converges.1, fun a b hab => w.converges.2 a b hab⟩
        terminal := fun ht => False.elim ((not_le_of_gt hz.2) (ht.2 hTInf.1)) }⟩
    have hpos : 0 < R z :=
      original_radius_limit_pos_of_isSmoothAt
        (fun k => S (κ k)) (fun k => hi (κ k)) (fun k => hleft (κ k))
        (fun k => hf (κ k)) (fun k => hK (κ k)) (fun k => hT (κ k))
        (fun k => pole (κ k)) Pinf Cκ hiκ hnκ hcκ z hsm hz.2 id strictMono_id (R z)
        (by
          intro xs hx
          exact hdataκ z hz.2 xs ⟨hx.1, fun a b hab => hx.2 a b hab⟩)
    refine ⟨?_, hz.2⟩
    by_contra hn
    exact hpos.ne' ((hzero z hz.2).mpr hn)
  · intro z hz
    exact ⟨smoothSet_subset_comp_strictMono hκ hz.1, hz.2⟩
end Bamler.SmoothFlow

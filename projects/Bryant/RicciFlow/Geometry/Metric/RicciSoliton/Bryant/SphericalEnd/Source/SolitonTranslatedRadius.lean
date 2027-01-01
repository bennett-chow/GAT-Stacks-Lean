/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedRealization
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalRadiusAtlas
import RicciFlow.Bamler.MetricFlow.PointRepresentationStrict
import RicciFlow.Bamler.MetricFlow.StrictConvergenceTheorems
import RicciFlow.Bamler.MetricFlow.PairTimewiseProbability
import RicciFlow.Bamler.MetricFlow.PointConvergencePadding
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDomain

/-! # Original physical curvature radii for translated points recovered on a subsequence -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
open SteadyTranslation
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)

open Classical in
private theorem tendsto_interleaved {Z : Type*} [MetricSpace Z] {u v : ℕ → Z} {p : Z}
    {κ : ℕ → ℕ} (hκ : StrictMono κ) (hu : Tendsto (u ∘ κ) atTop (𝓝 p))
    (hv : Tendsto v atTop (𝓝 p)) :
    Tendsto (fun i => if i ∈ range κ then u i else v i) atTop (𝓝 p) := by
  classical
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨A, hA⟩ := Metric.tendsto_atTop.mp hu ε hε
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp hv ε hε
  refine ⟨max (κ A) B, fun i hi => ?_⟩
  split_ifs with h
  · obtain ⟨j,rfl⟩ := h
    exact hA j (hκ.le_iff_le.mp ((le_max_left _ _).trans hi))
  · exact hB i ((le_max_right _ _).trans hi)

local notation "Πst" => B.subsequencePairs D.index
local notation "𝒞" => D.correspondence

/-- The physical radius for an atlas built on an entire sequence also controls
its arbitrary further subsequences, with moving physical times and labels. -/
theorem RadiusAtlas.supported_subsequence_radius_limit
    (z : (Πst none).flow.SpaceTime) (hz : (z.time : ℝ) < 0)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) (ys : ∀ k, (Πst (some (κ k))).flow.SpaceTime)
    (hy : ((𝒞).reindex (Option.map κ)).PointConvergesWithin
      (fun o => (extend (P := fun o => Πst (Option.map κ o)) z ys o).time)
      (fun o => (extend (P := fun o => Πst (Option.map κ o)) z ys o).point) ∅) :
    Tendsto (fun k => curvatureRadius (B.originalSolution (D.index (κ k)))
      (ys k).point.val (ys k).time) atTop (𝓝 (D.radius z)) := by
  classical
  let e (k : ℕ) : (Πst (some k)).flow.SpaceTime :=
    ⟨⟨0, (greatest (D.index k)).1⟩, Classical.choice ((Πst (some k)).nonempty_slice _)⟩
  obtain ⟨xs,hxs⟩ := D.setting.exists_pointConvergesWithin_extend z e
  have hi := D.point_iff id
  rw [Option.map_id] at hi
  let ws := padSubseq (κ := κ) ys xs
  have hall := pointConvergesWithin_padSubseq 𝒞 z xs hκ ys ((hi _ _).mp hxs) hy
  have hh := (D.supported_point_limits z hz ws hall).comp hκ.tendsto_atTop
  apply hh.congr'
  exact Eventually.of_forall fun k =>
    congrArg (fun w : (Πst (some (κ k))).flow.SpaceTime =>
      curvatureRadius (B.originalSolution (D.index (κ k))) w.point.val w.time)
      (padSubseq_apply hκ ys xs k)

/-- At a retained time, a marked subsequence sees the same physical curvature
radius as the atlas built on the full sequence. The unspecified stages are
filled using full support and strict convergence of the distinguished measures. -/
theorem RadiusAtlas.tendsto_radius_of_subsequence_at {s : ℝ} (hs₀ : s < 0)
    (hs : ∀ o, s ∈ (𝒞).times o) {J : Set ℝ} (hsJ : s ∈ J)
    (hJ : ConvergesWithinOnCompacts Πst 𝒞 J)
    (x : (ofConjugateHeatFlowSupport μ).flow.Slice (retainedSliceTime 𝒞 hs none))
    (y : ∀ i, (Πst (some i)).flow.Slice (retainedSliceTime 𝒞 hs (some i)))
    {κ : ℕ → ℕ} (hκ : StrictMono κ)
    (hy : Tendsto (fun n => (𝒞).embedding (some (κ n)) ⟨s, hs _⟩ (y (κ n))) atTop
      (𝓝 ((𝒞).embedding none ⟨s, hs none⟩ x))) :
    Tendsto (fun n => curvatureRadius (B.originalSolution (D.index (κ n))) (y (κ n)).val s)
      atTop (𝓝 (D.radius ⟨retainedSliceTime 𝒞 hs none, x⟩)) := by
  classical
  obtain ⟨b,hb⟩ := (𝒞).exists_tendsto_embedding_of_strictlyConvergesWithin hs
    (fun o => (Πst o).conjugate.probability (retainedSliceTime 𝒞 hs o))
    (hJ.strictlyConvergesWithin_probability hs hsJ) ((ofConjugateHeatFlowSupport μ).fullSupport _) x
  let w (i : ℕ) := if i ∈ range κ then y i else b i
  let v : ∀ o, (Πst o).flow.Slice (retainedSliceTime 𝒞 hs o) :=
    fun o => match o with | none => x | some i => w i
  have hemb : Tendsto (fun i => (𝒞).embedding (some i) ⟨s, hs _⟩ (v (some i))) atTop
      (𝓝 ((𝒞).embedding none ⟨s, hs none⟩ (v none))) := by
    let U (i : ℕ) : (𝒞).Space ⟨s,(𝒞).subset_ambient none (hs none)⟩ :=
      (𝒞).embedding (some i) ⟨s, hs _⟩ (y i)
    let V (i : ℕ) : (𝒞).Space ⟨s,(𝒞).subset_ambient none (hs none)⟩ :=
      (𝒞).embedding (some i) ⟨s, hs _⟩ (b i)
    have h1 : Tendsto (U ∘ κ) atTop (𝓝 ((𝒞).embedding none ⟨s, hs none⟩ x)) := hy
    have h2 : Tendsto V atTop (𝓝 ((𝒞).embedding none ⟨s, hs none⟩ x)) := hb
    simpa only [v,w,apply_ite,U,V] using tendsto_interleaved hκ h1 h2
  have hpt := (hJ.pointConvergesWithin (D.ordConnected none) hs hsJ v hemb).1
  let z : (Πst none).flow.SpaceTime := ⟨retainedSliceTime 𝒞 hs none, x⟩
  let xs (i : ℕ) : (Πst (some i)).flow.SpaceTime := ⟨retainedSliceTime 𝒞 hs (some i), w i⟩
  let v' (o : Option ℕ) : (Πst o).flow.SpaceTime := ⟨retainedSliceTime 𝒞 hs o,v o⟩
  have he : extend (P := Πst) z xs = v' := by
    funext o
    cases o <;> rfl
  have ht : (𝒞).PointConvergesWithin (fun o => (extend (P := Πst) z xs o).time)
      (fun o => (extend (P := Πst) z xs o).point) ∅ := by
    rw [he]
    exact ⟨hpt.1, fun a b hab => (hpt.2 a b hab).mono_set
      (inter_subset_inter_left _ (empty_subset _))⟩
  have h := (D.supported_point_limits z hs₀ xs ht).comp hκ.tendsto_atTop
  apply h.congr'
  filter_upwards with i
  have hw : w (κ i) = y (κ i) := ite_eq_left (mem_range_self i)
  exact congrArg (fun v : (Πst (some (κ i))).flow.Slice (retainedSliceTime 𝒞 hs _) =>
    curvatureRadius (B.originalSolution (D.index (κ i))) v.val s) hw

end BryantBlueprint.PhysicalSourceSlabs

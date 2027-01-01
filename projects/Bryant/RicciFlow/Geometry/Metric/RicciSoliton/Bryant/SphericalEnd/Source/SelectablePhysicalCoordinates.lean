/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorPhysicalCoordinates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorCompactCores

/-! # Euclidean coordinates on the measured compact cores selected from the second zoom -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped ContDiff Manifold Topology ENNReal NNReal Function
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- Every finite family is allowed, including empty selections in individual charts. -/
theorem ZoomAtlas.eventually_coordinates_on_finite_cores (A : E.ZoomAtlas p)
    {s : ℝ} (hs : s < 0) {ns : ℕ → ℕ} (hm : StrictMono ns)
    (htw : ConvergesWithinOnCompacts (fun o => E.supportedPairs A.index (o.map ns))
      (A.terminalCorrespondence.reindex (Option.map ns)) ({0} ∪ {s}))
    (hc : ∀ n, s ∈ A.terminalCorrespondence.commonTimes (some (ns n)) none)
    (J : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨s, hs.le⟩ → Euc 4) (hJ : Isometry J)
    {κ : Type*} [Finite κ] (i : κ → A.chartIndex) (ht : ∀ a, s ∈ (A.chart (i a)).lim.times)
    (L : ∀ a, Set (A.chart (i a)).lim.Carrier) (hL : ∀ a, IsCompact (L a))
    (hd : Pairwise (Disjoint on fun a => ((A.chart (i a)).lim.slice ⟨s, ht a⟩ '' L a :
      Set ((ofConjugateHeatFlowSupport ν).flow.Slice ⟨s, hs.le⟩)))) :
    ∀ᶠ n in atTop, ∃ Q : S.Space → Euc 4, ContMDiff (𝓡 4) (𝓡 4) ∞ Q ∧
      (∀ a, ∃ ha : s ∈ ((A.chart (i a)).chart (ns n)).times, ∀ x ∈ L a,
        Q (((A.chart (i a)).chart (ns n)).slice ⟨s, ha⟩ ((A.chart (i a)).toCarrier (ns n) x)).val =
          J ((A.chart (i a)).lim.slice ⟨s, ht a⟩ x)) ∧
      ∀ x y, edist (Q x) (Q y) ≤ (((4 : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal : ℝ≥0) : ℝ≥0∞) *
        (4 * 2) * riemannianEDistOf ((E.slabSolution (A.index (ns n))).base.metric s) x y := by
  classical
  let T := {a : κ // (L a).Nonempty}
  have hp : Pairwise (Disjoint on fun a : T => ((A.chart (i a.val)).lim.slice
      ⟨s,ht a.val⟩ '' L a.val : Set ((ofConjugateHeatFlowSupport ν).flow.Slice ⟨s,hs.le⟩))) :=
    fun _ _ h => hd (Subtype.val_injective.ne h)
  have he := A.eventually_exists_physical_euclidean_coordinates hs hm htw hc J hJ
    (fun a : T => i a.val) (fun a => ht a.val) (fun a => L a.val) (fun a => hL a.val)
    (fun a => a.property) hp
  have ht' (a : κ) : ∀ᶠ n in atTop, s ∈ ((A.chart (i a)).chart (ns n)).times :=
    hm.tendsto_atTop.eventually ((A.chart (i a)).eventually_embedding.mono
      (fun _ h => h.1 (ht a)))
  filter_upwards [he,eventually_all.mpr ht'] with n hn hn'
  obtain ⟨Q,hQ,hmark,hLip⟩ := hn
  refine ⟨Q,hQ,?_,hLip⟩
  intro a
  by_cases h : (L a).Nonempty
  · exact hmark ⟨a,h⟩
  · exact ⟨hn' a,fun x hx => (h ⟨x,hx⟩).elim⟩

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence

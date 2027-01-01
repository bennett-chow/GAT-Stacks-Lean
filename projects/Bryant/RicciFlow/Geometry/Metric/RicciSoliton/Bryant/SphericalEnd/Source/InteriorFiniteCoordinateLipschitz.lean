/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorCoordinateLipschitz
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FiniteChartLipschitz

/-! # Uniform cross-chart distance control on the actual finite physical core lifts -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped ContDiff Manifold Topology ENNReal NNReal Function
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- Any finite collection of disjoint compact chart cores drawn from the
actual smooth atlas has a uniform cross-chart inverse Lipschitz estimate
along a retained sequence of the physical approximants. -/
theorem ZoomAtlas.eventually_finite_core_inverse_distance (A : E.ZoomAtlas p)
    {s : ℝ} (hs : s < 0) {ns : ℕ → ℕ} (hm : StrictMono ns)
    (htw : ConvergesWithinOnCompacts (fun o => E.supportedPairs A.index (o.map ns))
      (A.terminalCorrespondence.reindex (Option.map ns)) ({0} ∪ {s}))
    (hc : ∀ n, s ∈ A.terminalCorrespondence.commonTimes (some (ns n)) none)
    {κ : Type*} [Finite κ] (i : κ → A.chartIndex) (ht : ∀ a, s ∈ (A.chart (i a)).lim.times)
    (L : ∀ a, Set (A.chart (i a)).lim.Carrier) (hL : ∀ a, IsCompact (L a))
    (hd : Pairwise (Disjoint on fun a => ((A.chart (i a)).lim.slice ⟨s, ht a⟩ '' L a :
      Set ((ofConjugateHeatFlowSupport ν).flow.Slice ⟨s, hs.le⟩)))) :
    ∀ᶠ n in atTop, ∀ a b, ∀ (ha : s ∈ ((A.chart (i a)).chart (ns n)).times)
      (hb : s ∈ ((A.chart (i b)).chart (ns n)).times), ∀ x ∈ L a, ∀ y ∈ L b,
      edist ((A.chart (i a)).lim.slice ⟨s, ht a⟩ x) ((A.chart (i b)).lim.slice ⟨s, ht b⟩ y) ≤
        2 * riemannianEDistOf ((E.slabSolution (A.index (ns n))).base.metric s)
          (((A.chart (i a)).chart (ns n)).slice ⟨s,ha⟩ ((A.chart (i a)).toCarrier (ns n) x)).val
          (((A.chart (i b)).chart (ns n)).slice ⟨s,hb⟩
            ((A.chart (i b)).toCarrier (ns n) y)).val := by
  classical
  let C := A.terminalCorrespondence
  let K (a : κ) := A.chart (i a)
  let lim := C.embedding none ⟨s,(hc 0).2⟩
  let stg (n : ℕ) := C.embedding (some (ns n)) ⟨s,(hc n).1⟩
  let j (a : κ) (x : L a) := lim ((K a).lim.slice ⟨s, ht a⟩ x)
  let jₙ (n : ℕ) (a : κ) (x : L a) := if h : s ∈ ((K a).chart (ns n)).times then
    stg n (((K a).chart (ns n)).slice ⟨s,h⟩ ((K a).toCarrier (ns n) x)) else j a x
  let : ∀ a, CompactSpace (L a) := fun a => isCompact_iff_compactSpace.mp (hL a)
  have hi := C.isometry_embedding none ⟨s,(hc 0).2⟩
  have hiₙ (n : ℕ) := C.isometry_embedding (some (ns n)) ⟨s,(hc n).1⟩
  have happ (n : ℕ) (a : κ) (x : L a) (h : s ∈ ((K a).chart (ns n)).times) :
      jₙ n a x = stg n (((K a).chart (ns n)).slice ⟨s,h⟩ ((K a).toCarrier (ns n) x)) :=
    dite_eq_left h
  have hj (a : κ) : Continuous (j a) := hi.continuous.comp
    (((K a).lim.isOpenEmbedding_slice_of_leftAccumulation ⟨s, ht a⟩
      (isLeftAccumulationTime_Iic hs.le)).continuous.comp continuous_subtype_val)
  have hinj (a : κ) : Function.Injective (j a) := hi.injective.comp
    (((K a).lim.injective_slice ⟨s, ht a⟩).comp Subtype.val_injective)
  have hdis : Pairwise (fun a b => Disjoint (range (j a)) (range (j b))) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,he⟩
    exact Set.disjoint_left.mp (hd hab) (mem_image_of_mem _ x.2) ⟨y,y.2,hi.injective he⟩
  have hclose (a : κ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x, dist (jₙ n a x) (j a x) < ε := by
    have h := A.timewise (i a) ns hm s (ht a) htw (fun tm hg => by
      have he := hg.unique (show IsGreatest (Iic (0:ℝ)) 0 from ⟨mem_Iic.mpr le_rfl,fun _ h => h⟩)
      simpa only [he] using hs) (L a) (hL a) ε hε
    filter_upwards [h] with n hn x
    obtain ⟨htn,_,he⟩ := hn x x.2
    rw [show jₙ n a x = _ from dite_eq_left htn]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp
      (by simpa only [← edist_dist] using he)
  have hloc (a : κ) (x : L a) : ∃ U : Set (L a), IsOpen U ∧ x ∈ U ∧ ∀ᶠ n in atTop,
      ∀ y ∈ U, ∀ z ∈ U, dist (j a y) (j a z) ≤ 2 * dist (jₙ n a y) (jₙ n a z) := by
    obtain ⟨V,hV,hpair⟩ := A.eventually_local_coordinate_distance (i a) ⟨s, ht a⟩ hs x
    refine ⟨Subtype.val ⁻¹' interior V, isOpen_interior.preimage continuous_subtype_val,
      mem_interior_iff_mem_nhds.mpr hV,?_⟩
    filter_upwards [hm.tendsto_atTop.eventually hpair] with n hn y hy z hz
    obtain ⟨h,hdist⟩ := hn
    have he := hdist y (interior_subset hy) z (interior_subset hz)
    change dist (lim _) (lim _) ≤ 2 * dist (jₙ n a y) (jₙ n a z)
    rw [happ n a y h,happ n a z h,hi.dist_eq,(hiₙ n).dist_eq]
    have hfinite := ENNReal.toReal_mono (b := 2 * edist
      (((K a).chart (ns n)).slice ⟨s,h⟩ ((K a).toCarrier (ns n) y))
      (((K a).chart (ns n)).slice ⟨s,h⟩ ((K a).toCarrier (ns n) z)))
      (by finiteness) he
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,edist_dist,
      ENNReal.toReal_ofReal dist_nonneg]
      using hfinite
  filter_upwards [SphericalEnd.eventually_inverse_lipschitz_finite_cores j jₙ hj hinj hdis
    hclose hloc] with n hn a b ha hb x hx y hy
  have h := hn a b ⟨x,hx⟩ ⟨y,hy⟩
  rw [happ n a _ ha,happ n b _ hb,(hiₙ n).dist_eq] at h
  simp only [j,lim,hi.dist_eq] at h
  have he := ENNReal.ofReal_le_ofReal h
  change edist ((K a).lim.slice ⟨s, ht a⟩ x) ((K b).lim.slice ⟨s, ht b⟩ y) ≤ 2 *
    edist (((K a).chart (ns n)).slice ⟨s,ha⟩ ((K a).toCarrier (ns n) x))
      (((K b).chart (ns n)).slice ⟨s,hb⟩ ((K b).toCarrier (ns n) y))
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ← edist_dist] using he

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence

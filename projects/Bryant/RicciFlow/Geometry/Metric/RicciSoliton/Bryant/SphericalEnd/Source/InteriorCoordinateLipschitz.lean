/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomFlatChart
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentificationGeneric
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-! # Uniform inverse distance estimates on the physical second-zoom chart cores -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric RicciFlow.Geometry
open scoped ContDiff Manifold Topology ENNReal NNReal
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

/-- The chart lifts are actual smooth embeddings into the closed physical
manifold and converge in the metric derivative norms on every compact core. -/
theorem ZoomAtlas.eventually_physical_chart_pullMetric (A : E.ZoomAtlas p) (i : A.chartIndex)
    (s : (A.chart i).lim.times) (hs : (s : ℝ) < 0) (y : (A.chart i).lim.Carrier)
    (L : Set (A.chart i).lim.Carrier) (hL : IsCompact L) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let K := A.chart i
    ∀ᶠ n in atTop, ∃ hn : (s : ℝ) ∈ (K.chart n).times,
      let σ : K.lim.Carrier → S.Space := fun z => ((K.chart n).slice ⟨s,hn⟩ (K.toCarrier n z)).val
      Function.Injective σ ∧ ∃ hσ : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 4) ∞ σ,
        metricDerivNormSupOn L m (localPullMetric ((E.slabSolution (A.index n)).base.metric s) σ hσ)
          (K.lim.metric s) (K.lim.metric s) < ε := by
  intro K
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  have hh := K.metric_tendsto L hL s s (by simpa only [Icc_self,singleton_subset_iff] using s.2)
    m ε hε
  filter_upwards [hh,K.eventually_embedding] with n hn hemb
  obtain ⟨hmap,hclose⟩ := hn
  let st : (K.chart n).times := ⟨s,hemb.1 s.2⟩
  let j := A.index n
  let g := (E.slabSolution j).base.metric
  let φ := K.chart n
  let π : φ.Carrier → S.Space := fun z => (φ.slice st z).val
  have hleft (u : ℝ) (hu : u ∈ E.window j) : ∃ v ∈ E.window j, v < u := by
    obtain ⟨v,hv,hvu⟩ := exists_between hu.1
    exact ⟨v,⟨hv,hvu.le.trans hu.2⟩,hvu⟩
  let ψ := ricciFlowHeatKernelSupportRegularChart ordConnected_Ioc hleft
    (E.slab_ricci j) (E.slab_kernel j) (E.greatest j) (E.point j).val
  have hd : φ.dim = 4 := φ.dim_eq_of_toSpaceTime_eq ψ st.2
    (show (st : ℝ) ∈ ψ.times from ⟨φ.times_subset st.2,hs⟩)
    (y := K.toCarrier n y) (z := π (K.toCarrier n y)) rfl
  obtain ⟨hinj,hπ,hg⟩ := chart_pullMetric φ (g s) st π hd
    (Subtype.val_injective.comp (φ.injective_slice st)) (fun _ _ => rfl)
  have hσ : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 4) ∞ (π ∘ K.toCarrier n) :=
    fun z => (hmap z).comp (hg := hπ _)
  refine ⟨st.2,hinj.comp hemb.2.1,hσ,?_⟩
  change metricDerivNormSupOn L m (localPullMetric (g s) (π ∘ K.toCarrier n) hσ)
    (K.lim.metric s) (K.lim.metric s) < ε
  rw [← localPullMetric_comp _ π (K.toCarrier n) hπ hmap hσ,hg]
  exact hclose s ⟨le_rfl,le_rfl⟩

private theorem inverse_dist_of_close_metric {a b : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (Euc a) M] [IsManifold (𝓡 a) ∞ M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace (Euc b) N] [IsManifold (𝓡 b) ∞ N] [T2Space N]
    (hd : a = b) (g : SmoothRiemannianMetric (𝓡 a) M) (h : SmoothRiemannianMetric (𝓡 b) N)
    (σ : M → N) (hinj : Function.Injective σ) (hσ : IsLocalDiffeomorph (𝓡 a) (𝓡 b) ∞ σ)
    (o : M) {r : ℝ} (hr : 0 < r) (hc : IsCompact (riemannianClosedBallOf g o r))
    (hclose : metricDerivNormSupOn (riemannianClosedBallOf g o r) 0 (localPullMetric h σ hσ) g g <
      1 / 2) {x y : M} (hx : x ∈ riemannianClosedBallOf g o (r / 16))
    (hy : y ∈ riemannianClosedBallOf g o (r / 16)) :
    riemannianEDistOf g x y ≤ 2 * riemannianEDistOf h (σ x) (σ y) := by
  subst b
  let : Nonempty M := ⟨o⟩
  have hh := riemannianEDistOf_bounds_of_inner_bounds g h (U := univ) isOpen_univ
    (isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mp hσ) hinj.injOn o
    (by positivity : 0 ≤ r / 16) (by norm_num : (1:ℝ) ≤ 2)
    (by linarith : 3*(2:ℝ)^2*(r / 16) < r) hc (subset_univ _) (fun z hz v => ?_) hx hy
  · simpa only [ENNReal.ofReal_ofNat] using hh.2
  · simpa only [localPullMetric_inner,show (2:ℝ)^2 = 4 by norm_num] using
      inner_comparison_of_metricDerivNormSupOn_lt hc (by norm_num : (1:ℝ)<4)
        (hclose.trans (by norm_num)) hz v

/-- Every point of a regular chart has a fixed neighborhood where the lifted
coordinates have inverse Lipschitz constant two in the physical ambient
distance, uniformly at sufficiently late stages. -/
theorem ZoomAtlas.eventually_local_coordinate_distance (A : E.ZoomAtlas p) (i : A.chartIndex)
    (s : (A.chart i).lim.times) (hs : (s : ℝ) < 0) (y : (A.chart i).lim.Carrier) :
    let K := A.chart i
    ∃ V ∈ 𝓝 y, ∀ᶠ n in atTop, ∃ hn : (s : ℝ) ∈ (K.chart n).times,
      let σ : K.lim.Carrier → S.Space := fun z => ((K.chart n).slice ⟨s,hn⟩ (K.toCarrier n z)).val
      ∀ x ∈ V, ∀ z ∈ V, edist (K.lim.slice s x) (K.lim.slice s z) ≤
        2 * riemannianEDistOf ((E.slabSolution (A.index n)).base.metric s) (σ x) (σ z) := by
  intro K
  let g := K.lim.metric s
  obtain ⟨U,hU,hlocal⟩ := K.lim.localIsometry s y
  obtain ⟨r,hr,hcompact,hsub⟩ := exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
    g y hU
  let V := riemannianClosedBallOf g y (r / 16)
  have hVU : V ⊆ U := (riemannianClosedBallOf_mono g y (by linarith : r / 16 ≤ r)).trans hsub
  refine ⟨V,mem_interior_iff_mem_nhds.mp (mem_interior_riemannianClosedBallOf g y (by positivity)),
    ?_⟩
  filter_upwards [A.eventually_physical_chart_pullMetric i s hs y _ hcompact 0
    (by norm_num : (0:ℝ)<1 / 2)] with n hn
  obtain ⟨ht,hinj,hσ,hclose⟩ := hn
  refine ⟨ht,?_⟩
  intro σ x hx z hz
  rw [hlocal x (hVU hx) z (hVU hz)]
  exact inverse_dist_of_close_metric (A.chart_dim i s hs y) _ _ _ hinj hσ y hr hcompact hclose hx hz

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence

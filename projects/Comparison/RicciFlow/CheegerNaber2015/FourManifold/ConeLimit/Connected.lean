import RicciFlow.CheegerNaber2015.ConeExclusion.LinkConnectivity.ConeChords
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkConnectivity.LimitExcess
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.RicciLimit.Geodesic
import RicciFlow.CheegerNaber2015.FourManifold.ConeLimit.OriginalLimit
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkConnectivity.Dimension

/-! A disconnected smooth link would force positive excess along arbitrarily long segments. -/
noncomputable section
open Manifold Metric Set Filter WithLp MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace Metric.SplitCone
variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] {k : ℕ}

omit [CompactSpace Z] in
private theorem exists_other_mem_of_threeLink [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
    {U : Set Z} (hU : IsOpen U) {z : Z} (hz : z ∈ U) : ∃ w ∈ U, w ≠ z := by
  by_contra! h
  have hsingle : U = {z} := subset_antisymm (fun w hw => h w hw) (singleton_subset_iff.mpr hz)
  let e := chartAt (EuclideanSpace ℝ (Fin 3)) z
  have ho := e.isOpen_image_of_subset_source (hsingle ▸ hU)
    (singleton_subset_iff.mpr (mem_chart_source _ z))
  rw [image_singleton] at ho
  have hall := (show IsClopen {e z} from ⟨isClosed_singleton, ho⟩).eq_univ
    (singleton_nonempty _)
  obtain ⟨w, hw⟩ := exists_ne (e z)
  exact hw (show w ∈ ({e z} : Set _) from hall ▸ mem_univ w)

private theorem pi_le_dist_of_clopen_separation
    (hseg : ∀ a b : SplitCone k Z, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    {U : Set Z} (hU : IsClopen U) {z w : Z} (hz : z ∈ U) (hw : w ∉ U) :
    Real.pi ≤ dist z w := by
  by_contra! h
  obtain ⟨γ⟩ := joined_of_dist_lt_pi_of_cone_geodesics hseg h
  have he := (hU.preimage γ.continuous).eq_univ
    (show (γ ⁻¹' U).Nonempty from ⟨0, by simpa using hz⟩)
  apply hw
  have hm : (1 : unitInterval) ∈ γ ⁻¹' U := he ▸ mem_univ 1
  simpa using hm

/-- A three-dimensional link with cone geodesics is preconnected under uniform small excess for
remote poles. Both metric properties are consequences of the original Ricci limit. -/
theorem preconnectedSpace_threeLink_of_remote_pole_excess
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
    (hseg : ∀ a b : SplitCone k Z, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    (hex : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ o a c x : SplitCone k Z,
      T ≤ dist o a → T ≤ dist o c → dist a o + dist c o = dist a c →
        dist x o ≤ 1 → dist a x + dist c x - dist a c ≤ ε) : PreconnectedSpace Z := by
  constructor
  apply isClopen_univ.isPreconnected_iff.mpr
  intro U V hU _ hUne hVne hdis _
  obtain ⟨z, hz⟩ := hUne
  obtain ⟨w, hw, hwz⟩ := exists_other_mem_of_threeLink hU.isOpen hz
  obtain ⟨y, hy⟩ := hVne
  have hyU : y ∉ U := fun hyU => disjoint_left.mp hdis hyU hy
  have hzy := pi_le_dist_of_clopen_separation hseg hU hz hyU
  have hwy := pi_le_dist_of_clopen_separation hseg hU hw hyU
  let α := min Real.pi (dist z w)
  have hα : 0 < α := lt_min Real.pi_pos (dist_pos.mpr hwz.symm)
  have hcos : Real.cos α < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0)
      (min_le_left Real.pi (dist z w)) hα
  obtain ⟨T, hT, hrem⟩ := hex ((1 - Real.cos α) / 2) (by linarith)
  let t : Ioi (0 : ℝ) := ⟨T, hT⟩
  let r : Ioi (0 : ℝ) := ⟨1, by norm_num [mem_Ioi]⟩
  have ha := dist_rayPoint_vertex (k := k) t z
  have hc := dist_rayPoint_vertex (k := k) t y
  have hxy := dist_rayPoint_of_pi_le (k := k) t r (z := y) (w := w)
    (by rwa [dist_comm])
  have hac := dist_rayPoint_of_pi_le (k := k) t t hzy
  have H := hrem vertex (rayPoint k t z) (rayPoint k t y) (rayPoint k r w)
    (by rw [dist_comm, ha]) (by rw [dist_comm, hc])
    (by rw [ha, hc, hac]) (by rw [dist_rayPoint_vertex])
  have hax := sub_cos_le_dist_rayPoint (k := k) t z w
  rw [hxy, hac] at H
  change t.val - Real.cos α ≤ dist (rayPoint k t z) (rayPoint k r w) at hax
  dsimp only [r] at H
  linarith

end Metric.SplitCone

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Curvature Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The actual angular link of the codimension-four cone limit is preconnected. -/
theorem connectedSpace_threeLink_of_ricci_norm_decay {n : ℕ} (hn : 4 ≤ n)
    (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {v : ℝ} (hv : 0 < v) {Z : Type} [MetricSpace Z] [CompactSpace Z]
    (b : SplitCone (n - 4) Z) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace (𝓡 n) (M i)
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) (M i) (g i)
      (riemannianBallOf (g i) (p i) 1)) → TendstoPointedGromovHausdorff M p b →
    ConnectedSpace Z := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
    fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hv₁ hlim
  obtain ⟨S⟩ := nonempty_smooth_threeLink_of_ricci_norm_decay hn M g hg p hδ hRic hv b hv₁ hlim
  let := S.linkAtlas
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let := nonempty_link_of_ricci_norm_decay (by omega) (by omega) M g hg p hδ hRic hv b hv₁ hlim
  let := SplitCone.preconnectedSpace_threeLink_of_remote_pole_excess
    (exists_geodesic_of_complete_riemannian_pointed_limit M g hg p b hlim)
    (exists_remote_pole_excess_bound_of_ricci_norm_decay (by omega) M g hg p hδ hRic b hlim)
  exact ⟨‹Nonempty Z›⟩

end DifferentialGeometry

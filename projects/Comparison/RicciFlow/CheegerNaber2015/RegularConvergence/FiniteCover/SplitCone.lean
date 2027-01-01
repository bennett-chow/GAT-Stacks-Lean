import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Compact
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkConnectivity.Connected

/-! Original noncollapsed split-cone limits give the simultaneous cover in their smooth region. -/
noncomputable section
open Manifold Metric Filter Set WithLp MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Curvature Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u
variable {n : ℕ} (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
  (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
  (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
  {v : ℝ} (hv : 0 < v) {Z : Type u} [MetricSpace Z] [CompactSpace Z] (b : SplitCone (n - 3) Z)

include hg hδ hRic hv

/-- Every point of the positive-radius region has an actual Euclidean tangent.
The source volume and Ricci bounds are required just on a tail. -/
theorem isTangentCone_euclidean_off_axis_of_ricci_norm_decay (hn : 3 ≤ n) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) (M i) (g i)
      (riemannianBallOf (g i) (p i) 1)) → TendstoPointedGromovHausdorff M p b →
    ∀ x ∈ SplitCone.positiveRegion (n - 3) Z, IsTangentCone x (0 : Euc n) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hlim x hx
  have hd : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
  obtain ⟨φ, hφ, H⟩ := extraction_forall_of_eventually fun _ : ℕ =>
    (hvol.and hRic).and (hδ.eventually_lt_const hd)
  have hnorm i y := ((H i).1.2 y).trans (H i).2.le
  have hoff : x ∉ singularStratum (n - 3) _ := by
    apply (notMem_singularStratum_iff_tangent_splitCone _ _).mpr
    have hr := (SplitCone.mem_positiveRegion_iff x).mp hx
    cases he : x.snd with
    | vertex => simp [he, EuclideanCone.radius] at hr
    | ray r z =>
      have heq : toLp 2 (x.fst, EuclideanCone.ray r z) = x := by
        apply WithLp.ofLp_injective
        exact Prod.ext rfl he.symm
      rw [← heq]
      exact exists_split_tangent_at_offAxis_limit (by omega : 0 < n) hv (n - 3)
        (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => p (φ i))
        (fun i => ricciBoundedBelow_of_metricRicci_norm_le _ _ (hnorm i))
        (fun i => (H i).1.1) b (hlim.comp hφ.tendsto_atTop) x.fst r z
  exact exists_euclidean_tangent_off_codimension_three_stratum hn (fun i => M (φ i))
    (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => p (φ i)) hv hnorm b x hoff
    (fun i => (H i).1.1) (hlim.comp hφ.tendsto_atTop)

/-- A compact part of the smooth positive-radius region has a common buffered cover
by harmonic charts on the actual source sequence, with respect to the given comparisons.
This holds for the atlas and metric of any smooth surface link produced from this limit. -/
theorem exists_regularChartCover_off_axis_of_ricci_norm_decay (hn : 3 ≤ n)
    (S : SplitCone.SmoothSurfaceLink n (n - 3) Z) {K : Set (SplitCone (n - 3) Z)}
    (hK : IsCompact K) (hKU : K ⊆ SplitCone.positiveRegion (n - 3) Z) :
    letI := S.regionAtlas
    letI := S.regionManifold
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) (M i) (g i)
      (riemannianBallOf (g i) (p i) 1)) → ∀ C : ExpandingPointedComparisons p b,
      ∃ (T : Finset K) (σ : ℕ → ℕ) (R : HarmonicRadius.RegularChartFamily T
        (SplitCone.positiveRegion (n - 3) Z) (fun i => M (σ i)) (fun i => g (σ i))), StrictMono σ ∧
        HarmonicRadius.IsRegularChartCover S.regionMetric R (fun i => p (σ i))
          (fun i => C.map (σ i)) K := by
  let := S.regionAtlas
  let := S.regionManifold
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol C
  let := connectedSpace_link_of_ricci_norm_decay hn M g hg p hδ hRic hv b hvol C.toPointed
  let : ConnectedSpace SplitCone.positiveRadius := by
    change ConnectedSpace (Ioi (0 : ℝ))
    exact isConnected_iff_connectedSpace.mp isConnected_Ioi
  let : ConnectedSpace (SplitCone.positiveRegion (n - 3) Z) :=
    SplitCone.polarHomeomorph.connectedSpace_iff.mp inferInstance
  let : LocallyCompactSpace (SplitCone.positiveRegion (n - 3) Z) :=
    (SplitCone.positiveRegion (n - 3) Z).isOpen.locallyCompactSpace
  have ht := isTangentCone_euclidean_off_axis_of_ricci_norm_decay M g hg p hδ hRic hv b hn
    hvol C.toPointed
  exact HarmonicRadius.exists_regularChartCover_of_euclidean_tangents (by omega) S.regionMetric
    S.localDistance g hg p hδ hRic b hK hKU (fun y hy => ht y (hKU hy)) C

end DifferentialGeometry

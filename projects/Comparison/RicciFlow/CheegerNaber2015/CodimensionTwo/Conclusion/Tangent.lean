import RicciFlow.CheegerNaber2015.CodimensionTwo.Conclusion.SplitRigidity
import RicciFlow.CheegerNaber2015.RicciLimits.TangentStrata

/-! Euclidean tangents off the codimension-three stratum, without classifying metric links. -/
noncomputable section
open Manifold Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Curvature
  Tensor0SBundle Integral.Measure HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- Off Sⁿ⁻³, the split tangent supplied by the classical stratification is Euclidean.
The realization of this tangent uses rescalings of the very same original manifolds. -/
theorem exists_euclidean_tangent_off_codimension_three_stratum {n : ℕ} (hn : 3 ≤ n)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i) {v : ℝ} (hv : 0 < v)
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ ((n - 1 : ℕ) : ℝ))
    {X : Type u} [MetricSpace X] (p x : X) (hx : x ∉ singularStratum (n - 3) X) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i, ENNReal.ofReal v ≤
      riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (o i) 1)) →
    TendstoPointedGromovHausdorff M o p → IsTangentCone x (0 : Euc n) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  intro hvol hlim
  let P (k : ℕ) := ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompactSpace Z)
    (q : SplitCone k Z), IsTangentCone x q
  have hraw : P ((n - 3) + 1) := (notMem_singularStratum_iff_tangent_splitCone (n - 3) x).mp hx
  have htarget : P (n - 2) :=
    Eq.mp (congrArg P (show (n - 3) + 1 = n - 2 by omega)) hraw
  obtain ⟨Z, dZ, cZ, q, a, ha, ha0, hT⟩ := htarget
  obtain ⟨φ, _, y, _, hcomplete, hcone, hnorm, hdecay, v', hv', hvball⟩ :=
    exists_noncollapsed_riemannian_tangent_realization M g hg o hv (by simpa using hRic)
      hvol p x q hlim a ha ha0 hT
  let G (i : ℕ) := scaleMetric ((a i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ha i))) (g (φ i))
  obtain ⟨J, hJ⟩ := exists_based_isometry_euclidean_of_codimension_two_split_limit
    (show 2 ≤ n by omega) (fun i => M (φ i)) G hcomplete y hdecay (Eventually.of_forall hnorm)
    hv' q (Eventually.of_forall hvball) hcone
  refine ⟨a, ha, ha0, ?_⟩
  exact hJ ▸ @TendstoPointedGromovHausdorff.map_target_isometryEquiv
    (fun _ => X)
    (fun i => (inferInstance : PseudoMetricSpace X).rescale (a i)⁻¹ (inv_pos.mpr (ha i)))
    (fun _ => x) _ _ _ _ _ hT J

end DifferentialGeometry

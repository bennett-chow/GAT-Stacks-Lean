import RicciFlow.CheegerNaber2015.ConeExclusion.Conclusion.Tangent
import RicciFlow.CheegerNaber2015.CodimensionTwo.Conclusion.Corollary

/-! The Hausdorff assertion of Theorem 1.4 for the intrinsic singular set, n≥4. -/
noncomputable section
open Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Theorem 1.4, Hausdorff assertion in dimension at least four. The original singular
set equals the classical (n−4)-stratum. Each point of its complement has positive
C¹,α harmonic radius and every proper tangent there is Euclidean. -/
theorem dimH_singularLocus_le_codimension_four {n : ℕ} (hn : 4 ≤ n)
    (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i) {v : ℝ} (hv : 0 < v)
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ ((n - 1 : ℕ) : ℝ))
    {X : Type} [MetricSpace X] [ProperSpace X] (p : X) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i, ENNReal.ofReal v ≤
      riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (o i) 1)) →
    TendstoPointedGromovHausdorff M o p →
      singularLocus n X = singularStratum (n - 4) X ∧ dimH (singularLocus n X) ≤ (n - 4 : ℕ) ∧
      ∀ x ∉ singularLocus n X, 0 < holderHarmonicRadius n x ∧ IsEuclideanRegularPoint n x := by
  classical
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  intro hvol hlim
  have hl (i : ℕ) := ricciBoundedBelow_of_metricRicci_norm_le (g i) _ (hRic i)
  have H (x : X) (hx : x ∉ singularStratum (n - 4) X) :=
    holderHarmonicRadius_pos_and_regular_of_euclidean_tangent (by omega : 2 ≤ n) M g hg o hRic
      p x (exists_euclidean_tangent_off_codimension_four_stratum hn M g hg o hv hRic p x hx
        hvol hlim) hlim
  have he : singularLocus n X = singularStratum (n - 4) X := by
    apply le_antisymm
    · intro x hx
      exact not_not.mp (fun h => hx (H x h).2)
    · intro x hs hr
      obtain ⟨T, dT, cT, t, ht⟩ := exists_proper_tangent_of_riemannian_limit M g hg o
        (q := 1) zero_le_one (fun i => by simpa using hl i) p x hlim
      obtain ⟨e⟩ := hr T t ht
      let f : Euc n ≃ᵢ Euc (n - 4 + 1 + 3) := by
        rw [show n - 4 + 1 + 3 = n by omega]
        exact IsometryEquiv.refl _
      let Q := SplitCone.isometryEquivEuclideanOfRound (n - 4 + 1) 3
        (IsometryEquiv.refl (AngularSphere (Euc 3)))
      exact hs ⟨T, dT, t, ht, AngularSphere (Euc 3), inferInstance, inferInstance,
        ⟨(e.trans f).trans Q.symm⟩⟩
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    exact dimH_singularStratum_limit_le (by omega) hv _ M g hg o hl hvol p hlim
  · rwa [he]

end DifferentialGeometry

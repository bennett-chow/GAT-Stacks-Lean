import RicciFlow.CheegerNaber2015.CodimensionTwo.SplitLimit.EuclideanTangents

/-! A non-Euclidean proper tangent forces collapse of the original center radii. -/
noncomputable section
open Manifold Metric Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Riemannian
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The full center-radius sequence tends to zero if even one proper tangent of
the pointed limit fails to be Euclidean. No isolation or link classification is used. -/
theorem tendsto_ellipticHarmonicRadius_zero_of_nonEuclidean_tangent {n : ℕ}
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p : ∀ i, M i)
    {X : Type*} [PseudoMetricSpace X] (x : X) {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (y : Y) (ht : IsTangentCone x y) (hbad : ¬ Nonempty (Y ≃ᵢ Euc n)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p x →
      Tendsto (fun i => ellipticHarmonicRadius (g i) (1 / 2) 2 (p i)) atTop (𝓝 0) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim
  apply ENNReal.tendsto_nhds_zero.mpr
  intro c hc
  obtain ⟨r, _, hr, hrc⟩ := ENNReal.lt_iff_exists_real_btwn.mp hc
  have hr' := ENNReal.ofReal_pos.mp hr
  by_contra h
  have hf := (not_eventually.mp h).mono (fun i hi =>
    hasEllipticChart_of_lt_radius hr' (hrc.trans (lt_of_not_ge hi)))
  obtain ⟨e, _⟩ := exists_based_euclidean_tangent_of_frequently_harmonic_charts
    M g p hr' hf x y ht hlim
  exact hbad ⟨e⟩

end DifferentialGeometry.HarmonicRadius

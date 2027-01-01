import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldNecks.OriginalChains
import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldNecks.MarkedChart

/-! Single-model original neck charts on annuli filling a punctured limit neighborhood. -/
noncomputable section
open Set Filter Metric Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle HarmonicRadius
  Integral.Measure Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers VolumeScales
local notation "V" => Coordinates 4
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩

/-- On increasingly long inward annuli, a single fixed spherical quotient supplies actual
original smooth charts with uniform Cartesian first-jet and relative radius estimates.
The outer scale stays fixed while the inner boundary decreases to zero. -/
theorem exists_inward_quotient_charts_on_original_subsequence {v : ℝ} (hv : 0 < v) :
    ∃ models : Finset (RoundSphereQuotient.{0, 0} V 3),
    ∀ (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
      [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
      [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
      [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
      (_hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i),
      (∀ i x, Real.sqrt (normSq0S (g i) x 2 (metricRicciAt (g i) x)) ≤ 3) →
      letI : ∀ i, MeasurableSpace (M i) := fun _ => borel _
      letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      (∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) _ (g i)
        (riemannianBallOf (g i) (o i) 1)) →
      ∀ ε > (0:ℝ), ∀ A : ℕ, ∃ α ≥ A, ∃ Q ∈ models,
        ∃ σ N : ℕ → ℕ, StrictMono σ ∧ StrictMono N ∧ ∀ i, ∃ P,
          IsInwardQuotientChart (g (σ i)) (o (σ i)) Q
            (dyadicRadius (α + N i)) (dyadicRadius α) ε P := by
  obtain ⟨models,H⟩ := exists_original_inward_shell_chains hv
  refine ⟨models,?_⟩
  intro M _ _ _ _ _ _ _ g hg o hRic
  let : ∀ i, MeasurableSpace (M i) := fun _ => borel _
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol ε hε A
  obtain ⟨φ,hφ,hchain⟩ := H M g hg o hRic hvol
  obtain ⟨γ,hγ,hchart⟩ := exists_inward_quotient_chart_of_marked_shells models hε
  obtain ⟨α,hα,hwindow⟩ := hchain γ hγ A
  have hreal (N : ℕ) : ∀ᶠ k in atTop, ∃ Q ∈ models, ∃ P,
      IsInwardQuotientChart (g (φ k)) (o (φ k)) Q (dyadicRadius (α + N)) (dyadicRadius α) ε P := by
    filter_upwards [hwindow N] with k hk
    choose Q hQ e he using hk
    exact ⟨Q 0,hQ 0,hchart _ (g _) (o _) α N Q e hQ he⟩
  obtain ⟨ψ,hψ,hall⟩ := extraction_forall_of_eventually hreal
  obtain ⟨Q,hQ,hfreq⟩ := models.frequently_exists.mp
    (Eventually.of_forall (f := atTop) hall).frequently
  obtain ⟨ζ,hζ,hP⟩ := extraction_of_frequently_atTop hfreq
  exact ⟨α,hα,Q,hQ,φ ∘ ψ ∘ ζ,ζ,hφ.comp (hψ.comp hζ),hζ,hP⟩

end DifferentialGeometry.FourManifold

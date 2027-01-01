import RicciFlow.CheegerNaber2015.CodimensionTwo.SplitLimit.RadiusCollapse
import RicciFlow.CheegerNaber2015.CodimensionTwo.Apex.GoodWitnesses

/-! Slicing a general product limit with a non-Euclidean tangent, without a link hypothesis. -/
noncomputable section
open Manifold Metric Filter WithLp
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u v

/-- In a product limit, radius collapse at the chosen basepoint propagates to a
genuine good fiber witness near that point. This assertion uses neither the dimension
nor the regularity of the transverse factor. -/
theorem exists_shrinking_good_fibers_of_product_radius_collapse
    {n : ℕ} (hn : 2 ≤ n) (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i)
    {Y : Type v} [PseudoMetricSpace Y] (y : Y)
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ) * κ i))
    (hp : Tendsto (fun i => ellipticHarmonicRadius (g i) (1 / 2) 2 (p i)) atTop (𝓝 0)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p (toLp 2 ((0 : Euc (n - 2)), y)) →
    ∀ (τ ε : ℕ → ℝ), (∀ j, 0 < τ j) → (∀ j, τ j ≤ 1) → Tendsto τ atTop (𝓝 0) →
      (∀ j, 0 < ε j) → ∃ (φ ψ : ℕ → ℕ), StrictMono φ ∧ StrictMono ψ ∧
        ∃ D : ∀ j, NearCenterGoodFiber (g (φ j)) (p (φ j)) (τ (ψ j)) (ε (ψ j)),
          ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝 0) ∧ ∀ j,
            ellipticHarmonicRadius (g (φ j)) (1 / 2) 2 (D j).witness = ENNReal.ofReal (h j) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim τ ε hτ hτ1 hτ0 hε
  obtain ⟨φ, hφ, ⟨D⟩⟩ := exists_subseq_nearCenterGoodFiber_of_tendstoPointedGromovHausdorff_product
    hn M g hg p y hκ hRic hlim τ ε hτ hτ1 hε
  let f (j : ℕ) := ellipticHarmonicRadius (g (φ j)) (1 / 2) 2 (D j).witness
  have hzero : Tendsto f atTop (𝓝 0) := tendsto_ellipticHarmonicRadius_zero_on_near_points
    (fun j => M (φ j)) (fun j => g (φ j)) (fun j => p (φ j)) hτ0 (fun j => (D j).witness)
    (fun j => (D j).near) (hp.comp hφ.tendsto_atTop)
  obtain ⟨ψ, hψ, hh⟩ := extraction_forall_of_eventually (fun _ : ℕ =>
    (ENNReal.tendsto_nhds_zero.mp hzero) 1 zero_lt_one)
  refine ⟨φ ∘ ψ, ψ, hφ.comp hψ, hψ, fun j => D (ψ j), fun j => (f (ψ j)).toReal, ?_,
    fun j => (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hh j))).symm⟩
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hzero.comp hψ.tendsto_atTop)

end DifferentialGeometry

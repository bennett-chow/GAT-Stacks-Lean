import RicciFlow.CheegerNaber2015.CodimensionTwo.Apex.RadiusCollapse
import RicciFlow.CheegerNaber2015.CodimensionTwo.Selection.PointedSequence

/-! The original circle-cone sequence carries regular good slices with shrinking witness radii. -/

noncomputable section
open Manifold Set Metric Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers HarmonicRadius
universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)

/-- The near-center good slice and the finite witness radii tending to zero
are obtained directly from the original cone convergence and Ricci bounds. -/
theorem exists_shrinking_radius_good_fibers_of_circle_cone
    {n : ℕ} (hn : 2 ≤ n) {β : ℝ} [Fact (0 < β)] (hβ : β < 2 * Real.pi)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ) * κ i)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ =>
      Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p (SplitCone.vertex : SplitCone (n - 2) (AddCircle β)) →
    ∀ (τ ε : ℕ → ℝ), (∀ j, 0 < τ j) → (∀ j, τ j ≤ 1) → Tendsto τ atTop (𝓝 0) →
      (∀ j, 0 < ε j) → ∃ (φ : ℕ → ℕ) (N : ℕ), StrictMono φ ∧
        ∃ D : ∀ j, NearCenterGoodFiber (g (φ j)) (p (φ j)) (τ (j + N)) (ε (j + N)),
          ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝 0) ∧ ∀ j, 0 ≤ h j ∧
            ellipticHarmonicRadius (g (φ j)) (1 / 2) 2 (D j).witness = ENNReal.ofReal (h j) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ =>
    Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim τ ε hτ hτ1 hτ0 hε
  obtain ⟨φ, hφ, ⟨D⟩⟩ := exists_subseq_nearCenterGoodFiber_of_tendstoPointedGromovHausdorff_product
    hn M g hg p EuclideanCone.vertex hκ hRic hlim τ ε hτ hτ1 hε
  have hp := tendsto_ellipticHarmonicRadius_zero_of_short_link M g p (0 : AddCircle β)
    (show β / 2 < Real.pi by linarith) (fun b => by
      rw [dist_zero_left]
      simpa only [abs_of_pos (Fact.out : 0 < β)] using
        (AddCircle.norm_le_half_period β (Fact.out : 0 < β).ne' (x := b))) hlim
  let f := fun j => ellipticHarmonicRadius (g (φ j)) (1 / 2) 2 (D j).witness
  have hzero : Tendsto f atTop (𝓝 0) := tendsto_ellipticHarmonicRadius_zero_on_near_points
    (fun j => M (φ j)) (fun j => g (φ j)) (fun j => p (φ j)) hτ0
    (fun j => (D j).witness) (fun j => (D j).near) (hp.comp hφ.tendsto_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hzero) 1 zero_lt_one)
  have hshift : StrictMono (fun j : ℕ => j + N) := fun _ _ h => Nat.add_lt_add_right h N
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hzero.comp hshift.tendsto_atTop)
  refine ⟨fun j => φ (j + N), N, hφ.comp hshift, fun j => D (j + N),
    fun j => (f (j + N)).toReal, ?_, fun j => ⟨ENNReal.toReal_nonneg, ?_⟩⟩
  · simpa only [Function.comp_def, ENNReal.toReal_zero] using hreal
  · exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hN _ (by omega)))).symm

end DifferentialGeometry

import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicCoordinates.ChartExistence
import RicciFlow.CheegerNaber2015.CodimensionTwo.Apex.GoodWitnesses
import RicciFlow.CheegerNaber2015.AlmostSplitting.NearCenterBlowup
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarProductDistortion

/-! The normalized blowup and convergence of the exact original slices in Section 5. -/

noncomputable section
open Manifold Set Metric Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- Pointed convergence to the circle cone of angle below 2π produces interior
positive normalized centers, a pointed product blowup, and convergence of the
exact original unit-ball slices to its transverse factor. The original manifolds
satisfy just completeness and vanishing lower Ricci deficit. -/
theorem exists_normalized_exact_slice_blowup_of_circle_cone
    {n : ℕ} (hn : 2 ≤ n) {β : ℝ} [Fact (0 < β)] (hβ : β < 2 * Real.pi)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ) * κ i)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p (SplitCone.vertex : SplitCone (n - 2) (AddCircle β)) →
    ∀ (τ ε : ℕ → ℝ), (∀ j, 0 < τ j) → (∀ j, τ j ≤ 1 / 4) → Tendsto τ atTop (𝓝 0) →
      (∀ j, 0 < ε j) → Tendsto ε atTop (𝓝 0) → ∃ (φ : ℕ → ℕ) (N : ℕ), StrictMono φ ∧
      ∃ (D : ∀ j, NearCenterGoodFiber (g (φ j)) (p (φ j)) (τ (j + N)) (ε (j + N)))
        (h t : ℕ → ℝ) (x : ∀ j, M (φ j)) (ht : ∀ j, 0 < t j)
        (hx : ∀ j, x j ∈ riemannianBallOf (g (φ j)) (p (φ j)) (1 / 2))
        (hxs : ∀ j, euclideanTuple (D j).tuple (x j) = (D j).value),
        Tendsto h atTop (𝓝 0) ∧ Tendsto t atTop (𝓝 0) ∧ (∀ j, t j ≤ h j) ∧
        (∀ j, ellipticHarmonicRadius (g (φ j)) (1 / 2) 2 (D j).witness =
          ENNReal.ofReal (h j)) ∧
        (∀ j, IsNormalizedFiberCenter (fun G => ellipticHarmonicRadius G (1 / 2) 2)
          (g (φ j)) (euclideanTuple (D j).tuple) (D j).value (x j) (t j) (h j) (ht j)) ∧
        HasExactSliceProductBlowup (fun j => M (φ j)) (fun j => g (φ j)) (fun j => p (φ j)) x
          (fun j => (D j).tuple) (fun j => (D j).value) t ht
          (fun j => riemannianBallOf_mono _ _ (by norm_num) (hx j)) hxs := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim τ ε hτ hτ1 hτ0 hε hε0
  obtain ⟨φ, N, hφ, D, h, hh, hw⟩ := exists_shrinking_radius_good_fibers_of_circle_cone
    hn hβ M g hg p hκ hRic hlim τ ε hτ (fun j => (hτ1 j).trans (by norm_num)) hτ0 hε
  have hshift : StrictMono (fun j : ℕ => j + N) := fun _ _ h => Nat.add_lt_add_right h N
  have hRic1 : ∀ᶠ j in atTop, RicciBoundedBelow (g (φ j)) (-((n - 1 : ℕ) : ℝ)) := by
    filter_upwards [(hκ.comp hφ.tendsto_atTop).eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
      with j hj
    simpa only [mul_one] using RicciBoundedBelow.mono_deficit hj.le (hRic (φ j))
  have hpos (i : ℕ) (z : M i) : 0 < ellipticHarmonicRadius (g i) (1 / 2) 2 z := by
    apply ellipticHarmonicRadius_pos_of_ricciBoundedBelow hn (g i) (hg i) z
      (Real.sqrt_nonneg |κ i|)
    rw [Real.sq_sqrt (abs_nonneg _)]
    exact RicciBoundedBelow.mono_deficit (le_abs_self _) (hRic i)
  obtain ⟨x, t, ht, hx, hxs, hth, ht0, hc, hb⟩ :=
    exists_exact_slice_product_blowup_from_nearCenter_witnesses hn (fun j => M (φ j))
      (fun j => g (φ j)) (fun j => hg (φ j)) (fun j => p (φ j)) hRic1
      (fun j => hτ1 (j + N)) (hε0.comp hshift.tendsto_atTop) D hh (fun j => (hw j).2)
      (fun j z _ _ => hpos (φ j) z)
  exact ⟨φ, N, hφ, D, h, t, x, ht, hx, hxs, hh, ht0, hth, fun j => (hw j).2, hc, hb⟩

end DifferentialGeometry

import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarProductDistortion
import RicciFlow.CheegerNaber2015.CodimensionTwo.Selection.NormalizedCenter
import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicCoordinates.ChartExistence

/-! Unrestricted harmonic radius point picking at a moving source witness. -/
noncomputable section
open Manifold Set Metric Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Starting with shrinking harmonic radii, pick nearby centers where the rescaled radius
is exactly one and all points of each bounded rescaled ball have radius-1/2 charts.
No fiber or function is involved in this secondary point picking. -/
theorem exists_normalized_centers_with_uniform_chart_radii {n : ℕ} (hn : 2 ≤ n)
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (q : ∀ i, M i) {κ : ℕ → ℝ}
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ) * κ i))
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hw : ∀ i, ellipticHarmonicRadius (g i) (1 / 2) 2 (q i) = ENNReal.ofReal (h i)) :
    ∃ (x : ∀ i, M i) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i),
      (∀ i, x i ∈ riemannianBallOf (g i) (q i) (1 / 2)) ∧ (∀ i, t i ≤ h i) ∧
      Tendsto t atTop (𝓝 0) ∧
      let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
      (∀ i, ellipticHarmonicRadius (g' i) (1 / 2) 2 (x i) = 1) ∧
      ∀ R : ℝ, ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g' i) (x i) R,
        HasEllipticChart (g' i) (1 / 2) 2 y (1 / 2) := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  have hpos (i : ℕ) (z : M i) : 0 < ellipticHarmonicRadius (g i) (1 / 2) 2 z := by
    apply ellipticHarmonicRadius_pos_of_ricciBoundedBelow hn (g i) (hg i) z (Real.sqrt_nonneg |κ i|)
    rw [Real.sq_sqrt (abs_nonneg _)]
    exact RicciBoundedBelow.mono_deficit (le_abs_self _) (hRic i)
  let u (i : ℕ) (_ : M i) : Unit := ()
  choose x hx _ t ht hth hc using fun i =>
    exists_normalized_ellipticHarmonicRadius_fiber_center (g i) (hg i) (q i) (u i) ()
      continuousOn_const (fun z _ _ => hpos i z)
      (w := q i) (by change riemannianEDistOf _ _ _ < _; rw [riemannianEDistOf_self]; norm_num)
      rfl (hw i)
  have ht0 := squeeze_zero (fun i => (ht i).le) hth hh
  refine ⟨x, t, ht, hx, hth, ht0, fun i => (hc i).2.1, ?_⟩
  intro R
  let S := max 1 R
  have hS : 0 < S := zero_lt_one.trans_le (le_max_left ..)
  have hsmall : Tendsto (fun i => 4 * h i * S) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hh.const_mul 4).mul_const S
  filter_upwards [hsmall.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with i hi
  intro y hy
  have hy' := riemannianBallOf_mono _ _ (le_max_right 1 R) hy
  have hl := (hc i).2.2 S hS (by linarith) y hy' rfl
  exact hasEllipticChart_of_lt_radius (by norm_num : 0 < (1 / 2 : ℝ))
    (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr
      (by linarith : 1 / 2 < 1 - 4 * h i * S)) hl)

end DifferentialGeometry

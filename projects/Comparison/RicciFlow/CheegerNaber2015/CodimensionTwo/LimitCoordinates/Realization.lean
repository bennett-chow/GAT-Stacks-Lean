import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.OpenBall
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.ChartLimit

/-! A genuine open metric chart for the limiting weak Ricci-flat harmonic coefficients. -/
noncomputable section
open Manifold Metric Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Curvature
  Tensor0SBundle Tensor.Coordinates

/-- An actual ambient metric ball is an open parameter neighborhood whose distances are
the intrinsic C¹-path distances of the stated coefficient field on the common larger disk. -/
structure MetricCoefficientChart {n : ℕ} {r s : ℝ} {Y : Type*} [MetricSpace Y]
    (G : C(coordinateBall n r, MetricCoefficients n)) (hsr : s ≤ r) (p : Y) (ρ : ℝ) where
  source : Opens (Coordinates n)
  source_subset : (source : Set (Coordinates n)) ⊆ ball 0 s
  zero_mem : (0 : Coordinates n) ∈ source
  chart : source ≃ₜ ball p ρ
  center : (chart ⟨0, zero_mem⟩ : Y) = p
  distance : ∀ z w : source, edist (chart z : Y) (chart w : Y) =
    coefficientEDist G hsr ⟨z, source_subset z.property⟩ ⟨w, source_subset w.property⟩

variable {n : ℕ} {r m L : ℝ} {M : ℕ → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)] {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
  {o : ∀ i, M i} {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}
  {h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)} {σ : ℕ → ℕ}
  {G : C(coordinateBall n r, MetricCoefficients n)}

/-- The chosen limiting metric gives open coordinates on an explicit ambient metric ball. -/
theorem IsSobolevChartLimit.exists_metricCoefficientChart (hG : IsSobolevChartLimit h σ G)
    {s a : ℝ} (ha : 0 < a) (has : a < s) (hsr : s < r) (hmargin : L * a < s * m / 3)
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (p : Y) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M o p → Nonempty (MetricCoefficientChart G hsr.le p (a * m)) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim
  obtain ⟨F, hb, hemb, _, hd, hcov⟩ := hG.exists_ambient_parameterization ha has hsr hmargin p hlim
  have hm := (h 0).ellipticity.lower_pos
  let V : Opens Y := ⟨ball p (a * m), isOpen_ball⟩
  let z₀ : closedBall (0 : Coordinates n) a := ⟨0, mem_closedBall_self ha.le⟩
  have hin (z : closedBall (0 : Coordinates n) a) (hz : F z ∈ V) : z.val ∈ ball 0 a := by
    have hl := edist_le_inv_mul_coefficientEDist hsr.le G hm (fun q v => (hG.elliptic q v).1)
      (innerParameter has z) (innerParameter has z₀)
    rw [← hd, show F z₀ = p from hb] at hl
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top _ _)) hl
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hm.le), ← dist_edist,
      ← dist_edist, inv_mul_eq_div] at he
    change dist z.val 0 < a
    exact he.trans_lt ((div_lt_iff₀ hm).mpr hz)
  obtain ⟨U, hU, h0, J, hJ, hF⟩ := exists_open_parameter_homeomorph
    (0 : Coordinates n) ha F hemb V hcov p (mem_ball_self (mul_pos ha hm)) hb hin
  refine ⟨⟨U, hU.trans (ball_subset_ball has.le), h0, J, congrArg Subtype.val hJ, ?_⟩⟩
  intro z w
  rw [hF, hF]
  exact hd _ _

/-- Vanishing Ricci bounds in the original smooth charts yield one and the same weakly Ricci-flat
limit form, strong Sobolev subsequence and genuine metric chart of the proper pointed limit. -/
theorem exists_weaklyRicciFlat_holder_metricCoefficientChart
    [NeZero (Module.finrank ℝ (Coordinates n))]
    (hr : r ≤ 1) (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hR : ∀ i (z : coordinateBall n r),
      Real.sqrt (normSq0S (g i) (φ i z) 2 (metricRicciAt (g i) (φ i z))) ≤ e i)
    {s a : ℝ} (ha : 0 < a) (has : a < s) (hsr : s < r) (hmargin : L * a < s * m / 3)
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (p : Y) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M o p →
      ∃ (σ : ℕ → ℕ) (G : C(coordinateBall n r, MetricCoefficients n)),
        IsHolderChartLimit h σ G ∧ IsWeaklyRicciFlat G ∧
        Nonempty (MetricCoefficientChart G hsr.le p (a * m)) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim
  obtain ⟨σ, G, hG, hRic⟩ := exists_weaklyRicciFlat_holder_chartLimit hr h he hR
  exact ⟨σ, G, hG, hRic,
    hG.toIsSobolevChartLimit.exists_metricCoefficientChart ha has hsr hmargin p hlim⟩

end DifferentialGeometry.HarmonicRadius

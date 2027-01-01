import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanRegularity.Shrinking

/-! Finite Euclidean approximation and the compactness alternative for harmonic coordinates. -/
noncomputable section
open Manifold Metric Filter Set
open scoped ContDiff Manifold Topology ENNReal
namespace Metric

/-- A based map on the source open ball, with additive distance error and coverage
of the target ball after removing the usual boundary buffer. -/
def HasOpenBallApproximation {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (p : X) (q : Y) (R ε : ℝ) : Prop :=
  ∃ F : ball p R → Y, (∀ x, x.val = p → F x = q) ∧
    (∀ x y, |dist (F x) (F y) - dist x y| ≤ ε) ∧
    ∀ z ∈ ball q (R - ε), ∃ x, dist (F x) z ≤ ε

/-- Pointed convergence gives the finite hypothesis at any prescribed radius and accuracy. -/
theorem TendstoPointedGromovHausdorff.eventually_hasOpenBallApproximation
    {M : ℕ → Type*} [∀ i, PseudoMetricSpace (M i)] {p : ∀ i, M i}
    {Y : Type*} [PseudoMetricSpace Y] {q : Y} (h : TendstoPointedGromovHausdorff M p q)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ i in atTop, HasOpenBallApproximation (p i) q R ε := by
  filter_upwards [h R hR ε hε] with i ⟨F, hb, hd, hden⟩
  exact ⟨F, fun x hx => (congrArg F (Subtype.ext hx)).trans hb, hd, hden⟩

end Metric

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Curvature Tensor0SBundle HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- The finite Euclidean-target harmonic-chart implication for fixed scales.
The observation radius, Ricci and approximation tolerance, and positive chart
radius are independent parameters. -/
def EuclideanHarmonicChartCriterion (n : ℕ) (R ε r : ℝ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (_ : RiemannianMetricComplete g) (p : M),
    (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ ε) →
    letI := Manifold.metrizableSpace (𝓡 n) M
    letI := g.toPseudoMetricSpace
    HasOpenBallApproximation p (0 : Euc n) R ε → HasEllipticChart g (1 / 2) 2 p r

/-- Failure of every finite Euclidean chart criterion provides homotheties of
actual smooth counterexamples with center radius one, Euclidean pointed limit
and uniform harmonic charts on every fixed observation ball. -/
theorem exists_normalized_sequence_of_not_euclideanHarmonicChartCriterion
    {n : ℕ} (hn : 2 ≤ n) (h : ∀ R > 0, ∀ ε > 0, ε ≤ 1 →
      ¬ EuclideanHarmonicChartCriterion.{u} n R ε ε) :
    ∃ (M : ℕ → Type u) (_ : ∀ i, TopologicalSpace (M i)) (_ : ∀ i, ChartedSpace (Euc n) (M i))
      (_ : ∀ i, IsManifold (𝓡 n) ∞ (M i)) (_ : ∀ i, T2Space (M i))
      (_ : ∀ i, T2Space (TangentBundle (𝓡 n) (M i))) (_ : ∀ i, SigmaCompactSpace (M i))
      (_ : ∀ i, ConnectedSpace (M i)) (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
      (p : ∀ i, M i), IsEuclideanUnitHarmonicRadiusLimit g p ∧
        ∀ B, HasUniformEllipticHarmonicChartsOnBall g p B := by
  classical
  let R (i : ℕ) := (i : ℝ) + 1
  let ε (i : ℕ) := 1 / R i
  have hR (i : ℕ) : 0 < R i := by dsimp [R]; positivity
  have hε (i : ℕ) : 0 < ε i := one_div_pos.mpr (hR i)
  have hε1 (i : ℕ) : ε i ≤ 1 := by
    dsimp [ε, R]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have bad (i : ℕ) := h (R i) (hR i) (ε i) (hε i) (hε1 i)
  unfold EuclideanHarmonicChartCriterion at bad
  simp only [not_forall] at bad
  choose M top charts smooth sep sepT sig con g hg p hRic happ hnot using bad
  let : ∀ i, TopologicalSpace (M i) := top
  let : ∀ i, ChartedSpace (Euc n) (M i) := charts
  let : ∀ i, IsManifold (𝓡 n) ∞ (M i) := smooth
  let : ∀ i, T2Space (M i) := sep
  let : ∀ i, T2Space (TangentBundle (𝓡 n) (M i)) := sepT
  let : ∀ i, SigmaCompactSpace (M i) := sig
  let : ∀ i, ConnectedSpace (M i) := con
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  choose F hbase hdist hdense using happ
  have hlim := tendstoPointedGromovHausdorff_of_expanding_approximations M p (0 : Euc n)
    R ε hR (tendsto_atTop_mono (fun i => by dsimp [R]; linarith) tendsto_natCast_atTop_atTop)
    hε0 F (fun i => hbase i _ rfl) hdist hdense
  let t (i : ℕ) := ellipticHarmonicRadius (g i) (1 / 2) 2 (p i)
  have ht (i : ℕ) : t i ≤ ENNReal.ofReal (ε i) :=
    le_of_not_gt fun H => hnot i (hasEllipticChart_of_lt_radius (hε i) H)
  have ht0 : Tendsto (fun i => (t i).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun i => by
      simpa only [ENNReal.toReal_ofReal (hε i).le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht i)) hε0
  obtain ⟨ψ, x, a, ha, _, _, H, Hreg⟩ := exists_regular_bubble_of_shrinking_radii_at_euclidean_limit
    hn M g hg p hε0 hRic ht0 (fun i =>
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht i))).symm) hlim
  exact ⟨fun i => M (ψ i), fun i => top _, fun i => charts _, fun i => smooth _,
    fun i => sep _, fun i => sepT _, fun i => sig _, fun i => con _,
    fun i => scaleMetric ((a i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ha i))) (g (ψ i)), x, H, Hreg⟩

end DifferentialGeometry

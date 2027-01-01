import RicciFlow.CheegerNaber2015.CodimensionTwo.Noncollapse
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! Quantitative noncollapse at a basepoint a bounded distance away. -/
noncomputable section
open Manifold Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Bishop–Gromov transports a unit-ball lower bound over any fixed finite distance D. -/
theorem exists_lower_unit_volume_at_bounded_distance {n : ℕ} (hn : 0 < n) {D v : ℝ}
    (hD : 0 ≤ D) (hv : 0 < v) :
    ∃ v' : ℝ, 0 < v' ∧ ∀ {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc n) X]
      [IsManifold (𝓡 n) ∞ X] [T2Space X] [T2Space (TangentBundle (𝓡 n) X)]
      [SigmaCompactSpace X] [ConnectedSpace X] (g : SmoothRiemannianMetric (𝓡 n) X)
      (_ : RiemannianMetricComplete g) (p x : X),
      letI := Manifold.metrizableSpace (𝓡 n) X
      letI := g.toPseudoMetricSpace
      letI : MeasurableSpace X := borel X
      letI : BorelSpace X := ⟨rfl⟩
      dist x p ≤ D → RicciBoundedBelow g (-((n-1 : ℕ) : ℝ)) →
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) X g (riemannianBallOf g p 1) →
        ENNReal.ofReal v' ≤ riemannianVolumeMeasure (𝓡 n) X g (riemannianBallOf g x 1) := by
  let R := D+1
  have hR : 1 ≤ R := by dsimp [R]; linarith
  let C := Real.exp (-(1 * ((n-1 : ℕ) : ℝ) * R)) * (1 / (2*R)) ^ n
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C*v, mul_pos hC hv, ?_⟩
  intro X _ _ _ _ _ _ _ g hg p x
  let := Manifold.metrizableSpace (𝓡 n) X
  let := g.toPseudoMetricSpace
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  intro hx hRic hvol
  have hsub : riemannianBallOf g p 1 ⊆ riemannianBallOf g x R := by
    intro y hy
    change edist p y < ENNReal.ofReal 1 at hy
    change edist x y < ENNReal.ofReal R
    rw [edist_lt_ofReal] at hy ⊢
    exact (dist_triangle x p y).trans_lt (add_lt_add_of_le_of_lt hx hy)
  have hh := riemannianBallOf_volume_ratio_ge_of_ricci_lower g hg x
    (by norm_num : (0:ℝ) ≤ 1) zero_lt_one hR (fun y _ w => by simpa using hRic y w)
  have hcap : ENNReal.ofReal C * riemannianVolumeMeasure (𝓡 n) X g (riemannianBallOf g x R) ≤
      riemannianVolumeMeasure (𝓡 n) X g (riemannianBallOf g x 1) := by
    simpa only [finrank_euclideanSpace_fin] using hh
  rw [ENNReal.ofReal_mul hC.le]
  exact (mul_le_mul' le_rfl (hvol.trans (measure_mono hsub))).trans hcap

end DifferentialGeometry

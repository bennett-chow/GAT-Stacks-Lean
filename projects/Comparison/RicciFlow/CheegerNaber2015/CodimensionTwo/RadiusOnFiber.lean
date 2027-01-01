import RicciFlow.CheegerNaber2015.CodimensionTwo.FiberMinimum
import RicciFlow.CheegerNaber2015.CodimensionTwo.Splitting

/-! Harmonic-radius normalization on bounded portions of the actual rescaled fiber. -/

noncomputable section
open Manifold Set Matrix
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry
open Geometry.Riemannian

local notation "Euc" n => EuclideanSpace ℝ (Fin n)

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- After scaling an interior finite positive minimum t to one, every point
of the same zero fiber in a rescaled ball of radius R has harmonic radius
at least one whenever its original ball lies inside the observation ball. -/
theorem harmonicRadius_bounds_on_rescaled_fiber
    (g : SmoothRiemannianMetric (𝓡 n) M) (u : Fin k → M → ℝ) (p x : M) (s : Euc k)
    {t ρ R : ℝ} (ht : 0 < t) (hρ : 0 ≤ ρ) (hR : 0 < R)
    (hx : x ∈ riemannianBallOf g p ρ) (hxscale : harmonicRadius g x = ENNReal.ofReal t)
    (hmin : IsMinOn (harmonicRadius g) (riemannianBallOf g p 1 ∩ (euclideanTuple u) ⁻¹' {s}) x)
    (hroom : ρ + t * R ≤ 1) {A : Matrix (Fin k) (Fin k) ℝ} (hA : IsUnit A) :
    let g' := scaleMetric (t⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr ht)) g
    harmonicRadius g' x = 1 ∧ ∀ y ∈ riemannianBallOf g' x R,
      (∀ a, normalizedFiberTuple u s t A a y = 0) → 1 ≤ harmonicRadius g' y := by
  intro g'
  have hfac : ENNReal.ofReal t⁻¹ * ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one]
  have hx1 : harmonicRadius g' x = 1 := by
    rw [show g' = _ from rfl, harmonicRadius_scaleMetric g _ (inv_pos.mpr ht), hxscale, hfac]
  refine ⟨hx1, fun y hy hzero => ?_⟩
  have hball : riemannianBallOf g' x R = riemannianBallOf g x (t * R) := by
    have he := riemannianBallOf_scaleMetric (t⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr ht)) g x (t * R)
    rwa [Real.sqrt_sq (inv_nonneg.mpr ht.le), inv_mul_cancel_left₀ ht.ne'] at he
  have hyold : y ∈ riemannianBallOf g p 1 := by
    rw [hball] at hy
    change riemannianEDistOf g p y < ENNReal.ofReal 1
    exact (riemannianEDistOf_triangle g p x y).trans_lt
      (((ENNReal.add_lt_add (show riemannianEDistOf g p x < ENNReal.ofReal ρ from hx)
        (show riemannianEDistOf g x y < ENNReal.ofReal (t * R) from hy))).trans_le (by
          rw [← ENNReal.ofReal_add hρ (mul_nonneg ht.le hR.le)]
          exact ENNReal.ofReal_le_ofReal hroom))
  have hyf := (normalizedFiberTuple_zero_iff u s ht hA y).mp hzero
  have hxy := hmin (show y ∈ riemannianBallOf g p 1 ∩ (euclideanTuple u) ⁻¹' {s} from ⟨hyold, hyf⟩)
  rw [← hx1, show g' = _ from rfl, harmonicRadius_scaleMetric g _ (inv_pos.mpr ht),
    harmonicRadius_scaleMetric g _ (inv_pos.mpr ht)]
  exact mul_le_mul' le_rfl hxy

end DifferentialGeometry

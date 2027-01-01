import RicciFlow.CheegerNaber2015.CodimensionTwo.Selection.FiberPointPicking
import RicciFlow.CheegerNaber2015.HarmonicRadius.IntrinsicScale
import DifferentialGeometry.Geometry.Measure.BallComparison

/-! Normalized moving fiber centers for the printed and uniformly elliptic harmonic radii. -/

noncomputable section
open Manifold Set
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry
open Geometry.Riemannian HarmonicRadius
local notation "Euc" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
  [SigmaCompactSpace M] [ConnectedSpace M] [NeZero (Module.finrank ℝ (Euc n))]

/-- The finite-scale center and the exact lower bound on every expanding zero-fiber ball. -/
def IsNormalizedFiberCenter (radius : SmoothRiemannianMetric (𝓡 n) M → M → ℝ≥0∞)
    (g : SmoothRiemannianMetric (𝓡 n) M) {F : Type*} (u : M → F) (s : F)
    (x : M) (t h : ℝ) (ht : 0 < t) : Prop :=
  let g' := scaleMetric (t⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr ht)) g
  radius g x = ENNReal.ofReal t ∧ radius g' x = 1 ∧
    ∀ R : ℝ, 0 < R → 4 * h * R ≤ 1 → ∀ y ∈ riemannianBallOf g' x R, u y = s →
      ENNReal.ofReal (1 - 4 * h * R) ≤ radius g' y

private theorem exists_normalized_center_of_scale_law
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M)
    {F : Type*} [TopologicalSpace F] [T1Space F] (u : M → F) (s : F)
    (hu : ContinuousOn u (riemannianBallOf g p 2))
    (rad : SmoothRiemannianMetric (𝓡 n) M → M → ℝ≥0∞)
    (hcont : LowerSemicontinuous (rad g))
    (hscale : ∀ (a : ℝ) (ha : 0 < a) (z : M),
      rad (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g) z = ENNReal.ofReal a * rad g z)
    (hpos : ∀ z ∈ riemannianBallOf g p 1, u z = s → 0 < rad g z)
    {w : M} (hw : w ∈ riemannianBallOf g p (1 / 4)) (hws : u w = s) {h : ℝ}
    (hfw : rad g w = ENNReal.ofReal h) :
    ∃ x ∈ riemannianBallOf g p (1 / 2), u x = s ∧ ∃ (t : ℝ) (ht : 0 < t),
      t ≤ h ∧ IsNormalizedFiberCenter rad g u s x t h ht := by
  obtain ⟨x, hx, hxs, t, ht, hth, hf, hbound⟩ :=
    exists_interior_radius_on_expanding_fiber_balls g hg p u s hu (rad g) hcont hpos hw hws hfw
  refine ⟨x, hx, hxs, t, ht, hth, hf, ?_, ?_⟩
  · rw [hscale _ (inv_pos.mpr ht), hf, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),
      inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one]
  · intro R hR hcap y hy hys
    have he := riemannianBallOf_scaleMetric (t⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr ht)) g x (t * R)
    rw [Real.sqrt_sq (inv_nonneg.mpr ht.le), inv_mul_cancel_left₀ ht.ne'] at he
    rw [he] at hy
    rw [hscale _ (inv_pos.mpr ht)]
    calc
      _ = ENNReal.ofReal t⁻¹ * ENNReal.ofReal (t * (1 - 4 * h * R)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), inv_mul_cancel_left₀ ht.ne']
      _ ≤ _ := mul_le_mul' le_rfl (hbound R hR hcap y hy hys)

/-- The rescaled center has harmonic radius one. On fixed-radius exact fiber
balls the lower bound tends to one as the original witness radius h tends to zero. -/
theorem exists_normalized_harmonicRadius_fiber_center
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M)
    {F : Type*} [TopologicalSpace F] [T1Space F] (u : M → F) (s : F)
    (hu : ContinuousOn u (riemannianBallOf g p 2))
    (hpos : ∀ z ∈ riemannianBallOf g p 1, u z = s → 0 < harmonicRadius g z)
    {w : M} (hw : w ∈ riemannianBallOf g p (1 / 4)) (hws : u w = s) {h : ℝ}
    (hfw : harmonicRadius g w = ENNReal.ofReal h) :
    ∃ x ∈ riemannianBallOf g p (1 / 2), u x = s ∧ ∃ (t : ℝ) (ht : 0 < t),
      t ≤ h ∧ IsNormalizedFiberCenter harmonicRadius g u s x t h ht :=
  exists_normalized_center_of_scale_law g hg p u s hu harmonicRadius
    (lowerSemicontinuous_harmonicRadius g) (harmonicRadius_scaleMetric g) hpos hw hws hfw

/-- The uniformly elliptic harmonic radius has the same point-picking and normalization law
in every dimension. It supplies intrinsic chart sizes with fixed length factors 1/2 and 2. -/
theorem exists_normalized_ellipticHarmonicRadius_fiber_center
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M)
    {F : Type*} [TopologicalSpace F] [T1Space F] (u : M → F) (s : F)
    (hu : ContinuousOn u (riemannianBallOf g p 2))
    (hpos : ∀ z ∈ riemannianBallOf g p 1, u z = s → 0 < ellipticHarmonicRadius g (1 / 2) 2 z)
    {w : M} (hw : w ∈ riemannianBallOf g p (1 / 4)) (hws : u w = s) {h : ℝ}
    (hfw : ellipticHarmonicRadius g (1 / 2) 2 w = ENNReal.ofReal h) :
    ∃ x ∈ riemannianBallOf g p (1 / 2), u x = s ∧ ∃ (t : ℝ) (ht : 0 < t),
      t ≤ h ∧ IsNormalizedFiberCenter (fun G => ellipticHarmonicRadius G (1 / 2) 2)
        g u s x t h ht :=
  exists_normalized_center_of_scale_law g hg p u s hu _
    (continuous_ellipticHarmonicRadius g (1 / 2) 2).lowerSemicontinuous
    (ellipticHarmonicRadius_scaleMetric g (1 / 2) 2) hpos hw hws hfw

end DifferentialGeometry

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedIntrinsicWindows
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundBandCoordinates
import DifferentialGeometry.Geometry.Metric.DerivativeScaleENorm
import DifferentialGeometry.Geometry.Metric.PullbackScaling

/-! # Whole pointed cylinder windows at the prescribed physical scalar scale -/
noncomputable section
open Set Function Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
private abbrev Ic := (𝓡 3).prod 𝓘(ℝ)
private abbrev I₄ := 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]

/-- One array of basepoint-preserving charts on exhausting whole-link windows.
The metric used for all derivatives is the time minus one round product. -/
structure PointedCylinderWindowLimit (g : SmoothRiemannianMetric I₄ M) (p : ℕ → M)
    (r : ℕ → ℝ) (α : RoundLink) where
  scale_pos : ∀ n, 0 < r n
  chart : ℕ → PartialDiffeomorph Ic I₄ RoundCylinder M ∞
  pointed : ∀ n, chart n (α,0) = p n
  windows : ∀ k : ℕ, ∃ N : ℕ, ∃ hs : ∀ n,
    (cylinderWindow ((k : ℝ)+1) : Set RoundCylinder) ⊆ (chart (n+N)).source,
    let W := (k : ℝ)+1
    let L := (cylinderSliceMetric ⟨-1,by norm_num⟩).restrictOpen (cylinderWindow W)
    MetricCInfConvergenceOnCompacts
      (fun n => markedWindowMetric g ((Real.sqrt (r (n+N)))⁻¹)
        (inv_pos.mpr (Real.sqrt_pos.mpr (scale_pos _))) (chart (n+N)) W (hs n)) L L

/-- Changing the common dilation simply multiplies the entire pulled-back metric. -/
theorem markedWindowMetric_scale_ratio (g : SmoothRiemannianMetric I₄ M) (c s : ℝ)
    (hc : 0 < c) (hs : 0 < s) (Φ : PartialDiffeomorph Ic I₄ RoundCylinder M ∞) (W : ℝ)
    (hw : (cylinderWindow W : Set RoundCylinder) ⊆ Φ.source) :
    markedWindowMetric g s hs Φ W hw =
      scaleMetric (s^2 / c^2) (div_pos (sq_pos_of_pos hs) (sq_pos_of_pos hc))
        (markedWindowMetric g c hc Φ W hw) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  let ψ := fun z : cylinderWindow W => Φ z.val
  let u := mfderiv Ic I₄ ψ x v
  let u' := mfderiv Ic I₄ ψ x w
  change s^2 * g.inner (ψ x) u u' = s^2 / c^2 * (c^2 * g.inner (ψ x) u u')
  field_simp [hc.ne']

/-- Scalar normalization at a moving point changes the original scale by a ratio
converging to one. Positivity of the scalar on the tail follows from the limit. -/
theorem tendsto_metric_scale_ratio {c r R : ℕ → ℝ} (hc : ∀ n, 0 < c n) (hr : ∀ n, 0 < r n)
    (hcenter : Tendsto (fun n => (c n ^ 2)⁻¹ * R n) atTop (𝓝 (3 / 2 : ℝ)))
    (hpoint : Tendsto (fun n => r n * R n) atTop (𝓝 (3 / 2 : ℝ))) :
    Tendsto (fun n => (Real.sqrt (r n))⁻¹ ^ 2 / (c n)^2) atTop (𝓝 1) := by
  have h := hcenter.div hpoint (by norm_num : (3 / 2 : ℝ) ≠ 0)
  norm_num only [ne_eq,div_self] at h
  apply h.congr' _
  filter_upwards [hpoint.eventually_const_lt (by norm_num : (0:ℝ) < 3/2)] with n hn
  have hR : 0 < R n := (mul_pos_iff_of_pos_left (hr n)).mp hn
  change ((c n ^ 2)⁻¹ * R n) / (r n * R n) = (Real.sqrt (r n))⁻¹ ^ 2 / c n ^ 2
  rw [inv_pow,Real.sq_sqrt (hr n).le]
  field_simp [(hc n).ne',(hr n).ne',hR.ne']

end BryantBlueprint.SphericalEnd

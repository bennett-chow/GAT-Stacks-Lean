/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CurvatureRadius
import RicciFlow.Geometry.Compactness.Pointed.ParabolicSource
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# Exact original-radius normalization at a selected pole

The original flow is shifted and scaled by the inverse square of a
positive spatial scale. All curvature radii are still computed on the
entire original inverse-affine time carrier. Ordinary terminal cylinders
transform using the actual Riemannian distance and the same metric scale.
-/

set_option autoImplicit false
noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Regularity

private theorem sqrt_inv_sq {r : ℝ} (hr : 0 < r) :
    Real.sqrt ((r ^ 2)⁻¹) = r⁻¹ := by
  rw [Real.sqrt_inv, Real.sqrt_sq hr.le]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A finite positive original curvature radius becomes exactly one
after scaling by its inverse square. The source time carrier is the
entire original rescaled carrier, not a restricted past slab. -/
theorem curvatureRadius_parabolicSolution_normalized
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {τ : ℝ} (hτ : τ ∈ D.carrier) (p : M)
    (hpos : 0 < curvatureRadius S p τ) (hf : curvatureRadius S p τ ≠ ⊤) :
    let r := (curvatureRadius S p τ).toReal
    let hc := inv_pos.mpr (sq_pos_of_pos (ENNReal.toReal_pos hpos.ne' hf))
    curvatureRadius (parabolicSolution S τ ((r ^ 2)⁻¹) hc hτ) p 0 = 1 := by
  dsimp only
  let r := (curvatureRadius S p τ).toReal
  have hr : 0 < r := ENNReal.toReal_pos hpos.ne' hf
  have hc : 0 < (r ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hr)
  change curvatureRadius (parabolicSolution S τ ((r ^ 2)⁻¹) hc hτ) p 0 = 1
  calc
    _ = ENNReal.ofReal (r⁻¹) * curvatureRadius S p τ := by
      rw [curvatureRadius_parabolicSolution, parabolicTime_zero, sqrt_inv_sq hr]
    _ = ENNReal.ofReal (r⁻¹) * ENNReal.ofReal r := by
      rw [ENNReal.ofReal_toReal hf]
    _ = ENNReal.ofReal (r⁻¹ * r) := (ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)).symm
    _ = 1 := by rw [inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]

/-- An actual ordinary-cylinder radius lower bound transforms to the
same dimensionless lower bound on the normalized terminal cylinder.
The spatial radius and lower-bound coefficient may be arbitrary real
numbers; only the metric scale must be positive. -/
theorem curvatureRadius_lower_on_parabolic_cylinder
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {τ : ℝ} (hτ : τ ∈ D.carrier) (p : M) {r : ℝ} (hr : 0 < r)
    (B η : ℝ)
    (hbound : ∀ t ∈ Icc (τ - (B * r) ^ 2) τ,
      ∀ y ∈ riemannianBallOf (S.base.metric τ) p (B * r),
        ENNReal.ofReal (r * η) ≤ curvatureRadius S y t) :
    let hc := inv_pos.mpr (sq_pos_of_pos hr)
    let Shat := parabolicSolution S τ ((r ^ 2)⁻¹) hc hτ
    ∀ t ∈ Icc (-(B ^ 2)) 0,
      ∀ y ∈ riemannianBallOf (Shat.base.metric 0) p B,
        ENNReal.ofReal η ≤ curvatureRadius Shat y t := by
  dsimp only
  let c := (r ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (sq_pos_of_pos hr)
  let Shat := parabolicSolution S τ c hc hτ
  change ∀ t ∈ Icc (-(B ^ 2)) 0,
    ∀ y ∈ riemannianBallOf (Shat.base.metric 0) p B,
      ENNReal.ofReal η ≤ curvatureRadius Shat y t
  have hsqrt : Real.sqrt c = r⁻¹ := sqrt_inv_sq hr
  have hrad : Real.sqrt c * (B * r) = B := by
    rw [hsqrt]
    field_simp [hr.ne']
  have hball : riemannianBallOf (Shat.base.metric 0) p B =
      riemannianBallOf (S.base.metric τ) p (B * r) := by
    change riemannianBallOf
      (scaleMetric c hc (S.base.metric (parabolicTime τ c 0))) p B = _
    rw [parabolicTime_zero]
    simpa only [hrad] using riemannianBallOf_scaleMetric c hc (S.base.metric τ) p (B * r)
  intro t ht y hy
  have htime : parabolicTime τ c t ∈ Icc (τ - (B * r) ^ 2) τ := by
    change τ + t / c ∈ Icc (τ - (B * r) ^ 2) τ
    dsimp only [c]
    rw [div_inv_eq_mul]
    have hlo := mul_le_mul_of_nonneg_right ht.1 (sq_nonneg r)
    have hhi := mul_nonpos_of_nonpos_of_nonneg ht.2 (sq_nonneg r)
    constructor <;> nlinarith [hlo, hhi]
  have hb := hbound _ htime y (hball ▸ hy)
  calc
    ENNReal.ofReal η = ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal (r * η) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg c), hsqrt]
      congr 1
      field_simp [hr.ne']
    _ ≤ ENNReal.ofReal (Real.sqrt c) * curvatureRadius S y (parabolicTime τ c t) :=
      mul_le_mul_right hb _
    _ = curvatureRadius Shat y t :=
      (curvatureRadius_parabolicSolution S τ c hc hτ t y).symm

end RicciFlow.Bamler.Regularity

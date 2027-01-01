/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityCoordinateTruncation
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoff

/-! # Local forcing and frozen spatial Laplacians of a saturated heat coordinate -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The metric Cauchy inequality and Young's inequality bound the cross
term of the actual spatial Laplacian product rule. -/
theorem regularity_gradient_cross_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (v ψ : M → ℝ) (x : M) :
    |2*g.inner x (gradientFun g v x) (gradientFun g ψ x)| ≤
      normGradSqFun g v x + normGradSqFun g ψ x := by
  let V := normGradSqFun g v x
  let P := normGradSqFun g ψ x
  have hV : 0 ≤ V := normGradSqFun_nonneg _ _ _
  have hP : 0 ≤ P := normGradSqFun_nonneg _ _ _
  have hc : |g.inner x (gradientFun g v x) (gradientFun g ψ x)| ≤ Real.sqrt V*Real.sqrt P := by
    simpa only [V,P,normGradSqFun_def,← gradient_eq_gradFun] using
      SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x
        (gradientFun g v x) (gradientFun g ψ x)
  have hy := sq_nonneg (Real.sqrt V - Real.sqrt P)
  rw [sub_sq,Real.sq_sqrt hV,Real.sq_sqrt hP] at hy
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change _ ≤ V+P
  linarith

/-- An arbitrary smooth spatial cutoff makes only value, gradient, and
Laplacian costs. This pointwise form also applies with a previously frozen
slice, independently of the metric chosen. -/
theorem regularity_cutoff_laplacian_sub_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {v ψ : M → ℝ} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ v)
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ) (x : M) (d : ℝ) :
    |ψ x*d - laplacian (LeviCivita g) g (fun y => v y*ψ y) x| ≤
      |ψ x| * |d-laplacian (LeviCivita g) g v x| +
        |v x| * |laplacian (LeviCivita g) g ψ x| + normGradSqFun g v x+normGradSqFun g ψ x := by
  have h1 := hv.mdifferentiable (by simp)
  have h2 := hψ.mdifferentiable (by simp)
  have hg1 := (gradientFun_contMDiffAt g (hv.contMDiffAt (x := x))).mdifferentiableAt (by simp)
  have hg2 := (gradientFun_contMDiffAt g (hψ.contMDiffAt (x := x))).mdifferentiableAt (by simp)
  have hl := laplacian_mul (LeviCivita g) g h1 h2 hg1 hg2
    ((h1 x).smul_section hg2) ((h2 x).smul_section hg1)
  rw [hl]
  have he : ψ x * d -
      (v x * laplacian (LeviCivita g) g ψ x + ψ x * laplacian (LeviCivita g) g v x +
        2 * g.inner x (gradientFun g v x) (gradientFun g ψ x)) =
      ψ x * (d - laplacian (LeviCivita g) g v x) -
        v x * laplacian (LeviCivita g) g ψ x -
        2 * g.inner x (gradientFun g v x) (gradientFun g ψ x) := by ring
  rw [he]
  calc
    _ ≤ |ψ x*(d-laplacian (LeviCivita g) g v x)| + |v x*laplacian (LeviCivita g) g ψ x| +
        |2*g.inner x (gradientFun g v x) (gradientFun g ψ x)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_mul (ψ x),abs_mul (v x)]
      linarith only [regularity_gradient_cross_le g v ψ x]

/-- On each individually smooth spatial slice and at each ordinary heat
time, the truncated function times an arbitrary smooth cutoff has an actual
heat residual bounded in terms of the untruncated first gradient energy. -/
theorem regularity_cutoff_truncation_heat_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : ℝ → M → ℝ} {t : ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u t))
    (hheat : ∀ x, HasDerivAt (fun s => u s x) (laplacian (LeviCivita g) g (u t) x) t)
    {ψ : M → ℝ} (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ) {m : ℝ} (hm : 0 < m) (x : M) :
    let v := fun s y => regularityValueTruncation m (u s y)
    |deriv (fun s => v s x*ψ x) t - laplacian (LeviCivita g) g (fun y => v t y*ψ y) x| ≤
      (|ψ x| * (2/m)+1)*normGradSqFun g (u t) x +
        (m*(Real.pi/2))*|laplacian (LeviCivita g) g ψ x| + normGradSqFun g ψ x := by
  intro v
  have hs := (regularityValueTruncation_spatial hu hm).1
  have htime : deriv (fun s => v s x*ψ x) t = ψ x*deriv (fun s => v s x) t := by
    rw [deriv_mul_const_field]
    exact mul_comm _ _
  have hr := regularityValueTruncation_heat_residual g hu hheat
    (uniqueDiffWithinAt_univ (𝕜 := ℝ) (x := t)) hm x
  rw [derivWithin_univ] at hr
  have he := normGradSqFun_nonneg g (u t) x
  have hres : |deriv (fun s => v s x) t-laplacian (LeviCivita g) g (v t) x| ≤
      2/m*normGradSqFun g (u t) x := by
    rw [hr,abs_mul,abs_neg,abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_right (regularityValueTruncationSecond_abs_le hm _) he
  have hgrad : normGradSqFun g (v t) x ≤ normGradSqFun g (u t) x := by
    rw [regularityValueTruncation_gradient g (hu.mdifferentiable (by simp) x) hm]
    have hsl := regularityValueTruncationSlope_mem_Icc m (u t x)
    apply mul_le_of_le_one_left he
    simpa only [sq,one_mul] using mul_self_le_mul_self hsl.1 hsl.2
  rw [htime]
  apply (regularity_cutoff_laplacian_sub_le g hs hψ x _).trans
  have h1 := mul_le_mul_of_nonneg_left hres (abs_nonneg (ψ x))
  have h2 := mul_le_mul_of_nonneg_right (regularityValueTruncation_abs_le hm (u t x))
    (abs_nonneg (laplacian (LeviCivita g) g ψ x))
  change _ ≤ _
  dsimp only [v] at *
  linarith only [h1,h2,hgrad]

end RicciFlow.VolumeDichotomy

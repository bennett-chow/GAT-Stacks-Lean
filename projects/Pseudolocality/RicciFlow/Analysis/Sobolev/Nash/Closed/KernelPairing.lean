/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Heat.Kernel.Semigroup
import RicciFlow.Analysis.Sobolev.Nash.Closed.Geometric

/-! # A kernel bound only on the test support controls its heat pairing -/
noncomputable section
open DifferentialGeometry MeasureTheory Set
open scoped Manifold ContDiff ENNReal RealInnerProductSpace InnerProductSpace
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A kernel bound is needed only on the Cartesian square of the support of the
original signed test. Both integrals and the heat pairing use the canonical volume. -/
theorem closed_heat_pairing_le_of_kernel_bound (g : SmoothRiemannianMetric I M)
    (u : SmoothScalar g) {t C : ℝ} (ht : 0 < t)
    (hK : ∀ x ∈ Function.support u.toFun, ∀ y ∈ Function.support u.toFun,
      |heatKernel g t x y| ≤ C) :
    ⟪smoothToLp g u, heatSemigroup g t (smoothToLp g u)⟫_ℝ ≤
      C * (∫ x, |u.toFun x| ∂riemannianVolumeMeasure (I := I) (M := M) g) ^ 2 := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let v := smoothToLp g u
  let w := heatSemigroup g t v
  let F : M → ℝ := fun x => ∫ y, heatKernel g t x y * u.toFun y ∂μ
  have hu : Integrable u.toFun μ :=
    u.smooth.continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (HasCompactSupport.of_compactSpace _)
  have hi (x : M) : Integrable (fun y => heatKernel g t x y * u.toFun y) μ := by
    apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      g _ (HasCompactSupport.of_compactSpace _)
    exact ((continuousOn_heatKernel g).comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (fun _ => ⟨ht, mem_univ _⟩)).mul u.smooth.continuous
  have hv : (v : M → ℝ) =ᵐ[μ] u.toFun := by
    exact u.memLp_two.coeFn_toLp
  have hF : F =ᵐ[μ] (w : M → ℝ) := by
    have h := integral_heatKernel_mul_ae_eq_heatSemigroup g v ht
    have heq : F = fun x => ∫ y, heatKernel g t x y * v y ∂μ := by
      funext x
      apply integral_congr_ae
      filter_upwards [hv] with y hy
      rw [hy]
    rw [heq]
    exact h
  have hprod : (fun x => ⟪v x, w x⟫_ℝ) =ᵐ[μ] (fun x => u.toFun x * F x) := by
    filter_upwards [hv, hF] with x hx hFx
    rw [hx, ← hFx, Real.inner_apply]
  have hiprod : Integrable (fun x => u.toFun x * F x) μ :=
    (L2.integrable_inner v w).congr hprod
  have hpoint (x : M) : u.toFun x * F x ≤ |u.toFun x| * (C * ∫ y, |u.toFun y| ∂μ) := by
    by_cases hx : u.toFun x = 0
    · simp [hx]
    have hFx : |F x| ≤ C * ∫ y, |u.toFun y| ∂μ := by
      calc
        _ ≤ ∫ y, |heatKernel g t x y * u.toFun y| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ y, C * |u.toFun y| ∂μ := by
          apply integral_mono (hi x).abs (hu.abs.const_mul C)
          intro y
          dsimp only
          rw [abs_mul]
          by_cases hy : u.toFun y = 0
          · simp [hy]
          · exact mul_le_mul_of_nonneg_right (hK x hx y hy) (abs_nonneg _)
        _ = _ := integral_const_mul C _
    calc
      _ ≤ |u.toFun x * F x| := le_abs_self _
      _ = |u.toFun x| * |F x| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hFx (abs_nonneg _)
  calc
    _ = ∫ x, u.toFun x * F x ∂μ := by rw [L2.inner_def]; exact integral_congr_ae hprod
    _ ≤ ∫ x, |u.toFun x| * (C * ∫ y, |u.toFun y| ∂μ) ∂μ :=
      integral_mono hiprod (hu.abs.mul_const _) hpoint
    _ = _ := by rw [integral_mul_const]; ring
end RicciFlow.Analysis.Sobolev

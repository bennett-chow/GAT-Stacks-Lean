/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.ScaledEnergy

/-! # Affine normalization of Poisson data at a harmonic radius -/

noncomputable section
open Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Tensor0SBundle Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Center and scale a scalar so bounded gradients stay bounded in the unit blowup. -/
def centeredBlowup (f : M → ℝ) (x : M) (a : ℝ) : M → ℝ := a • (fun y => -f x + f y)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
theorem centeredBlowup_smoothOn {f : M → ℝ} {U : Set M} (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U)
    (x : M) (a : ℝ) : ContMDiffOn I 𝓘(ℝ) ∞ (centeredBlowup f x a) U :=
  contMDiffOn_const.mul (contMDiffOn_const.add hf)

theorem centeredBlowup_jets (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) (o : M) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) {x : M} (hx : x ∈ U) :
    let G := scaleMetric (c⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hc)) g
    let F := centeredBlowup f o a
    laplacian (LeviCivita G) G F x = c^2 * a * laplacian (LeviCivita g) g f x ∧
      Real.sqrt (normGradSqFun G F x) = c*a*Real.sqrt (normGradSqFun g f x) ∧
      Real.sqrt (normSq0S G x 2 (hessTensorAt G F x)) =
        c^2*a*Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) := by
  let d := c⁻¹^2
  have hd : 0 < d := sq_pos_of_pos (inv_pos.mpr hc)
  let G := scaleMetric d hd g
  let b := fun y => -f o + f y
  let F := centeredBlowup f o a
  have hdf : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) f y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hdb : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) b y := by
    filter_upwards [hdf] with y hy
    exact mdifferentiableAt_const.add hy
  have hb : ContMDiffAt I 𝓘(ℝ) ∞ b x := contMDiffAt_const.add (hf.contMDiffAt (hU.mem_nhds hx))
  have hF : ContMDiffAt I 𝓘(ℝ) ∞ (a • b) x := contMDiffAt_const.mul hb
  have hdi : d⁻¹ = c^2 := by simp [d, inv_pow]
  constructor
  · change laplacian (LeviCivita G) G (a • b) x = _
    rw [show LeviCivita G = LeviCivita g from lcConn_scaleMetric d hd g,
      laplacian_scaleMetric d hd _ _ ((gradientFun_contMDiffAt g hF).mdifferentiableAt (by simp)),
      laplacian_smul_at _ _ _ hdb ((gradientFun_contMDiffAt g hb).mdifferentiableAt (by simp)),
      show laplacian (LeviCivita g) g b x = laplacian (LeviCivita g) g f x from
        laplacian_add_const _ _ _ hdf
          ((gradientFun_contMDiffAt g
            (hf.contMDiffAt (hU.mem_nhds hx))).mdifferentiableAt (by simp)),
      hdi,mul_assoc]
  constructor
  · change Real.sqrt (normGradSqFun G (a • b) x) = _
    rw [normGradSqFun_scaleMetric,hdi]
    have hgb : gradientFun g b x = gradientFun g f x := by
      change gradientFun g (fun y => -f o + f y) x = _
      rw [gradientFun_add _ mdifferentiableAt_const (hf.contMDiffAt
        (hU.mem_nhds hx) |>.mdifferentiableAt (by simp)),gradientFun_const,zero_add]
    have hG : normGradSqFun g (a • b) x = a^2 * normGradSqFun g f x := by
      change g.inner x (gradientFun g (a • b) x) (gradientFun g (a • b) x) = _
      rw [gradientFun_const_smul _ _ (hb.mdifferentiableAt (by simp)),hgb]
      simp only [map_smul,smul_apply,smul_eq_mul,normGradSqFun_def]
      change a*(a*_) = a^2 * g.inner x (gradientFun g f x) (gradientFun g f x)
      ring
    rw [hG,← mul_assoc,← mul_pow,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg hc.le ha)]
  · have he : hessTensorAt G F x = a • hessTensorAt g f x := by
      ext v
      change hessFun (scaleMetric d hd g) (a • b) x (v 0) (v 1) = _
      rw [hessFun_scaleMetric,hessFun_smul]
      change a * hessFun g b x (v 0) (v 1) = _
      rw [show hessFun g b x = hessFun g f x from
        Geometry.Connection.hessFun_add_const g _ hU hf hx]
      rfl
    change Real.sqrt (normSq0S G x 2 (hessTensorAt G F x)) = _
    rw [he,normSq0S_scale,normSq0S_smul]
    have hd' : d⁻¹ ^ (2:ℕ) = (c^2)^2 := by rw [hdi]
    rw [hd',← mul_assoc,← mul_pow,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg (sq_nonneg c) ha)]

end DifferentialGeometry.PoissonHessian

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualGreen
import RicciFlow.Geometry.Operator.Hessian.GradientNorm

/-! # Deriving a dual fourth-gradient moment from its Hessian

This is a slice interpolation inequality for every bounded smooth test on
the actual closed source. It requires no derivative estimate for the test.
The potential and probability measure are the same original distinguished
kernel data as in the weighted Green identity.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

private theorem dual_interpolation_algebra {A H Q q C D G v n : ℝ}
    (hH : 0 ≤ H) (hq : 0 ≤ q) (hv : |v| ≤ A)
    (hC : C ^ 2 ≤ Q * q) (hD : D ^ 2 ≤ n * H)
    (hG : |G| ≤ 2 * Real.sqrt H * q) :
    v*q*(C-D)-v*G ≤ (3/4:ℝ)*q ^ 2+(8+2*n)*A ^ 2*H+A ^ 4*Q ^ 2 := by
  have hA : 0 ≤ A := (abs_nonneg v).trans hv
  have hvc : v*q*C ≤ A*q* |C| := by
    calc
      _ ≤ |v*q*C| := le_abs_self _
      _ = |v| *q* |C| := by rw [abs_mul,abs_mul,abs_of_nonneg hq]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hv hq) (abs_nonneg _)
  have hvd : -(v*q*D) ≤ A*q* |D| := by
    calc
      _ ≤ |v*q*D| := neg_le_abs _
      _ = |v| *q* |D| := by rw [abs_mul,abs_mul,abs_of_nonneg hq]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hv hq) (abs_nonneg _)
  have hvg : -(v*G) ≤ 2*A*Real.sqrt H*q := by
    calc
      _ ≤ |v*G| := neg_le_abs _
      _ = |v| * |G| := abs_mul _ _
      _ ≤ A* |G| := mul_le_mul_of_nonneg_right hv (abs_nonneg _)
      _ ≤ A*(2*Real.sqrt H*q) := mul_le_mul_of_nonneg_left hG hA
      _ = _ := by ring
  have hc₁ : A*q* |C| ≤ q ^ 2/4+A ^ 2*C ^ 2 := by
    nlinarith only [sq_nonneg (q/2-A* |C|),sq_abs C]
  have hc₂ := mul_le_mul_of_nonneg_left hC (sq_nonneg A)
  have hc₃ : A ^ 2*(Q*q) ≤ q ^ 2/4+A ^ 4*Q ^ 2 := by
    nlinarith only [sq_nonneg (q/2-A ^ 2*Q)]
  have hd₁ : A*q* |D| ≤ q ^ 2/8+2*A ^ 2*D ^ 2 := by
    nlinarith only [sq_nonneg (q-4*A* |D|),sq_abs D]
  have hd₂ := mul_le_mul_of_nonneg_left hD (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg A))
  have hg₁ : 2*A*Real.sqrt H*q ≤ q ^ 2/8+8*A ^ 2*H := by
    have he : (A*Real.sqrt H) ^ 2 = A ^ 2*H := by rw [mul_pow,Real.sq_sqrt hH]
    nlinarith only [sq_nonneg (q-8*(A*Real.sqrt H)),he]
  nlinarith only [hvc,hvd,hvg,hc₁,hc₂,hc₃,hd₁,hd₂,hg₁]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual dual test's fourth gradient moment is controlled by its
Hessian square and the original potential's fourth gradient moment. The
estimate is valid for every bounded smooth scalar test, without a PDE or
an assumed derivative budget. All spatial integrabilities are returned. -/
theorem closedTangent_bounded_test_fourth_gradient_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T A : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (p : M) {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hbound : ∀ x, |v x| ≤ A) :
    let ν := conjugateKernelMeasure g K T p s
    let f := kernelPotential g K s T p
    let q := normGradSqFun (g s) v
    let Q := normGradSqFun (g s) f
    let H (x : M) := normSq0S (g s) x 2 (hessTensorAt (g s) v x)
    Integrable (fun x => q x ^ 2) ν ∧ Integrable H ν ∧ Integrable (fun x => Q x ^ 2) ν ∧
      (∫ x, q x ^ 2 ∂ν) ≤
        8*((Module.finrank ℝ E:ℝ)+4)*A ^ 2*(∫ x, H x ∂ν)+4*A ^ 4*(∫ x, Q x ^ 2 ∂ν) := by
  intro ν f q Q H
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hsT.le hTb p
  have hf := kernelPotential_contMDiff hK has hsT hTb p
  have hq := normGradSqFun_contMDiff (g s) hv
  have hQ := normGradSqFun_contMDiff (g s) hf
  have hH := normSq_hessTensorAt_contMDiff (g s) hv
  have hi {F : M → ℝ} (hc : Continuous F) : Integrable F ν :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hqi : Integrable (fun x => q x ^ 2) ν := hi (hq.continuous.pow 2)
  have hHi : Integrable H ν := hi hH.continuous
  have hQi : Integrable (fun x => Q x ^ 2) ν := hi (hQ.continuous.pow 2)
  let G (x : M) := (g s).inner x (gradientFun (g s) q x) (gradientFun (g s) v x)
  let C (x : M) := (g s).inner x (gradientFun (g s) f x) (gradientFun (g s) v x)
  let B (x : M) := v x*q x*(C x-sliceLaplacian g s v x)
  have hG : Continuous G := WithBoundary.continuous_g_inner_gradFun_gradFun (g s) hq hv
  have hCi : Continuous C := WithBoundary.continuous_g_inner_gradFun_gradFun (g s) hf hv
  have hBi : Integrable B ν := hi ((hv.continuous.mul hq.continuous).mul
    (hCi.sub (contMDiff_laplacian_leviCivita (g s) hv).continuous))
  have hvGi : Integrable (fun x => v x*G x) ν := hi (hv.continuous.mul hG)
  have green := closedTangent_source_defect_weighted_green hK has hsT hTb p
    (fun x => v x*q x) v (hv.mul hq) hv
  have hleft : (fun x => (g s).inner x
      (gradientFun (g s) (fun y => v y*q y) x) (gradientFun (g s) v x)) =
      fun x => q x ^ 2+v x*G x := by
    funext x
    rw [gradientFun_mul (g s) (hv.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))]
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul]
    change v x*G x+q x*q x = q x ^ 2+v x*G x
    ring
  have heq : (∫ x, q x ^ 2 ∂ν) = ∫ x, B x-v x*G x ∂ν := by
    have hh := green.2.2
    rw [hleft,integral_add hqi hvGi] at hh
    rw [integral_sub hBi hvGi]
    linarith only [hh]
  let R (x : M) := (3/4:ℝ)*q x ^ 2+(8+2*(Module.finrank ℝ E:ℝ))*A ^ 2*H x+A ^ 4*Q x ^ 2
  have hRi : Integrable R ν :=
    ((hqi.const_mul (3/4)).add (hHi.const_mul ((8+2*(Module.finrank ℝ E:ℝ))*A ^ 2))).add
      (hQi.const_mul (A ^ 4))
  have hle : (∫ x, q x ^ 2 ∂ν) ≤ ∫ x, R x ∂ν := by
    rw [heq]
    apply integral_mono (hBi.sub hvGi) hRi
    intro x
    apply dual_interpolation_algebra (normSq0S_nonneg _ _ _ _) (normGradSqFun_nonneg _ _ _)
      (hbound x) ((g s).metric_inner_cauchy_schwarz_sq x _ _)
      (laplacian_sq_le_dim_mul_normSq_hessTensorAt (g s) hv x)
    have hh := abs_hess_gradient_le_sqrt_normSq_mul_normGradSq (g s) v x
    change |(g s).inner x (gradientFun (g s) q x) (gradientFun (g s) v x)| ≤ _
    rw [inner_gradient_normGradSq_eq_two_hess (g s) hv x,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [hh]
  change (∫ x, q x ^ 2 ∂ν) ≤ ∫ x,
    ((3/4:ℝ)*q x ^ 2+(8+2*(Module.finrank ℝ E:ℝ))*A ^ 2*H x)+A ^ 4*Q x ^ 2 ∂ν at hle
  have hs₁ := integral_add ((hqi.const_mul (3/4)).add
    (hHi.const_mul ((8+2*(Module.finrank ℝ E:ℝ))*A ^ 2))) (hQi.const_mul (A ^ 4))
  have hs₂ := integral_add (hqi.const_mul (3/4))
    (hHi.const_mul ((8+2*(Module.finrank ℝ E:ℝ))*A ^ 2))
  simp only [Pi.add_apply] at hs₁ hs₂
  rw [hs₁,hs₂,integral_const_mul,integral_const_mul,integral_const_mul] at hle
  exact ⟨hqi,hHi,hQi,by linarith only [hle]⟩

end RicciFlow.VolumeDichotomy

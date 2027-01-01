/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SurfaceDistanceSupport
import DifferentialGeometry.Geometry.Operator.HessianComposition
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Comparison.Busemann.Support.DistanceEikonal
import DifferentialGeometry.Bundle.SmoothScalarGerm
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Strict Hessians from surface eikonal supports

An eikonal function has its gradient in the Hessian kernel. On a surface,
positive Laplacian therefore gives a positive transverse Hessian. Exponentiation
adds the missing positive gradient direction.
-/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Topology
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Differentiating the genuine eikonal identity puts the gradient in the
kernel of the covariant Hessian. -/
theorem hessFun_gradient_eq_zero_of_eikonal
    (g : SmoothRiemannianMetric I M) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) {x : M}
    (heikonal : normGradSqFun g φ =ᶠ[𝓝 x] fun _ => (1 : ℝ))
    (v : TangentSpace I x) : hessFun g φ x v (gradFun g φ x) = 0 := by
  have hG := (gradFun_contMDiff_total g hφ).mdifferentiable (by simp) x
  have hmc := (LeviCivita_isMetricCompatible g).apply hG hG v
  have hzero : mvfderiv I (fun y => g.inner y (gradFun g φ y) (gradFun g φ y)) x v = 0 := by
    change (mfderiv I 𝓘(ℝ, ℝ) (normGradSqFun g φ) x) v = 0
    rw [heikonal.mfderiv_eq, mfderiv_const]
    change (tangentSpaceCast 𝓘(ℝ, ℝ) 1 (normGradSqFun g φ x)) 0 = 0
    exact map_zero _
  have hmc' : mvfderiv I (fun y => g.inner y (gradFun g φ y) (gradFun g φ y)) x v =
      g.inner x (LeviCivita g (fun y => gradFun g φ y) x v) (gradFun g φ x) +
      g.inner x (gradFun g φ x) (LeviCivita g (fun y => gradFun g φ y) x v) := by
    exact hmc
  have hc₁ : g.inner x (LeviCivita g (fun y => gradFun g φ y) x v) (gradFun g φ x) =
      hessFun g φ x v (gradFun g φ x) := (hessFun_eq_cov_grad g hφ x v _).symm
  have hc₂ : g.inner x (gradFun g φ x) (LeviCivita g (fun y => gradFun g φ y) x v) =
      hessFun g φ x v (gradFun g φ x) := by
    rw [g.symm]
    exact hc₁
  rw [hzero, hc₁, hc₂] at hmc'
  linarith

omit [I.Boundaryless] [T2Space M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem exists_metric_basis_first_of_unit
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2)
    (x : M) (u : TangentSpace I x) (hu : g.inner x u u = 1) :
    ∃ B : Module.Basis (Fin 2) ℝ (TangentSpace I x), B 0 = u ∧
      ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
  classical
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have hdimx : Module.finrank ℝ (TangentSpace I x) = Fintype.card (Fin 2) := by
    change Module.finrank ℝ E = 2
    exact hdim
  have hON : Orthonormal ℝ (({0} : Set (Fin 2)).domRestrict
      (fun _ : Fin 2 => u)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (i.property.trans j.property.symm)
    subst j
    simpa only [Set.domRestrict_apply, ↓reduceIte] using! hu
  obtain ⟨b, hb⟩ := hON.exists_orthonormalBasis_extension_of_card_eq hdimx
  refine ⟨b.toBasis, hb 0 (by simp), ?_⟩
  intro i j
  exact (orthonormal_iff_ite.mp b.orthonormal) i j

/-- In dimension two, the exponential of a smooth eikonal function with
positive Laplacian has positive definite actual covariant Hessian. -/
theorem hessFun_exp_pos_of_surface_eikonal_laplacian_pos
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) {x : M}
    (heikonal : normGradSqFun g φ =ᶠ[𝓝 x] fun _ => (1 : ℝ))
    (hlap : 0 < laplacian (LeviCivita g) g φ x)
    (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < hessFun g (fun y => Real.exp (φ y)) x v v := by
  classical
  have hu : g.inner x (gradFun g φ x) (gradFun g φ x) = 1 := heikonal.eq_of_nhds
  obtain ⟨B, hB₀, hB⟩ := exists_metric_basis_first_of_unit g hdim x (gradFun g φ x) hu
  have hk (w : TangentSpace I x) : hessFun g φ x w (B 0) = 0 := by
    rw [hB₀]
    exact hessFun_gradient_eq_zero_of_eikonal g hφ heikonal w
  have h00 : hessFun g φ x (B 0) (B 0) = 0 := hk _
  have h10 : hessFun g φ x (B 1) (B 0) = 0 := hk _
  have h01 : hessFun g φ x (B 0) (B 1) = 0 := by
    rw [(hessFun_symm_of_boundaryless g hφ) x (B 0) (B 1)]
    exact h10
  have h11 : 0 < hessFun g φ x (B 1) (B 1) := by
    have ht := laplacian_eq_sum_hessFun g φ hφ x B hB
    rw [Fin.sum_univ_two, h00, zero_add] at ht
    rwa [← ht]
  have hd0 : mvfderiv I φ x (B 0) = 1 := by
    change (mfderiv I 𝓘(ℝ, ℝ) φ x) (B 0) = 1
    rw [← inner_gradFun, ← hB₀]
    simpa using! hB 0 0
  have hd1 : mvfderiv I φ x (B 1) = 0 := by
    change (mfderiv I 𝓘(ℝ, ℝ) φ x) (B 1) = 0
    rw [← inner_gradFun, ← hB₀]
    simpa using! hB 0 1
  have hcomp (w z : TangentSpace I x) :
      hessFun g (fun y => Real.exp (φ y)) x w z =
        Real.exp (φ x) * (mvfderiv I φ x w * mvfderiv I φ x z + hessFun g φ x w z) := by
    rw [hessFun_comp g Real.contDiff_exp hφ]
    simp only [Real.deriv_exp]
    ring
  have he00 : hessFun g (fun y => Real.exp (φ y)) x (B 0) (B 0) = Real.exp (φ x) := by
    rw [hcomp, hd0, h00]
    ring
  have he01 : hessFun g (fun y => Real.exp (φ y)) x (B 0) (B 1) = 0 := by
    rw [hcomp, hd0, hd1, h01]
    ring
  have he10 : hessFun g (fun y => Real.exp (φ y)) x (B 1) (B 0) = 0 := by
    rw [hcomp, hd0, hd1, h10]
    ring
  have he11 : hessFun g (fun y => Real.exp (φ y)) x (B 1) (B 1) =
      Real.exp (φ x) * hessFun g φ x (B 1) (B 1) := by
    rw [hcomp, hd1]
    ring
  let a : ℝ := B.repr v 0
  let b : ℝ := B.repr v 1
  have hvrepr : v = a • B 0 + b • B 1 := by
    simpa only [Fin.sum_univ_two] using (B.sum_repr v).symm
  have hnonzero : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hv
    rw [hvrepr, hn.1, hn.2]
    simp
  have hform : hessFun g (fun y => Real.exp (φ y)) x v v =
      Real.exp (φ x) * (a ^ 2 + hessFun g φ x (B 1) (B 1) * b ^ 2) := by
    rw [hvrepr]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      he00, he01, he10, he11]
    ring
  rw [hform]
  apply mul_pos (Real.exp_pos _)
  rcases hnonzero with ha | hb
  · have hrest : 0 ≤ hessFun g φ x (B 1) (B 1) * b ^ 2 :=
      mul_nonneg h11.le (sq_nonneg b)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) hrest
  · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (mul_pos h11 (sq_pos_of_ne_zero hb))

omit [I.Boundaryless] [T2Space M] in
private theorem gradFun_eq_gradientFun
    (g : SmoothRiemannianMetric I M) (φ : M → ℝ) (x : M) :
    gradFun g φ x = gradientFun g φ x := by
  unfold gradFun gradientFun mvfderiv
  rfl

omit [I.Boundaryless] [T2Space M] in
private theorem gradientFun_eq_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) {F φ : M → ℝ} {x : M}
    (heq : F =ᶠ[𝓝 x] φ) : gradientFun g F x = gradientFun g φ x := by
  unfold gradientFun mvfderiv
  rw [heq.mfderiv_eq, heq.eq_of_nhds]
  simp [tangentSpaceCast]
  rfl

/-- A local smooth surface eikonal support of positive Laplacian supplies a
globally smooth germ of its exponential with positive definite actual Hessian.
No global smoothness of the original support is assumed. -/
theorem exists_smooth_exp_germ_hessian_pos_of_surface_eikonal_laplacian_pos
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2)
    {φ : M → ℝ} {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hφ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U)
    (heikonal : ∀ x ∈ U, g.inner x (gradientFun g φ x) (gradientFun g φ x) = 1)
    (hlap : 0 < laplacian (LeviCivita g) g φ p) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧
      f =ᶠ[𝓝 p] (fun x => Real.exp (φ x)) ∧
      ∀ v : TangentSpace I p, v ≠ 0 → 0 < hessFun g f p v v := by
  obtain ⟨F, hF, hFφ⟩ := exists_smooth_germ hU hp hφ
  have hunitF : normGradSqFun g F =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
    filter_upwards [hU.mem_nhds hp, hFφ.eventuallyEq_nhds] with x hx heq
    change g.inner x (gradFun g F x) (gradFun g F x) = 1
    rw [gradFun_eq_gradientFun g F x, gradientFun_eq_of_eventuallyEq g heq]
    exact heikonal x hx
  have hφp : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ φ p := hφ.contMDiffAt (hU.mem_nhds hp)
  have hlapF : 0 < laplacian (LeviCivita g) g F p := by
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt hφp hFφ]
    exact hlap
  refine ⟨fun x => Real.exp (F x), Real.contDiff_exp.contMDiff.comp hF, ?_, ?_⟩
  · exact hFφ.mono (fun _ h => congrArg Real.exp h)
  · intro v hv
    exact hessFun_exp_pos_of_surface_eikonal_laplacian_pos g hdim hF hunitF hlapF v hv

end RicciFlow.VolumeDichotomy

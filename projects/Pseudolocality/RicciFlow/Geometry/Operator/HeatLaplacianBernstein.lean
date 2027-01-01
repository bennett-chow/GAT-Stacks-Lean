/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.Bounds.RicciTensorNorm
import RicciFlow.Geometry.Operator.HeatLaplacianSquare
import RicciFlow.Geometry.Operator.HeatBochner
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # A scalar Bernstein subsolution for heat under Ricci flow -/
noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {a b t : ℝ}

/-- The actual combination `(Δu)² + (R+1)|∇u|²` is a scalar subsolution with
potential two wherever the squared intrinsic Ricci norm is at most R. The
solution may be signed or unbounded; this is a local differential inequality,
not a global bound or an invocation of a noncompact maximum principle. -/
theorem heat_laplacian_gradient_subsolution
    (g : ℝ → SmoothRiemannianMetric I M) (hflow : IsRicciFlowOn g (Icc a b))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g r)) (g r) (u r) x) r)
    (ht : t ∈ Ioo a b) (x : M) {R : ℝ} (hR : 0 ≤ R)
    (hRic : normSq0S (g t) x 2 (metricRicci (g t) x) ≤ R) :
    let P := fun r y => (laplacian (LeviCivita (g r)) (g r) (u r) y) ^ 2 +
      (R + 1) * normGradSqFun (g r) (u r) y
    deriv (fun r => P r x) t - laplacian (LeviCivita (g t)) (g t) (P t) x ≤
      2 * P t x := by
  let L := fun r => laplacian (LeviCivita (g r)) (g r) (u r)
  let F := fun r => normGradSqFun (g r) (u r)
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨ht, mem_univ y⟩)
  have hL : ContMDiff I 𝓘(ℝ, ℝ) ∞ (L t) := contMDiff_laplacian_leviCivita (g t) hs
  have hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ (F t) := normGradSqFun_contMDiff (g t) hs
  have hg (v w : TangentSpace I x) :
      HasDerivAt (fun r => (g r).inner x v w)
        (-2 * metricRicciAt (g t) x (vec2 v w)) t := by
    rw [metricRicciAt_apply_eq_ricciTensor]
    exact (hflow.equation t ⟨ht.1.le, ht.2.le⟩ x v w).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hdtime : (fun y => deriv (fun r => u r y) t) = L t :=
    funext fun y => (heq t ht y).deriv
  have hdf (v : TangentSpace I x) : HasDerivAt (fun r => mvfderiv (I := I) (u r) x v)
      (mvfderiv (I := I) (L t) x v) t := by
    simpa only [hdtime] using hasDerivAt_mvfderiv_time_of_contMDiffOn
      isOpen_Ioo ht (hu.of_le (by simp))
        (BoundarylessManifold.isInteriorPoint (I := I)) v
  have hFd := normGradSq_time g u (L t) (metricRicciAt (g t) x) hg hdf
  have hFdif : DifferentiableAt ℝ (fun r => F r x) t := hFd.differentiableAt
  have hLd := (heat_laplacian_hasDerivAt g hflow u hu heq ht x).pow 2
  have hLdif : DifferentiableAt ℝ (fun r => (L r x) ^ 2) t := hLd.differentiableAt
  have hderiv : deriv (fun r => (L r x) ^ 2 + (R + 1) * F r x) t =
      deriv (fun r => (L r x) ^ 2) t + (R + 1) * deriv (fun r => F r x) t := by
    calc
      _ = deriv (fun r => (L r x) ^ 2) t + deriv (fun r => (R + 1) * F r x) t :=
        deriv_add hLdif (hFdif.const_mul (R + 1))
      _ = _ := by rw [deriv_const_mul (R + 1) hFdif]
  have hLsq : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => (L t y) ^ 2) := hL.pow 2
  have hAF : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => (R + 1) * F t y) :=
    contMDiff_const.mul hF
  have hlapadd := laplacian_add_at (LeviCivita (g t)) (g t) (x := x)
    (Eventually.of_forall (hLsq.mdifferentiable (by simp)))
    (Eventually.of_forall (hAF.mdifferentiable (by simp)))
    (gradientFun_mdiffAt (g t) hLsq x) (gradientFun_mdiffAt (g t) hAF x)
  have hlapmul := laplacian_const_smul (LeviCivita (g t)) (g t) (R + 1)
    (hF.mdifferentiable (by simp)) (gradientFun_mdiffAt (g t) hF x)
  have hsquare := heat_laplacian_square_evolution g hflow u hu heq ht x
  have hbochner := heat_norm_gradient_evolution_ricci isOpen_Ioo ht g
    (hu.of_le (by simp)) hs x hg (heq t ht)
  let A := hessianSec (LeviCivita (g t))
    (leviCivita_contMDiffCovariantDerivativeLocally (g t)) (u t) hs x
  let H2 := normSq0S (g t) x 2 A
  let C := inner0S (g t) x 2 (metricRicci (g t) x) A
  have hH : 0 ≤ H2 := normSq0S_nonneg (g t) x 2 A
  have hC : C ^ 2 ≤ R * H2 :=
    (inner0S_sq_le_mul (g t) x 2 (metricRicci (g t) x) A).trans
      (mul_le_mul_of_nonneg_right hRic hH)
  have hsource : 4 * L t x * C ≤ 2 * (L t x) ^ 2 + 2 * R * H2 := by
    nlinarith [sq_nonneg (L t x - C)]
  have hFnonneg : 0 ≤ F t x := metric_inner_self_nonneg (g t) x _
  have hGL : 0 ≤ (g t).inner x (gradientFun (g t) (L t) x)
      (gradientFun (g t) (L t) x) := metric_inner_self_nonneg (g t) x _
  change deriv (fun r => (L r x) ^ 2 + (R + 1) * F r x) t -
    laplacian (LeviCivita (g t)) (g t)
      (fun y => (L t y) ^ 2 + (R + 1) * F t y) x ≤
        2 * ((L t x) ^ 2 + (R + 1) * F t x)
  rw [hderiv, hlapadd]
  change laplacian (LeviCivita (g t)) (g t) (fun y => (R + 1) * F t y) x = _ at hlapmul
  rw [hlapmul]
  change deriv (fun r => (L r x) ^ 2) t -
    laplacian (LeviCivita (g t)) (g t) (fun y => (L t y) ^ 2) x =
    4 * L t x * C - 2 * (g t).inner x (gradientFun (g t) (L t) x)
      (gradientFun (g t) (L t) x) at hsquare
  change deriv (fun r => F r x) t - laplacian (LeviCivita (g t)) (g t) (F t) x =
    -2 * H2 at hbochner
  nlinarith [mul_nonneg (show 0 ≤ R + 1 by linarith) hFnonneg]

/-- The scalar Bernstein subsolution uses the actual full Riemann norm bound;
its coefficient depends only on dimension and the given curvature bound. -/
theorem heat_laplacian_gradient_subsolution_of_rmNorm_bound
    (g : ℝ → SmoothRiemannianMetric I M) (hflow : IsRicciFlowOn g (Icc a b))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g r)) (g r) (u r) x) r)
    (ht : t ∈ Ioo a b) (x : M) {B : ℝ}
    (hRm : Real.sqrt (normSq0S (g t) x 4 (metricRm04At (g t) x)) ≤ B) :
    let R := (Module.finrank ℝ E : ℝ) ^ 4 * B ^ 2
    let P := fun r y => (laplacian (LeviCivita (g r)) (g r) (u r) y) ^ 2 +
      (R + 1) * normGradSqFun (g r) (u r) y
    deriv (fun r => P r x) t - laplacian (LeviCivita (g t)) (g t) (P t) x ≤
      2 * P t x := by
  apply heat_laplacian_gradient_subsolution g hflow u hu heq ht x (by positivity)
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hRm 2
  rw [Real.sq_sqrt (normSq0S_nonneg (g t) x 4 _)] at hs
  exact (RicciFlow.Geometry.Curvature.ricci_normSq_le_dimension_four_mul_rmNormSq
    (g t) x).trans (mul_le_mul_of_nonneg_left hs (by positivity))

end RicciFlow.Geometry.Operator

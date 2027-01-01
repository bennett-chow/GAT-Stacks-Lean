/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletSmoothMul

/-!
# Weighted lower bounds for the completed Dirichlet energy

Completing the square in the smooth gradient pairing and passing through the
dense smooth inclusion proves the actual H1 form bound for multiplication by
squared smooth weights. The weight condition is a pointwise gradient bound.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I_hs M g)

private theorem smoothToLp_inner (u v : SmoothScalarDirichlet g) :
    ⟪smoothToLpDirichlet g u, smoothToLpDirichlet g v⟫_ℝ =
      ∫ x, u.toFun x * v.toFun x ∂riemannianVolumeMeasure I_hs M g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have hu : (smoothToLpDirichlet g u : M → ℝ) =ᵐ[riemannianVolumeMeasure I_hs M g] u.toFun :=
    MemLp.coeFn_toLp u.memLp_two
  have hv : (smoothToLpDirichlet g v : M → ℝ) =ᵐ[riemannianVolumeMeasure I_hs M g] v.toFun :=
    MemLp.coeFn_toLp v.memLp_two
  filter_upwards [hu, hv] with x hx hy
  simp only [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem weighted_gradient_lower (φ : C^∞⟮I_hs, M; ℝ⟯)
    (u : SmoothScalarDirichlet g) {C : ℝ}
    (hφ : ∀ x, g.inner x (gradientFun g φ x) (gradientFun g φ x) ≤ C * φ x ^ 2)
    (x : M) :
    -(C * ((φ x * u.toFun x) * (φ x * u.toFun x))) ≤
      g.inner x (gradientFun g u.toFun x)
        (gradientFun g (smoothScalarDirichletMul g (φ * φ) u).toFun x) := by
  have hg (ψ : C^∞⟮I_hs, M; ℝ⟯) :
      gradientFun g (smoothScalarDirichletMul g ψ u).toFun x =
        ψ x • gradientFun g u.toFun x + u.toFun x • gradientFun g ψ x :=
    gradientFun_mul g (ψ.contMDiff.mdifferentiable (by simp) x)
      (u.smooth.mdifferentiable (by simp) x)
  have hgφ : gradientFun g (φ * φ) x =
      φ x • gradientFun g φ x + φ x • gradientFun g φ x :=
    gradientFun_mul g (φ.contMDiff.mdifferentiable (by simp) x)
      (φ.contMDiff.mdifferentiable (by simp) x)
  have hpos := SmoothRiemannianMetric_inner_self_nonneg g x
    (gradientFun g (smoothScalarDirichletMul g φ u).toFun x)
  rw [hg] at hpos
  rw [hg, ContMDiffMap.coe_mul, hgφ]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    Pi.mul_apply] at hpos ⊢
  have hsym := g.symm x (gradientFun g φ x) (gradientFun g u.toFun x)
  rw [hsym] at hpos
  have hb := mul_le_mul_of_nonneg_left (hφ x) (sq_nonneg (u.toFun x))
  nlinarith only [hpos, hb]

private theorem weighted_energy_lower_smooth (φ : C^∞⟮I_hs, M; ℝ⟯)
    (u : SmoothScalarDirichlet g) {C : ℝ}
    (hφ : ∀ x, g.inner x (gradientFun g φ x) (gradientFun g φ x) ≤ C * φ x ^ 2) :
    -(C * ‖smoothToLpDirichlet g (smoothScalarDirichletMul g φ u)‖ ^ 2) ≤
      ⟪smoothToH1ComplDirichlet g u,
        smoothToH1ComplDirichlet g (smoothScalarDirichletMul g (φ * φ) u)⟫_ℝ -
      ⟪smoothToLpDirichlet g u,
        smoothToLpDirichlet g (smoothScalarDirichletMul g (φ * φ) u)⟫_ℝ := by
  let v := smoothScalarDirichletMul g φ u
  let w := smoothScalarDirichletMul g (φ * φ) u
  have hinner : ⟪smoothToH1ComplDirichlet g u, smoothToH1ComplDirichlet g w⟫_ℝ =
      interiorSmoothScalarH1Inner u w :=
    inner_smoothToH1ComplInterior_smoothToH1ComplInterior u w
  rw [hinner, interiorSmoothScalarH1Inner_def, smoothToLp_inner, add_sub_cancel_left,
    ← real_inner_self_eq_norm_sq, smoothToLp_inner]
  have hi := integral_mono ((v.integrable_mul v).const_mul (-C))
    (u.integrable_inner_grad w) (fun x => by
      change -C * (v.toFun x * v.toFun x) ≤
        g.inner x (gradientFun g u.toFun x) (gradientFun g w.toFun x)
      simpa only [v, w, smoothScalarDirichletMul_toFun, neg_mul] using
        weighted_gradient_lower g φ u hφ x)
  rw [integral_const_mul] at hi
  simpa only [neg_mul] using hi

theorem dirichlet_weighted_energy_lower (φ : C^∞⟮I_hs, M; ℝ⟯)
    (u : H1ComplDirichlet g) {C : ℝ}
    (hφ : ∀ x, g.inner x (gradientFun g φ x) (gradientFun g φ x) ≤ C * φ x ^ 2) :
    -(C * ‖smoothMulLp g φ (H1ComplDirichletToLp g u)‖ ^ 2) ≤
      ⟪u, smoothMulH1ComplDirichlet g (φ * φ) u⟫_ℝ -
      ⟪H1ComplDirichletToLp g u,
        H1ComplDirichletToLp g (smoothMulH1ComplDirichlet g (φ * φ) u)⟫_ℝ := by
  refine (denseRange_smoothToH1ComplDirichlet g).induction_on u ?_ ?_
  · apply isClosed_le
    · exact (continuous_const.mul
        (((smoothMulLp g φ).continuous.comp (H1ComplDirichletToLp g).continuous).norm.pow 2)).neg
    · exact (continuous_id.inner (smoothMulH1ComplDirichlet g (φ * φ)).continuous).sub
        ((H1ComplDirichletToLp g).continuous.inner
          ((H1ComplDirichletToLp g).continuous.comp
            (smoothMulH1ComplDirichlet g (φ * φ)).continuous))
  · intro v
    rw [smoothMulH1ComplDirichlet_smoothToH1ComplDirichlet,
      H1ComplDirichletToLp_smoothToH1ComplDirichlet,
      H1ComplDirichletToLp_smoothToH1ComplDirichlet]
    have he : smoothMulLp g φ (smoothToLpDirichlet g v) =
        smoothToLpDirichlet g (smoothScalarDirichletMul g φ v) := by
      rw [← H1ComplDirichletToLp_smoothToH1ComplDirichlet,
        ← H1ComplDirichletToLp_smoothMulH1ComplDirichlet,
        smoothMulH1ComplDirichlet_smoothToH1ComplDirichlet,
        H1ComplDirichletToLp_smoothToH1ComplDirichlet]
    rw [he]
    exact weighted_energy_lower_smooth g φ v hφ


end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

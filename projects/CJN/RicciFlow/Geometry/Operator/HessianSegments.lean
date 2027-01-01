/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor
import RicciFlow.Analysis.Estimates.AffineInterpolation
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientSegments

/-! The full Hessian controls affine chord errors along genuine geodesics,
including the canonical complete-manifold minimizing segments. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The full metric Hessian norm controls evaluation on any two actual
tangent vectors. -/
theorem abs_hessFun_apply_le_sqrt_normSq (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) (v w : TangentSpace I x) :
    |hessFun g f x v w| ≤ Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) *
      (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) := by
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis g x
  have hb := abs_apply_le_sqrt_normSq0S g x 2 basis hON (hessTensorAt g f x)
    (vec2 (I := I) v w)
  simpa [Fin.prod_univ_two, vec2, hessTensorAt_apply] using hb

variable [I.Boundaryless] [T2Space M]

/-- Along an actual geodesic, the second derivative is bounded by the
metric Hessian norm times the squared speed. -/
theorem enorm_deriv2_comp_geodesic_le
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {t : ℝ} (hgeo : Geometry.Riemannian.Geodesic.HasGeodesicEquationAt (I := I) g γ t)
    (ht : γ t ∈ U) :
    ‖deriv (deriv (f ∘ γ)) t‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (normSq0S g (γ t) 2 (hessTensorAt g f (γ t)))) *
        ENNReal.ofReal (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) I γ t 1)) := by
  have he := Geometry.Riemannian.deriv2_geo_on_at g hU hf hγ hgeo ht
  change deriv (deriv (f ∘ γ)) t = _ at he
  rw [← ofReal_norm, Real.norm_eq_abs, he]
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hb := abs_hessFun_apply_le_sqrt_normSq g f (γ t)
    (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
  simpa only [← pow_two, Real.sq_sqrt (metric_inner_self_nonneg g _ _)] using hb

end RicciFlow.Geometry.Operator

namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Exponential

section Geodesic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The chord error of a smooth function along a genuine geodesic is
controlled by its full Hessian norm and the actual squared speed. -/
theorem enorm_sub_affine_geodesic_le_hessian
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hgeo : Geodesic.IsGeodesicOn (I := I) g γ (Icc (0 : ℝ) 1))
    (hpath : MapsTo γ (Icc (0 : ℝ) 1) U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖f (γ t) - ((1 - t) * f (γ 0) + t * f (γ 1))‖ₑ ≤
      2 * ∫⁻ s in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (normSq0S g (γ s) 2 (hessTensorAt g f (γ s)))) *
          ENNReal.ofReal (g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)
            (mfderiv 𝓘(ℝ, ℝ) I γ s 1)) := by
  have hc (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 2 (f ∘ γ) s := by
    have h : ContDiffAt ℝ ∞ (f ∘ γ) s := contMDiffAt_iff_contDiffAt.mp
      ((hf.contMDiffAt (hU.mem_nhds (hpath hs))).comp s hγ.contMDiffAt)
    exact h.of_le (by norm_num)
  apply (RicciFlow.Analysis.Estimates.enorm_sub_affineInterpolation_le_lintegral_deriv2 hc ht).trans
  apply mul_le_mul' le_rfl
  apply setLIntegral_mono' measurableSet_Icc
  intro s hs
  exact enorm_deriv2_comp_geodesic_le g hU hf hγ (hgeo s hs) (hpath hs)
end Geodesic

section Segments
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

/-- The canonical minimizing segment carries an actual Hessian bound for
its affine chord error, with the square of its true length. -/
theorem enorm_sub_affine_minJoin_le_hessian
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (x y : M) (hpath : MapsTo (minJoin g hEnorm x y) (Icc (0 : ℝ) 1) U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖f (minJoin g hEnorm x y t) - ((1 - t) * f x + t * f y)‖ₑ ≤
      2 * (riemannianEDist I x y) ^ 2 *
        ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
          (normSq0S g (minJoin g hEnorm x y s) 2 (hessTensorAt g f (minJoin g hEnorm x y s)))) := by
  have h := enorm_sub_affine_geodesic_le_hessian g hU hf
    (γ := minJoin g hEnorm x y)
    (intrinsicGeodesic_contMDiff g hEnorm x (minimizingVec g hEnorm x y))
    ((intrinsicGeodesic_isGeodesic g hEnorm x (minimizingVec g hEnorm x y)).isGeodesicOn _) hpath ht
  rw [minJoin_zero, minJoin_one] at h
  apply h.trans_eq
  rw [mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (riemannianEDist_ne_top (I := I) x y))]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro s _
  have hs := intrinsicGeodesic_speedSq_eq g hEnorm x (minimizingVec g hEnorm x y) s
  change g.inner (minJoin g hEnorm x y s)
    (mfderiv 𝓘(ℝ, ℝ) I (minJoin g hEnorm x y) s 1)
    (mfderiv 𝓘(ℝ, ℝ) I (minJoin g hEnorm x y) s 1) = _ at hs
  dsimp only
  rw [hs]
  have hlen := minimizingVec_len g hEnorm x y
  have hsq := Real.sq_sqrt (metric_inner_self_nonneg g x (minimizingVec g hEnorm x y))
  rw [hlen] at hsq
  rw [← hsq, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := I) x y), mul_comm]
end Segments
end RicciFlow.Geometry.Operator

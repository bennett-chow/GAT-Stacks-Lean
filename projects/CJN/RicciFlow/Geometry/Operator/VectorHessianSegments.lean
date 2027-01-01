/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.HessianSegments
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Linear

/-! Rank-independent Hessian bounds for the actual Euclidean coordinate
tuple along genuine geodesics and canonical minimizing segments. -/

open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology

namespace RicciFlow.Analysis.Estimates

private theorem deriv_apply_piLp {k : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin k)} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (j : Fin k) :
    deriv (fun s => f s j) x = deriv f x j := by
  exact ((PiLp.proj 2 (fun _ : Fin k => ℝ) j).hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv

private theorem deriv2_apply_piLp {k : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin k)} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (j : Fin k) :
    deriv (deriv (fun s => f s j)) x = deriv (deriv f) x j := by
  have hd : deriv (fun s => f s j) =ᶠ[𝓝 x] fun s => deriv f s j := by
    filter_upwards [hf.eventually (by norm_num)] with s hs
    exact deriv_apply_piLp (hs.differentiableAt (by norm_num)) j
  rw [hd.deriv_eq]
  exact deriv_apply_piLp
    ((hf.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)) j

end RicciFlow.Analysis.Estimates

noncomputable section
open Bundle Manifold
open scoped Manifold
namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual coordinate tuple has a rank-independent second derivative
bound by the square root of the sum of full Hessian energies. -/
theorem enorm_deriv2_tuple_comp_geodesic_le
    (g : SmoothRiemannianMetric I M) {k : ℕ} {u : Fin k → M → ℝ} {U : Set M}
    (hU : IsOpen U) (hu : ∀ j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u j) U)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {t : ℝ} (hgeo : Geodesic.HasGeodesicEquationAt (I := I) g γ t)
    (ht : γ t ∈ U) :
    ‖deriv (deriv (fun s => WithLp.toLp 2 (fun j => u j (γ s)))) t‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (∑ j, normSq0S g (γ t) 2 (hessTensorAt g (u j) (γ t)))) *
        ENNReal.ofReal (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) I γ t 1)) := by
  let F := fun s => (WithLp.toLp 2 (fun j => u j (γ s)) : EuclideanSpace ℝ (Fin k))
  have hc : ContDiffAt ℝ 2 F t := by
    apply contDiffAt_piLp'
    intro j
    have h : ContDiffAt ℝ ∞ (u j ∘ γ) t := contMDiffAt_iff_contDiffAt.mp
      (((hu j).contMDiffAt (hU.mem_nhds ht)).comp t hγ.contMDiffAt)
    exact h.of_le (by norm_num)
  have hspeed := metric_inner_self_nonneg g (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hspeed)).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Finset.sum_nonneg
    (fun j _ => normSq0S_nonneg g (γ t) 2 (hessTensorAt g (u j) (γ t)))), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [← RicciFlow.Analysis.Estimates.deriv2_apply_piLp hc j]
  have he := Geometry.Riemannian.deriv2_geo_on_at g hU (hu j) hγ hgeo ht
  change deriv (deriv (fun s => u j (γ s))) t = _ at he
  change (deriv (deriv (fun s => u j (γ s))) t) ^ 2 ≤ _
  rw [he]
  have hb := abs_hessFun_apply_le_sqrt_normSq g (u j) (γ t)
    (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
  rw [← pow_two, Real.sq_sqrt hspeed] at hb
  have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hspeed)).mpr hb
  simpa only [sq_abs, mul_pow, Real.sq_sqrt (normSq0S_nonneg g (γ t) 2
    (hessTensorAt g (u j) (γ t)))] using hsq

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
theorem enorm_sub_affine_geodesic_tuple_le_hessian
    (g : SmoothRiemannianMetric I M) {k : ℕ} {u : Fin k → M → ℝ} {U : Set M}
    (hU : IsOpen U) (hu : ∀ j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u j) U)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hgeo : Geodesic.IsGeodesicOn (I := I) g γ (Icc (0 : ℝ) 1))
    (hpath : MapsTo γ (Icc (0 : ℝ) 1) U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖WithLp.toLp 2 (fun j => u j (γ t)) -
      ((1 - t) • WithLp.toLp 2 (fun j => u j (γ 0)) + t • WithLp.toLp 2 (fun j => u j (γ 1)))‖ₑ ≤
      2 * ∫⁻ s in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt
          (∑ j, normSq0S g (γ s) 2 (hessTensorAt g (u j) (γ s)))) *
          ENNReal.ofReal (g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)
            (mfderiv 𝓘(ℝ, ℝ) I γ s 1)) := by
  have hc (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ 2
        (fun z => (WithLp.toLp 2 (fun j => u j (γ z)) : EuclideanSpace ℝ (Fin k))) s := by
    apply contDiffAt_piLp'
    intro j
    have h : ContDiffAt ℝ ∞ (u j ∘ γ) s := contMDiffAt_iff_contDiffAt.mp
      (((hu j).contMDiffAt (hU.mem_nhds (hpath hs))).comp s hγ.contMDiffAt)
    exact h.of_le (by norm_num)
  apply (RicciFlow.Analysis.Estimates.enorm_sub_affineInterpolation_le_lintegral_deriv2 hc ht).trans
  apply mul_le_mul' le_rfl
  apply setLIntegral_mono' measurableSet_Icc
  intro s hs
  exact enorm_deriv2_tuple_comp_geodesic_le g hU hu hγ (hgeo s hs) (hpath hs)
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
theorem enorm_sub_affine_minJoin_tuple_le_hessian
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {k : ℕ} {u : Fin k → M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ∀ j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u j) U)
    (x y : M) (hpath : MapsTo (minJoin g hEnorm x y) (Icc (0 : ℝ) 1) U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖WithLp.toLp 2 (fun j => u j (minJoin g hEnorm x y t)) -
      ((1 - t) • WithLp.toLp 2 (fun j => u j x) + t • WithLp.toLp 2 (fun j => u j y))‖ₑ ≤
      2 * (riemannianEDist I x y) ^ 2 *
        ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
          (∑ j, normSq0S g (minJoin g hEnorm x y s) 2
            (hessTensorAt g (u j) (minJoin g hEnorm x y s)))) := by
  have h := enorm_sub_affine_geodesic_tuple_le_hessian g hU hu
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

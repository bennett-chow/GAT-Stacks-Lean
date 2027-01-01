/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianMinJoinVariation
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift

/-! Quadratic Taylor control on unit-parameter minimizing segments by the radial Hessian defect. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Geodesic Geometry.Riemannian.Exponential
open Geometry.Riemannian.VolumeComparison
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


/-- The derivative at the terminal point of a segment has the quadratic Taylor
correction given by the squared distance. Its error is controlled by the integral
of the intrinsic norm of Hess f − 2g along this same segment. -/
theorem enorm_deriv_minJoin_sub_quadratic_increment (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm g) {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (x y : M)
    (hpath : MapsTo (minJoin g hg x y) (Icc (0 : ℝ) 1) U) :
    ‖deriv (f ∘ minJoin g hg x y) 1 - (f y - f x + (riemannianEDist I x y).toReal ^ 2)‖ₑ ≤
      (riemannianEDist I x y) ^ 2 * ∫⁻ t in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hg x y t) 2
          (hessTensorAt g f (minJoin g hg x y t) -
            (2 : ℝ) • metricTensor0S g (minJoin g hg x y t)))) := by
  let γ := minJoin g hg x y
  let L := (riemannianEDist I x y).toReal
  let F := f ∘ γ
  let P := fun z : ℝ => F z - L ^ 2 * z ^ 2
  let K := fun z : ℝ => deriv F z - 2 * L ^ 2 * z
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := intrinsicGeodesic_contMDiff g hg x (minimizingVec g hg x y)
  have hpre : IsOpen (γ ⁻¹' U) := hU.preimage hγ.continuous
  have hF : ContDiffOn ℝ ∞ F (γ ⁻¹' U) :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp hγ.contMDiffOn (fun _ h => h))
  have hdF : ContDiffOn ℝ 1 (deriv F) (γ ⁻¹' U) := hF.deriv_of_isOpen hpre (by simp)
  have hP : ContDiffOn ℝ ∞ P (γ ⁻¹' U) :=
    hF.sub (contDiffOn_const.mul (contDiffOn_id.pow 2))
  have hK : ContDiffOn ℝ 1 K (γ ⁻¹' U) :=
    (hdF.of_le (by simp)).sub (contDiffOn_const.mul contDiffOn_id)
  obtain ⟨s, hs, hmean⟩ := exists_deriv_eq_slope P zero_lt_one (hP.continuousOn.mono hpath)
    ((hP.differentiableOn (by simp)).mono (Ioo_subset_Icc_self.trans hpath))
  have hsU := hpath (Ioo_subset_Icc_self hs)
  have hD : HasDerivAt P (K s) s := by
    have h := ((hF.contDiffAt (hpre.mem_nhds hsU)).differentiableAt (by simp)).hasDerivAt.sub
      (((hasDerivAt_id s).pow 2).const_mul (L^2))
    convert h using 1
    · rfl
    · dsimp [K]; ring
  rw [hD.deriv] at hmean
  simp only [P, F, Function.comp_apply, γ, minJoin_one, minJoin_zero, one_pow, zero_pow
    (by decide : 2 ≠ 0), mul_zero, mul_one, sub_zero, div_one] at hmean
  have hleft : deriv F 1 - (f y - f x + L ^ 2) = K 1 - K s := by
    rw [hmean]
    dsimp only [K]
    ring
  change ‖deriv F 1 - (f y - f x + L ^ 2)‖ₑ ≤ _
  rw [hleft]
  have hsub : Icc s 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs.1.le le_rfl
  apply (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (hK.mono (hsub.trans hpath)) hs.2.le).trans
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (riemannianEDist_ne_top (I := I) x y))]
  apply le_trans _ (lintegral_mono_set hsub)
  apply setLIntegral_mono' measurableSet_Icc
  intro z hz
  have hzU := hpath (hsub hz)
  have hsecond := deriv2_comp_geo_on g hU hf hγ
    (intrinsicGeodesic_isGeodesic g hg x (minimizingVec g hg x y)) hzU
  let V := mfderiv 𝓘(ℝ, ℝ) I γ z 1
  change deriv (deriv F) z = hessFun g f (γ z) V V at hsecond
  have hspeed : g.inner (γ z) V V = L ^ 2 := by
    have h := congrArg (fun a : ℝ => a ^ 2) (minimizingVec_len g hg x y)
    rw [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] at h
    exact (intrinsicGeodesic_speedSq_eq g hg x (minimizingVec g hg x y) z).trans h
  have hder : deriv K z = hessFun g f (γ z) V V - 2 * L ^ 2 := by
    have h := ((hdF.contDiffAt (hpre.mem_nhds hzU)).differentiableAt (by simp)).hasDerivAt.sub
      ((hasDerivAt_id z).const_mul (2*L^2))
    simpa only [K, id_eq, mul_one, hsecond] using! h.deriv
  let T := hessTensorAt g f (γ z) - (2 : ℝ) • metricTensor0S g (γ z)
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis g (γ z)
  have hb := abs_apply_le_sqrt_normSq0S g (γ z) 2 basis hON T
    (Geometry.Curvature.vec2 (I := I) V V)
  have hv : |hessFun g f (γ z) V V - 2 * L ^ 2| ≤ Real.sqrt (normSq0S g (γ z) 2 T) * L ^ 2 := by
    simpa [T, sub_apply, smul_apply,
      hessTensorAt_apply, metricTensor0S_apply, Fin.prod_univ_two, Geometry.Curvature.vec2,
      hspeed, smul_eq_mul, ← sq, Real.sq_sqrt (sq_nonneg L)] using hb
  rw [hder, ← ofReal_norm, Real.norm_eq_abs]
  apply (ENNReal.ofReal_le_ofReal hv).trans_eq
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := I) x y), mul_comm]

end DifferentialGeometry

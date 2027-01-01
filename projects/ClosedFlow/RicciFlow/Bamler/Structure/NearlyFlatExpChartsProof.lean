/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatDevelopingChartsProof
import RicciFlow.Analysis.Calculus.ConvexJetInterpolation
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.FiniteNormalCharts
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.LocalJacobi
import DifferentialGeometry.Geometry.Metric.Completeness

/-! # Exponential charts of nearly flat slices

Proof of `NearlyFlatExpChartsStatement` (child 2 of `CentredPastFlatDevelopingChartsProof.lean`).
The chart is `χᵢ = exp_{pᵢ} ∘ ιᵢ`, the intrinsic framed exponential of the closed slice
`(Mᵢ, g(Tᵢ))` precomposed with a linear isometry `ℝ⁴ ≃ E`; it is smooth on all of `ℝ⁴`, centred,
and `d(pᵢ, χᵢ x) ≤ ‖x‖` along the radial geodesic. Injectivity is never used.

The convergence `χᵢ^* g(Tᵢ) → δ` in `C^∞_loc` is the interpolation
`eventually_norm_iteratedFDeriv_le_of_convex` on the closed ball `B̄(0, R) ⊆ E` of:

* uniform bounds on every derivative of the normal-coordinate coefficients, from the local
  Jacobi-jet bounds `intrinsic_frame_metric_iterated_fderiv_norm_le_local_order` with the
  bounds `|∇^k Rm| ≤ 1` on `B(pᵢ, R)`;
* `C⁰` convergence: the Grönwall comparison `intrinsicJacobi_bounds` for Jacobi fields along the
  radial geodesics gives `|g_z(v, v) - |v|²| ≤ 6 √n K |z|² |v|²` when `|Rm| ≤ K` on `B(pᵢ, R)`
  and `√n K |z|² ≤ 1/2`; polarization bounds the operator norm (`opNorm_le_of_symm_diag`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
namespace NearlyFlatExp

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## Polarization -/

/-- A symmetric bilinear form with `|B(v, v)| ≤ c |v|²` has operator norm at most `c`. -/
theorem opNorm_le_of_symm_diag {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hB : ∀ v w, B v w = B w v) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ v, |B v v| ≤ c * ‖v‖ ^ 2) : ‖B‖ ≤ c := by
  have hunit : ∀ v w : F, ‖v‖ = 1 → ‖w‖ = 1 → |B v w| ≤ c := by
    intro v w hv hw
    have hid : 4 * B v w = B (v + w) (v + w) - B (v - w) (v - w) := by
      simp only [map_add, map_sub, add_apply,
        sub_apply]
      rw [hB w v]
      ring
    have hpar : ‖v + w‖ ^ 2 + ‖v - w‖ ^ 2 = 4 := by
      rw [norm_add_sq_real, norm_sub_sq_real, hv, hw]
      ring
    have h4 : |4 * B v w| ≤ 4 * c := by
      rw [hid]
      calc |B (v + w) (v + w) - B (v - w) (v - w)|
          ≤ |B (v + w) (v + w)| + |B (v - w) (v - w)| := abs_sub _ _
        _ ≤ c * ‖v + w‖ ^ 2 + c * ‖v - w‖ ^ 2 := add_le_add (hd _) (hd _)
        _ = 4 * c := by rw [← mul_add, hpar]; ring
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4
    linarith
  refine ContinuousLinearMap.opNorm_le_bound₂ B hc fun v w => ?_
  rw [Real.norm_eq_abs]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have ha : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hb : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hv' : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha.ne']
  have hw' : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb.ne']
  have heq : B v w = ‖v‖ * ‖w‖ * B (‖v‖⁻¹ • v) (‖w‖⁻¹ • w) := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp
  rw [heq, abs_mul, abs_of_nonneg (by positivity)]
  calc ‖v‖ * ‖w‖ * |B (‖v‖⁻¹ • v) (‖w‖⁻¹ • w)| ≤ ‖v‖ * ‖w‖ * c :=
        mul_le_mul_of_nonneg_left (hunit _ _ hv' hw') (by positivity)
    _ = c * ‖v‖ * ‖w‖ := by ring

/-- The inner product of `E` as a real bilinear form. -/
def innerE (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ :=
  innerSL ℝ

theorem innerE_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v w : E) :
    innerE E v w = inner ℝ v w :=
  rfl

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The normal-coordinate metric on a complete manifold -/

/-- **`C⁰` comparison on the diagonal.** If `|Rm| ≤ K` on `B(p, R)`, `|z| < R` and
`A = √n K |z|² ≤ 1/2`, the normal-coordinate metric satisfies `|g_z(v, v) - |v|²| ≤ 6 A |v|²`
(Grönwall comparison of the Jacobi field `J(1) = d exp_p(z) v` with `t v`). -/
theorem intrinsicFrameMetric_diag_sub_le [NeZero (Module.finrank ℝ E)]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm (I := 𝓘(ℝ, E)) g)
    (p : M) {R K : ℝ} (hK : 0 ≤ K)
    (hRm : ∀ y : M, riemannianEDist 𝓘(ℝ, E) p y < ENNReal.ofReal R →
      Real.sqrt (Tensor0SBundle.normSq0S (I := 𝓘(ℝ, E)) g y 4
        (metricRm04At (I := 𝓘(ℝ, E)) g y)) ≤ K)
    {z : E} (hz : ‖z‖ < R)
    (hsmall : Real.sqrt (Module.finrank ℝ E : ℝ) * K * ‖z‖ ^ 2 ≤ 1 / 2) (v : E) :
    |intrinsicFrameMetric (I := 𝓘(ℝ, E)) g hEnorm p z v v - ‖v‖ ^ 2| ≤
      6 * (Real.sqrt (Module.finrank ℝ E : ℝ) * K * ‖z‖ ^ 2) * ‖v‖ ^ 2 := by
  let u : TangentSpace 𝓘(ℝ, E) p := normalFrame (I := 𝓘(ℝ, E)) g p z
  let w : TangentSpace 𝓘(ℝ, E) p := normalFrame (I := 𝓘(ℝ, E)) g p v
  let A : ℝ := Real.sqrt (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * K * g.inner p u u
  have hAeq : A = Real.sqrt (Module.finrank ℝ E : ℝ) * K * ‖z‖ ^ 2 := by
    simp only [A, u, normalFrame_normSq, Fintype.card_fin]
  have hA : 0 ≤ A := by rw [hAeq]; positivity
  have hA2 : A ≤ 1 / 2 := hAeq ▸ hsmall
  have hODE := intrinsicJacobi_ode (I := 𝓘(ℝ, E)) g hEnorm p u w hK
    (intrinsicRm04Bound_of_ball (I := 𝓘(ℝ, E)) g hEnorm p hRm hz)
  obtain ⟨hupper, hlower⟩ := intrinsicJacobi_bounds (I := 𝓘(ℝ, E)) g hEnorm p u w
    hA zero_lt_one (by simpa only [A] using hODE)
  have hupper1 := hupper 1 (by norm_num)
  have hlower1 := hlower 1 (by norm_num)
  have hwNorm : Real.sqrt (g.inner p w w) = ‖v‖ := by
    simpa only [w] using normalFrame_sqrt (I := 𝓘(ℝ, E)) g p v
  simp only [one_mul, hwNorm] at hupper1 hlower1
  have hmax : max A 1 = 1 := max_eq_right (by linarith)
  have hgron : gronwallBound 0 (max A 1) (A * ‖v‖) 1 = ‖v‖ * (A * (Real.exp 1 - 1)) := by
    rw [mul_comm A ‖v‖, gronwallBound_zero_mul_eps, hmax,
      gronwallBound_of_K_ne_0 one_ne_zero]
    simp only [zero_mul, zero_add, div_one, mul_one]
  rw [hgron] at hupper1 hlower1
  have he1 := Real.exp_one_lt_d9
  have he2 := Real.exp_one_gt_d9
  set γ : ℝ := A * (Real.exp 1 - 1) with hγ
  have hγ0 : 0 ≤ γ := mul_nonneg hA (by linarith)
  have hγ2 : γ ≤ 2 * A := by rw [hγ]; nlinarith
  have hγ1 : γ ≤ 1 := by linarith
  let q : M := intrinsicGeodesic (I := 𝓘(ℝ, E)) g hEnorm p u 1
  let J : TangentSpace 𝓘(ℝ, E) q := intrinsicJacobi (I := 𝓘(ℝ, E)) g hEnorm p u w 1
  have hup : Real.sqrt (g.inner q J J) ≤ ‖v‖ + ‖v‖ * γ := hupper1
  have hlo : ‖v‖ - ‖v‖ * γ ≤ Real.sqrt (g.inner q J J) := hlower1
  have hnn : 0 ≤ g.inner q J J := metric_inner_self_nonneg g q J
  have hmetric : intrinsicFrameMetric (I := 𝓘(ℝ, E)) g hEnorm p z v v = g.inner q J J := by
    rw [intrinsic_metric_jacobi (I := 𝓘(ℝ, E)) g hEnorm p z v v]
    dsimp only [q, J, u, w, intrinsicFramedExp, expMapIntrinsic]
    rw [intrinsicFrameCLM_apply]
    rfl
  rw [hmetric, ← Real.sq_sqrt hnn, ← hAeq]
  set s := Real.sqrt (g.inner q J J) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
  have h1 : s ^ 2 ≤ (‖v‖ + ‖v‖ * γ) ^ 2 := pow_le_pow_left₀ hs0 hup 2
  have h2 : (‖v‖ - ‖v‖ * γ) ^ 2 ≤ s ^ 2 :=
    pow_le_pow_left₀ (by nlinarith [mul_nonneg hv0 (sub_nonneg.2 hγ1)]) hlo 2
  have h3 : 0 ≤ ‖v‖ ^ 2 * γ * (1 - γ) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hγ0) (sub_nonneg.2 hγ1)
  have h4 : ‖v‖ ^ 2 * γ ≤ ‖v‖ ^ 2 * (2 * A) := mul_le_mul_of_nonneg_left hγ2 (sq_nonneg _)
  have h5 : 0 ≤ ‖v‖ ^ 2 * γ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h6 : 0 ≤ ‖v‖ ^ 2 * A := mul_nonneg (sq_nonneg _) hA
  rw [abs_le]
  constructor <;> nlinarith

/-- **`C⁰` comparison of the coefficients.** Under the hypotheses of
`intrinsicFrameMetric_diag_sub_le`, with `|Rm|` read as `curvDerivNorm 0`,
`‖g_z - ⟪·,·⟫‖ ≤ 6 √n K |z|²`. -/
theorem intrinsicFrameMetric_sub_innerSL_le [NeZero (Module.finrank ℝ E)]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R K : ℝ} (hK : 0 ≤ K)
    (hRm : ∀ y : M, riemannianEDist 𝓘(ℝ, E) p y < ENNReal.ofReal R →
      curvDerivNorm (I := 𝓘(ℝ, E)) 0 g y ≤ K)
    {z : E} (hz : ‖z‖ < R)
    (hsmall : Real.sqrt (Module.finrank ℝ E : ℝ) * K * ‖z‖ ^ 2 ≤ 1 / 2) :
    ‖intrinsicFrameMetric (I := 𝓘(ℝ, E)) g hEnorm p z - innerE E‖ ≤
      6 * (Real.sqrt (Module.finrank ℝ E : ℝ) * K * ‖z‖ ^ 2) := by
  have hRm' : ∀ y : M, riemannianEDist 𝓘(ℝ, E) p y < ENNReal.ofReal R →
      Real.sqrt (Tensor0SBundle.normSq0S (I := 𝓘(ℝ, E)) g y 4
        (metricRm04At (I := 𝓘(ℝ, E)) g y)) ≤ K := by
    intro y hy
    have h0 : curvCovDeriv (I := 𝓘(ℝ, E)) (M := M) g 0 =
        metricRm04 (I := 𝓘(ℝ, E)) (M := M) g := rfl
    have hb := hRm y hy
    rw [curvDerivNorm, curvDerivNormSq, h0, metricRm04_apply] at hb
    exact hb
  refine opNorm_le_of_symm_diag _ (fun v w => ?_) (by positivity) (fun v => ?_)
  · simp only [sub_apply, innerE_apply]
    rw [intrinsicFrameMetric_apply, intrinsicFrameMetric_apply, g.symm, real_inner_comm]
  · simp only [sub_apply, innerE_apply, real_inner_self_eq_norm_sq]
    exact intrinsicFrameMetric_diag_sub_le g hEnorm p hK hRm' hz hsmall v

/-- The radial geodesic gives `d(p, exp_p(z)) ≤ |z|`. -/
theorem intrinsicFramedExp_edist_le [NeZero (Module.finrank ℝ E)]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm (I := 𝓘(ℝ, E)) g)
    (p : M) (z : E) :
    riemannianEDist 𝓘(ℝ, E) p (intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p z) ≤
      ENNReal.ofReal ‖z‖ := by
  have hdist := intrinsicGeodesic_riemannianEDist_le (I := 𝓘(ℝ, E)) g hEnorm p
    (normalFrame (I := 𝓘(ℝ, E)) g p z) (s := (0 : ℝ)) (t := (1 : ℝ)) zero_le_one
  change riemannianEDist 𝓘(ℝ, E) p
    (expMapIntrinsic (I := 𝓘(ℝ, E)) g hEnorm p (normalFrame (I := 𝓘(ℝ, E)) g p z)) ≤ _
  simpa only [intrinsicGeodesic_zero, ← expMapIntrinsic_def, normalFrame_sqrt, sub_zero,
    mul_one] using hdist

/-- **The chart metric through a linear isometry.** For `χ = exp_p ∘ L`, every derivative of
`z ↦ g(dχ v, dχ w) - ⟪v, w⟫` at `x` is bounded, for `|v|, |w| ≤ 1`, by the same derivative of
the normal-coordinate coefficients `g_y - ⟪·,·⟫` at `L x`. -/
theorem chart_iteratedFDeriv_le [NeZero (Module.finrank ℝ E)]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (L : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] E) (m : ℕ)
    (x v w : EuclideanSpace ℝ (Fin 4)) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖iteratedFDeriv ℝ m (fun z => g.inner (intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p (L z))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E)
          (fun z => intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p (L z)) z v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E)
          (fun z => intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p (L z)) z w) -
        inner ℝ v w) x‖ ≤
      ‖iteratedFDeriv ℝ m
        (fun y => intrinsicFrameMetric (I := 𝓘(ℝ, E)) g hEnorm p y - innerE E) (L x)‖ := by
  have hsm := intrinsicFrame_smooth (I := 𝓘(ℝ, E)) g hEnorm p
  have hder : ∀ z u : EuclideanSpace ℝ (Fin 4),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E)
          (fun z => intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p (L z)) z u =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p) (L z)
          (L u) := by
    intro z u
    have hF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E)
        (intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p) (L z) :=
      hsm.mdifferentiableAt (by simp)
    have hL : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E)
        (L : EuclideanSpace ℝ (Fin 4) → E) z (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] E) :=
      L.hasFDerivAt.hasMFDerivAt
    have h := mfderiv_comp_apply z hF hL.mdifferentiableAt u
    rw [hL.mfderiv] at h
    exact h
  set Φ : E → E →L[ℝ] E →L[ℝ] ℝ :=
    fun y => intrinsicFrameMetric (I := 𝓘(ℝ, E)) g hEnorm p y - innerE E with hΦ
  have hfun : (fun z => g.inner (intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p (L z))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E)
          (fun z => intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p (L z)) z v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E)
          (fun z => intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p (L z)) z w) -
        inner ℝ v w) = (fun y => Φ y (L v) (L w)) ∘ L := by
    funext z
    rw [Function.comp_apply, hΦ]
    simp only [sub_apply, innerE_apply, L.inner_map_map]
    rw [intrinsicFrameMetric_apply, hder z v, hder z w]
  have hΦs : ContDiff ℝ ∞ Φ :=
    (contDiff_intrinsicFrameMetric (I := 𝓘(ℝ, E)) g hEnorm p).sub contDiff_const
  rw [hfun, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  have hΦv : ContDiff ℝ ∞ (fun y => Φ y (L v)) := hΦs.clm_apply contDiff_const
  calc ‖iteratedFDeriv ℝ m (fun y => Φ y (L v) (L w)) (L x)‖
      ≤ ‖L w‖ * ‖iteratedFDeriv ℝ m (fun y => Φ y (L v)) (L x)‖ :=
        norm_iteratedFDeriv_clm_apply_const (contDiff_infty.1 hΦv m).contDiffAt le_rfl
    _ ≤ 1 * (‖L v‖ * ‖iteratedFDeriv ℝ m Φ (L x)‖) := by
        rw [L.norm_map]
        exact mul_le_mul hw
          (norm_iteratedFDeriv_clm_apply_const (contDiff_infty.1 hΦs m).contDiffAt le_rfl)
          (norm_nonneg _) zero_le_one
    _ ≤ ‖iteratedFDeriv ℝ m Φ (L x)‖ := by
        rw [one_mul, L.norm_map]
        exact mul_le_of_le_one_left (norm_nonneg _) hv

/-! ## Pointed complete manifolds -/

/-- The metric of a pointed complete manifold read in the intrinsic framed exponential
chart at its basepoint. -/
def pointedFrameMetric [NeZero (Module.finrank ℝ E)]
    (P : PointedRiemannianManifold.{u, uE, uE} (I := 𝓘(ℝ, E)))
    (hc : MetricComplete P) : E → E →L[ℝ] E →L[ℝ] ℝ :=
  letI : TopologicalSpace P.M := P.topology
  letI : ChartedSpace E P.M := P.charted
  letI : IsManifold 𝓘(ℝ, E) ∞ P.M := P.smooth
  letI : IsManifold 𝓘(ℝ, E) 1 P.M :=
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := P.M) (n := ∞) (by decide)
  letI : SigmaCompactSpace P.M := P.sigmaCompact
  letI : T2Space P.M := P.t2
  letI : T2Space (TangentBundle 𝓘(ℝ, E) P.M) := P.t2TangentBundle
  letI : RiemannianBundle (fun y : P.M => TangentSpace 𝓘(ℝ, E) y) :=
    P.riemBundle (I := 𝓘(ℝ, E))
  letI : (y : P.M) → InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) y) :=
    P.riemInner (I := 𝓘(ℝ, E))
  letI : IsContinuousRiemannianBundle E (fun y : P.M => TangentSpace 𝓘(ℝ, E) y) :=
    P.riemBundle_cont (I := 𝓘(ℝ, E))
  letI : EMetricSpace P.M := P.emetricSpace (I := 𝓘(ℝ, E))
  letI : CompleteSpace P.M := MetricComplete.complete (I := 𝓘(ℝ, E)) P hc
  intrinsicFrameMetric (I := 𝓘(ℝ, E)) P.metric
    (fun y v => by
      with_unfolding_all
        exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) P.metric y v)
    P.basepoint

/-- The intrinsic framed exponential of a pointed complete manifold at its basepoint. -/
def pointedExp [NeZero (Module.finrank ℝ E)]
    (P : PointedRiemannianManifold.{u, uE, uE} (I := 𝓘(ℝ, E)))
    (hc : MetricComplete P) : E → P.M :=
  letI : TopologicalSpace P.M := P.topology
  letI : ChartedSpace E P.M := P.charted
  letI : IsManifold 𝓘(ℝ, E) ∞ P.M := P.smooth
  letI : IsManifold 𝓘(ℝ, E) 1 P.M :=
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := P.M) (n := ∞) (by decide)
  letI : SigmaCompactSpace P.M := P.sigmaCompact
  letI : T2Space P.M := P.t2
  letI : T2Space (TangentBundle 𝓘(ℝ, E) P.M) := P.t2TangentBundle
  letI : RiemannianBundle (fun y : P.M => TangentSpace 𝓘(ℝ, E) y) :=
    P.riemBundle (I := 𝓘(ℝ, E))
  letI : (y : P.M) → InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) y) :=
    P.riemInner (I := 𝓘(ℝ, E))
  letI : IsContinuousRiemannianBundle E (fun y : P.M => TangentSpace 𝓘(ℝ, E) y) :=
    P.riemBundle_cont (I := 𝓘(ℝ, E))
  letI : EMetricSpace P.M := P.emetricSpace (I := 𝓘(ℝ, E))
  letI : CompleteSpace P.M := MetricComplete.complete (I := 𝓘(ℝ, E)) P hc
  intrinsicFramedExp (I := 𝓘(ℝ, E)) P.metric
    (fun y v => by
      with_unfolding_all
        exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) P.metric y v)
    P.basepoint

/-- Smoothness of the pointed normal-coordinate coefficients. -/
theorem contDiff_pointedFrameMetric [NeZero (Module.finrank ℝ E)]
    (P : PointedRiemannianManifold.{u, uE, uE} (I := 𝓘(ℝ, E))) (hc : MetricComplete P) :
    ContDiff ℝ ∞ (pointedFrameMetric P hc) := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace E P.M := P.charted
  let _ : IsManifold 𝓘(ℝ, E) ∞ P.M := P.smooth
  let _ : IsManifold 𝓘(ℝ, E) 1 P.M :=
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle 𝓘(ℝ, E) P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun y : P.M => TangentSpace 𝓘(ℝ, E) y) :=
    P.riemBundle (I := 𝓘(ℝ, E))
  let _ : (y : P.M) → InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) y) :=
    P.riemInner (I := 𝓘(ℝ, E))
  let _ : IsContinuousRiemannianBundle E (fun y : P.M => TangentSpace 𝓘(ℝ, E) y) :=
    P.riemBundle_cont (I := 𝓘(ℝ, E))
  let _ : EMetricSpace P.M := P.emetricSpace (I := 𝓘(ℝ, E))
  let _ : CompleteSpace P.M := MetricComplete.complete (I := 𝓘(ℝ, E)) P hc
  have hEnorm : IsMetricNorm (I := 𝓘(ℝ, E)) P.metric := fun y v => by
    with_unfolding_all
      exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) P.metric y v
  exact contDiff_intrinsicFrameMetric (I := 𝓘(ℝ, E)) P.metric hEnorm P.basepoint

/-- **Uniform jet bounds** from `|∇^k Rm| ≤ C k` on `B̄(p, A)`, `k ≤ N` (the local Jacobi-jet
bounds of the Cheeger–Gromov normal coordinates). -/
theorem pointedFrameMetric_jet_le [NeZero (Module.finrank ℝ E)]
    (P : PointedRiemannianManifold.{u, uE, uE} (I := 𝓘(ℝ, E))) (hc : MetricComplete P)
    (hconn : @ConnectedSpace P.M P.topology) {A : ℝ} (N : ℕ) (C : ℕ → ℝ)
    (hC : ∀ k, 0 ≤ C k)
    (hN : ∀ k, k ≤ N → HasLocalCurvDerivBound (I := 𝓘(ℝ, E)) P P.basepoint A k (C k))
    (z : E) (n : ℕ) {U : ℝ} (hAU : U ≤ A) (hzU : ‖z‖ ≤ U) (hnN : n + 1 ≤ N) :
    ‖iteratedFDeriv ℝ n (pointedFrameMetric P hc) z‖ ≤
      ContinuousMultilinearMap.polarConst n * (2 * (2 ^ n * jacobiJetBound C U 1 n ^ 2)) :=
  intrinsic_frame_metric_iterated_fderiv_norm_le_local_order (I := 𝓘(ℝ, E)) P hc hconn
    P.basepoint N C hC hN z n U hAU hzU hnN (contDiff_pointedFrameMetric P hc).contDiffAt

/-- `C⁰` comparison for the pointed coefficients, from `|Rm| ≤ K` on `B̄(p, R)`. -/
theorem pointedFrameMetric_sub_innerE_le [NeZero (Module.finrank ℝ E)]
    (P : PointedRiemannianManifold.{u, uE, uE} (I := 𝓘(ℝ, E))) (hc : MetricComplete P)
    {R K : ℝ} (hK : 0 ≤ K)
    (hRm : HasLocalCurvDerivBound (I := 𝓘(ℝ, E)) P P.basepoint R 0 K) {z : E} (hz : ‖z‖ < R)
    (hsmall : Real.sqrt (Module.finrank ℝ E : ℝ) * K * ‖z‖ ^ 2 ≤ 1 / 2) :
    ‖pointedFrameMetric P hc z - innerE E‖ ≤
      6 * (Real.sqrt (Module.finrank ℝ E : ℝ) * K * ‖z‖ ^ 2) := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace E P.M := P.charted
  let _ : IsManifold 𝓘(ℝ, E) ∞ P.M := P.smooth
  let _ : IsManifold 𝓘(ℝ, E) 1 P.M :=
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle 𝓘(ℝ, E) P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun y : P.M => TangentSpace 𝓘(ℝ, E) y) :=
    P.riemBundle (I := 𝓘(ℝ, E))
  let _ : (y : P.M) → InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) y) :=
    P.riemInner (I := 𝓘(ℝ, E))
  let _ : IsContinuousRiemannianBundle E (fun y : P.M => TangentSpace 𝓘(ℝ, E) y) :=
    P.riemBundle_cont (I := 𝓘(ℝ, E))
  let _ : EMetricSpace P.M := P.emetricSpace (I := 𝓘(ℝ, E))
  let _ : CompleteSpace P.M := MetricComplete.complete (I := 𝓘(ℝ, E)) P hc
  have hEnorm : IsMetricNorm (I := 𝓘(ℝ, E)) P.metric := fun y v => by
    with_unfolding_all
      exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) P.metric y v
  exact intrinsicFrameMetric_sub_innerSL_le P.metric hEnorm P.basepoint hK
    (fun y hy => hRm y hy.le) hz hsmall

/-- The pointed exponential is smooth on all of `E`. -/
theorem pointedExp_contMDiff [NeZero (Module.finrank ℝ E)]
    (P : PointedRiemannianManifold.{u, uE, uE} (I := 𝓘(ℝ, E))) (hc : MetricComplete P) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace E P.M := P.charted
    letI : IsManifold 𝓘(ℝ, E) ∞ P.M := P.smooth
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (pointedExp P hc) := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace E P.M := P.charted
  let _ : IsManifold 𝓘(ℝ, E) ∞ P.M := P.smooth
  let _ : IsManifold 𝓘(ℝ, E) 1 P.M :=
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle 𝓘(ℝ, E) P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun y : P.M => TangentSpace 𝓘(ℝ, E) y) :=
    P.riemBundle (I := 𝓘(ℝ, E))
  let _ : (y : P.M) → InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) y) :=
    P.riemInner (I := 𝓘(ℝ, E))
  let _ : IsContinuousRiemannianBundle E (fun y : P.M => TangentSpace 𝓘(ℝ, E) y) :=
    P.riemBundle_cont (I := 𝓘(ℝ, E))
  let _ : EMetricSpace P.M := P.emetricSpace (I := 𝓘(ℝ, E))
  let _ : CompleteSpace P.M := MetricComplete.complete (I := 𝓘(ℝ, E)) P hc
  have hEnorm : IsMetricNorm (I := 𝓘(ℝ, E)) P.metric := fun y v => by
    with_unfolding_all
      exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) P.metric y v
  exact intrinsicFrame_smooth (I := 𝓘(ℝ, E)) P.metric hEnorm P.basepoint

/-- The pointed exponential is centred. -/
theorem pointedExp_zero [NeZero (Module.finrank ℝ E)]
    (P : PointedRiemannianManifold.{u, uE, uE} (I := 𝓘(ℝ, E))) (hc : MetricComplete P) :
    pointedExp P hc 0 = P.basepoint := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace E P.M := P.charted
  let _ : IsManifold 𝓘(ℝ, E) ∞ P.M := P.smooth
  let _ : IsManifold 𝓘(ℝ, E) 1 P.M :=
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle 𝓘(ℝ, E) P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun y : P.M => TangentSpace 𝓘(ℝ, E) y) :=
    P.riemBundle (I := 𝓘(ℝ, E))
  let _ : (y : P.M) → InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) y) :=
    P.riemInner (I := 𝓘(ℝ, E))
  let _ : IsContinuousRiemannianBundle E (fun y : P.M => TangentSpace 𝓘(ℝ, E) y) :=
    P.riemBundle_cont (I := 𝓘(ℝ, E))
  let _ : EMetricSpace P.M := P.emetricSpace (I := 𝓘(ℝ, E))
  let _ : CompleteSpace P.M := MetricComplete.complete (I := 𝓘(ℝ, E)) P hc
  have hEnorm : IsMetricNorm (I := 𝓘(ℝ, E)) P.metric := fun y v => by
    with_unfolding_all
      exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) P.metric y v
  exact intrinsicFrame_zero (I := 𝓘(ℝ, E)) P.metric hEnorm P.basepoint

/-- The pointed exponential is `1`-Lipschitz from the origin. -/
theorem pointedExp_edist_le [NeZero (Module.finrank ℝ E)]
    (P : PointedRiemannianManifold.{u, uE, uE} (I := 𝓘(ℝ, E))) (hc : MetricComplete P) (z : E) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace E P.M := P.charted
    letI : IsManifold 𝓘(ℝ, E) ∞ P.M := P.smooth
    riemannianEDistOf (I := 𝓘(ℝ, E)) P.metric P.basepoint (pointedExp P hc z) ≤
      ENNReal.ofReal ‖z‖ := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace E P.M := P.charted
  let _ : IsManifold 𝓘(ℝ, E) ∞ P.M := P.smooth
  let _ : IsManifold 𝓘(ℝ, E) 1 P.M :=
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle 𝓘(ℝ, E) P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun y : P.M => TangentSpace 𝓘(ℝ, E) y) :=
    P.riemBundle (I := 𝓘(ℝ, E))
  let _ : (y : P.M) → InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) y) :=
    P.riemInner (I := 𝓘(ℝ, E))
  let _ : IsContinuousRiemannianBundle E (fun y : P.M => TangentSpace 𝓘(ℝ, E) y) :=
    P.riemBundle_cont (I := 𝓘(ℝ, E))
  let _ : EMetricSpace P.M := P.emetricSpace (I := 𝓘(ℝ, E))
  let _ : CompleteSpace P.M := MetricComplete.complete (I := 𝓘(ℝ, E)) P hc
  have hEnorm : IsMetricNorm (I := 𝓘(ℝ, E)) P.metric := fun y v => by
    with_unfolding_all
      exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) P.metric y v
  exact intrinsicFramedExp_edist_le P.metric hEnorm P.basepoint z

/-- The chart metric of `exp_p ∘ L` against the pointed coefficients. -/
theorem pointedChart_iteratedFDeriv_le [NeZero (Module.finrank ℝ E)]
    (P : PointedRiemannianManifold.{u, uE, uE} (I := 𝓘(ℝ, E))) (hc : MetricComplete P)
    (L : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] E) (m : ℕ) (x v w : EuclideanSpace ℝ (Fin 4))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace E P.M := P.charted
    letI : IsManifold 𝓘(ℝ, E) ∞ P.M := P.smooth
    ‖iteratedFDeriv ℝ m (fun z => P.metric.inner (pointedExp P hc (L z))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (fun z => pointedExp P hc (L z)) z v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (fun z => pointedExp P hc (L z)) z w) -
        inner ℝ v w) x‖ ≤
      ‖iteratedFDeriv ℝ m (fun y => pointedFrameMetric P hc y - innerE E) (L x)‖ := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace E P.M := P.charted
  let _ : IsManifold 𝓘(ℝ, E) ∞ P.M := P.smooth
  let _ : IsManifold 𝓘(ℝ, E) 1 P.M :=
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle 𝓘(ℝ, E) P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun y : P.M => TangentSpace 𝓘(ℝ, E) y) :=
    P.riemBundle (I := 𝓘(ℝ, E))
  let _ : (y : P.M) → InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) y) :=
    P.riemInner (I := 𝓘(ℝ, E))
  let _ : IsContinuousRiemannianBundle E (fun y : P.M => TangentSpace 𝓘(ℝ, E) y) :=
    P.riemBundle_cont (I := 𝓘(ℝ, E))
  let _ : EMetricSpace P.M := P.emetricSpace (I := 𝓘(ℝ, E))
  let _ : CompleteSpace P.M := MetricComplete.complete (I := 𝓘(ℝ, E)) P hc
  have hEnorm : IsMetricNorm (I := 𝓘(ℝ, E)) P.metric := fun y v => by
    with_unfolding_all
      exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) P.metric y v
  exact chart_iteratedFDeriv_le P.metric hEnorm P.basepoint L m x v w hv hw

/-- **Smooth convergence of the pointed coefficients.** If `|∇^m Rm| → 0` on the balls
`B̄(pᵢ, R)` for every `R` and `m`, the normal-coordinate coefficients converge to `⟪·,·⟫` with
all derivatives, uniformly on `B̄(0, R) ⊆ E`. -/
theorem pointedFrameMetric_flat [NeZero (Module.finrank ℝ E)]
    (P : ℕ → PointedRiemannianManifold.{u, uE, uE} (I := 𝓘(ℝ, E))) (hc : ∀ i, MetricComplete (P i))
    (hconn : ∀ i, @ConnectedSpace (P i).M (P i).topology)
    (hdec : ∀ R : ℝ, ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      HasLocalCurvDerivBound (I := 𝓘(ℝ, E)) (P i) (P i).basepoint R m ε)
    {R : ℝ} (hR : 0 < R) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ Metric.closedBall (0 : E) R,
      ‖iteratedFDeriv ℝ m (fun z => pointedFrameMetric (P i) (hc i) z - innerE E) y‖ ≤ ε := by
  refine eventually_norm_iteratedFDeriv_le_of_convex (convex_closedBall (0 : E) R)
    Metric.isBounded_closedBall hR Metric.ball_subset_closedBall
    (f := fun i z => pointedFrameMetric (P i) (hc i) z - innerE E) ?_ ?_ ?_ m ε hε
  · exact Eventually.of_forall fun i y _ =>
      ((contDiff_pointedFrameMetric (P i) (hc i)).sub contDiff_const).contDiffAt
  · intro k
    refine ⟨ContinuousMultilinearMap.polarConst k *
      (2 * (2 ^ k * jacobiJetBound (fun _ => (1 : ℝ)) R 1 k ^ 2)) + ‖innerE E‖, ?_⟩
    filter_upwards [Filter.eventually_all.2 fun j : Fin (k + 2) => hdec R j 1 one_pos]
      with i hi y hy
    have hG := contDiff_pointedFrameMetric (P i) (hc i)
    have hjet := pointedFrameMetric_jet_le (P i) (hc i) (hconn i) (k + 1) (fun _ => 1)
      (fun _ => zero_le_one) (fun j hj => hi ⟨j, by omega⟩) y k le_rfl
      (mem_closedBall_zero_iff.1 hy) le_rfl
    have hsub : iteratedFDeriv ℝ k (fun z => pointedFrameMetric (P i) (hc i) z - innerE E) y =
        iteratedFDeriv ℝ k (pointedFrameMetric (P i) (hc i)) y -
          iteratedFDeriv ℝ k (fun _ : E => innerE E) y :=
      iteratedFDeriv_sub_apply (f := pointedFrameMetric (P i) (hc i))
        (g := fun _ : E => innerE E)
        (contDiff_infty.1 hG k).contDiffAt contDiffAt_const
    rw [hsub]
    refine (norm_sub_le _ _).trans (add_le_add hjet ?_)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [norm_iteratedFDeriv_zero, le_refl]
    · simp only [iteratedFDeriv_const_of_ne hk.ne', Pi.zero_apply, norm_zero, norm_nonneg]
  · intro δ hδ
    set c₀ : ℝ := Real.sqrt (Module.finrank ℝ E : ℝ) * R ^ 2 + 1 with hc₀
    have hc₀pos : 0 < c₀ := by positivity
    have hmin : 0 < min (δ / 6) (1 / 2) := lt_min (by positivity) (by norm_num)
    set K : ℝ := min (δ / 6) (1 / 2) / c₀ with hKdef
    have hKpos : 0 < K := div_pos hmin hc₀pos
    filter_upwards [hdec (R + 1) 0 K hKpos] with i hi y hy
    have hy' : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 hy
    have h1 : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy' 2
    have h3 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (Real.sqrt_nonneg (Module.finrank ℝ E : ℝ)) hKpos.le)
    have hKc : K * c₀ = min (δ / 6) (1 / 2) := by
      rw [hKdef, div_mul_cancel₀ _ hc₀pos.ne']
    have hA : Real.sqrt (Module.finrank ℝ E : ℝ) * K * ‖y‖ ^ 2 ≤ min (δ / 6) (1 / 2) := by
      rw [← hKc, hc₀]
      nlinarith
    have hmain := pointedFrameMetric_sub_innerE_le (P i) (hc i) hKpos.le hi
      (by linarith : ‖y‖ < R + 1) (hA.trans (min_le_right _ _))
    have hA6 := hA.trans (min_le_left _ _)
    linarith

end NearlyFlatExp

/-! ## The closed slices -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace NearlyFlatExp

/-- The time-`T` slice of a closed source, pointed at `p`. -/
abbrev slicePointed (X : ClosedUnitRicciSource.{u} E) (T : ℝ) (p : X.data.M) :
    PointedRiemannianManifold.{u, uE, uE} (I := 𝓘(ℝ, E)) where
  M := X.data.M
  basepoint := p
  metric := X.data.S.base.metric T

/-- A closed slice is metrically complete. -/
theorem slicePointed_complete (X : ClosedUnitRicciSource.{u} E) (T : ℝ) (p : X.data.M) :
    MetricComplete (slicePointed X T p) :=
  (DifferentialGeometry.RiemannianMetricComplete.of_compact (I := 𝓘(ℝ, E))
    (X.data.S.base.metric T)).complete

/-- The exponential chart `x ↦ exp_p(L x)` of the time-`T` slice. -/
def sliceExpChart [NeZero (Module.finrank ℝ E)] (X : ClosedUnitRicciSource.{u} E) (T : ℝ)
    (p : X.data.M) (L : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] E) :
    EuclideanSpace ℝ (Fin 4) → X.data.M :=
  fun x => pointedExp (slicePointed X T p) (slicePointed_complete X T p) (L x)

theorem sliceExpChart_zero [NeZero (Module.finrank ℝ E)] (X : ClosedUnitRicciSource.{u} E)
    (T : ℝ) (p : X.data.M) (L : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] E) :
    sliceExpChart X T p L 0 = p := by
  change pointedExp (slicePointed X T p) (slicePointed_complete X T p) (L 0) = p
  rw [map_zero]
  exact pointedExp_zero (slicePointed X T p) (slicePointed_complete X T p)

theorem sliceExpChart_contMDiff [NeZero (Module.finrank ℝ E)]
    (X : ClosedUnitRicciSource.{u} E) (T : ℝ) (p : X.data.M)
    (L : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] E) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ∞ (sliceExpChart X T p L) := by
  have h : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (pointedExp (slicePointed X T p) (slicePointed_complete X T p) : E → X.data.M) :=
    pointedExp_contMDiff (slicePointed X T p) (slicePointed_complete X T p)
  exact h.comp L.contDiff.contMDiff

theorem sliceExpChart_edist_le [NeZero (Module.finrank ℝ E)]
    (X : ClosedUnitRicciSource.{u} E) (T : ℝ) (p : X.data.M)
    (L : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] E) (x : EuclideanSpace ℝ (Fin 4)) :
    riemannianEDistOf (X.data.S.base.metric T) p (sliceExpChart X T p L x) ≤
      ENNReal.ofReal ‖x‖ := by
  have h : riemannianEDistOf (X.data.S.base.metric T) p (sliceExpChart X T p L x) ≤
      ENNReal.ofReal ‖L x‖ :=
    pointedExp_edist_le (slicePointed X T p) (slicePointed_complete X T p) (L x)
  rwa [L.norm_map] at h

theorem sliceExpChart_metric_le [NeZero (Module.finrank ℝ E)]
    (X : ClosedUnitRicciSource.{u} E) (T : ℝ) (p : X.data.M)
    (L : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] E) (m : ℕ) (x v w : EuclideanSpace ℝ (Fin 4))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖iteratedFDeriv ℝ m (fun z => (X.data.S.base.metric T).inner (sliceExpChart X T p L z)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (sliceExpChart X T p L) z v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (sliceExpChart X T p L) z w) -
        inner ℝ v w) x‖ ≤
      ‖iteratedFDeriv ℝ m (fun y => pointedFrameMetric (slicePointed X T p)
        (slicePointed_complete X T p) y - innerE E) (L x)‖ :=
  pointedChart_iteratedFDeriv_le (slicePointed X T p) (slicePointed_complete X T p) L m x v w
    hv hw

/-- Smooth convergence of the slice coefficients under `BallCurvatureDecay`. -/
theorem sliceFrameMetric_flat [NeZero (Module.finrank ℝ E)]
    (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (hdec : BallCurvatureDecay X T p (fun i => {T i})) {R : ℝ} (hR : 0 < R) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ Metric.closedBall (0 : E) R,
      ‖iteratedFDeriv ℝ m (fun z => pointedFrameMetric (slicePointed (X i) (T i) (p i))
        (slicePointed_complete (X i) (T i) (p i)) z - innerE E) y‖ ≤
        ε := by
  refine pointedFrameMetric_flat (fun i => slicePointed (X i) (T i) (p i))
    (fun i => slicePointed_complete (X i) (T i) (p i)) (fun i => (X i).connected) ?_ hR m hε
  intro R' k δ hδ
  filter_upwards [hdec (max R' 0 + 1) k δ hδ] with i hi
  have h0 := le_max_right R' 0
  have h1 := le_max_left R' 0
  have hlt : ENNReal.ofReal R' < ENNReal.ofReal (max R' 0 + 1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  exact fun x hx => hi x (hx.trans_lt hlt) (T i) (Set.mem_singleton _)

end NearlyFlatExp

open NearlyFlatExp in
/-- **`NearlyFlatExpChartsStatement`.** The charts `χᵢ = exp_{pᵢ} ∘ ι`, with `ι : ℝ⁴ ≃ E` a fixed
linear isometry and `exp` the intrinsic framed exponential of the closed slice
`(Mᵢ, g(Tᵢ))`, are smooth, centred, `1`-Lipschitz from `0`, and carry metrics converging
smoothly to the Euclidean metric on compact sets. -/
theorem nearlyFlatExpCharts : NearlyFlatExpChartsStatement.{u} E := by
  intro hdim X T p hdec
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let L : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] E :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr.symm
  refine ⟨fun i => sliceExpChart (X i) (T i) (p i) L, fun i => sliceExpChart_zero _ _ _ _,
    fun i => sliceExpChart_contMDiff _ _ _ _, fun i x => sliceExpChart_edist_le _ _ _ _ x, ?_⟩
  intro K hK m ε hε
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 4))
  have hR : 0 < max R0 0 + 1 := by have := le_max_right R0 0; linarith
  filter_upwards [sliceFrameMetric_flat X T p hdec hR m hε] with i hi x hx v w hv hw
  refine (sliceExpChart_metric_le (X i) (T i) (p i) L m x v w hv hw).trans (hi (L x) ?_)
  rw [mem_closedBall_zero_iff, L.norm_map]
  have hx' := hR0 hx
  rw [mem_closedBall_zero_iff] at hx'
  have := le_max_left R0 0
  linarith

end RicciFlow.Bamler.Structure

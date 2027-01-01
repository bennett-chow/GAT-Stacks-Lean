import RicciFlow.VolumeDichotomy.MinimumRayleighReaction
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.KyFanSupport
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.FirstContact
import Mathlib.Analysis.InnerProductSpace.Trace

/-! Local minimum principle for the normalized least eigenvalue.
The test is the linear difference Rayleigh(A) − m trace(A), not a smooth
choice of the least eigenvalue. All covariant frame jets are constructed.
The endpoint is tested from the past; the evolution exists on a regular
neighborhood of that endpoint. No completeness or global minimum is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set CovariantDerivative
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology InnerProductSpace BigOperators
namespace RicciFlow.VolumeDichotomy

private theorem trace_eq_orthonormal_three_sum
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ W = 3) (A : W →ₗ[ℝ] W)
    (e : Fin 3 → W) (he : Orthonormal ℝ e) :
    (∑ i, inner ℝ (A (e i)) (e i)) = LinearMap.trace ℝ W A := by
  let b := OrthonormalBasis.mk he
    (he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hdim])).ge
  simpa only [b, real_inner_comm, OrthonormalBasis.coe_mk] using
    (LinearMap.trace_eq_sum_inner A b).symm

private theorem lowerKyFan_one_eq_last
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ W = 3) (A : W →L[ℝ] W) (hA : A.toLinearMap.IsSymmetric) :
    hA.lowerKyFanSum 1 = hA.eigenvalues hdim 2 := by
  rw [hA.lowerKyFanSum_one_eq_iInf_rayleighQuotient,
    hA.iInf_rayleighQuotient_eq_eigenvalues_last hdim]
  congr 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, NormedAddCommGroup (V y)] [∀ y, InnerProductSpace ℝ (V y)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [∀ y, FiniteDimensional ℝ (V y)]

/-- A negative normalized least eigenvalue cannot attain its backward local
spacetime infimum under the actual three-dimensional curvature reaction.
This includes a multiple least eigenvalue. The local bound is stated after
multiplication by the trace, so no derivative of a quotient is assumed. -/
theorem minimumRayleigh_normalized_min_nonneg
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (hdim : Module.finrank ℝ F = 3)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun y : M => V y →L[ℝ] V y)⟯)
    (hsym : ∀ t y, (A t y).toLinearMap.IsSymmetric)
    (x : M) (hx : I.IsInteriorPoint x) {a m : ℝ} (ha : a < 0)
    (hconn : G.connection 0 = LeviCivita (G.metric 0))
    (htime : DifferentiableAt ℝ (fun t => A t x) 0)
    (hevolution : deriv (fun t => A t x) 0 =
      rawBundleEndomorphismConnLap (G.metric 0) cov (fun y => A 0 y) x +
        (curvatureOperatorReactionEndomorphism3 (A 0 x).toLinearMap).toContinuousLinearMap)
    (htrace : 0 < LinearMap.trace ℝ (V x) (A 0 x).toLinearMap)
    (htouch : (hsym 0 x).lowerKyFanSum 1 =
      m * LinearMap.trace ℝ (V x) (A 0 x).toLinearMap)
    (hlower : ∀ᶠ p : ℝ × M in 𝓝[Icc a 0 ×ˢ (univ : Set M)] (0, x),
      m * LinearMap.trace ℝ (V p.2) (A p.1 p.2).toLinearMap ≤
        (hsym p.1 p.2).lowerKyFanSum 1) : 0 ≤ m := by
  by_contra hm
  have hmneg : m < 0 := lt_of_not_ge hm
  have hd (y : M) : Module.finrank ℝ (V y) = 3 :=
    (VectorBundle.finrank_eq ℝ F V y).trans hdim
  let b := (hsym 0 x).eigenvectorBasis (hd x)
  let lam := (hsym 0 x).eigenvalues (hd x)
  obtain ⟨U, hU, hxU, e, heON, hevalue, heD⟩ :=
    exists_orthonormal_normal_sections cov hcov x b b.orthonormal
  let r : Fin 3 → ℝ → M → ℝ := fun i t y => inner ℝ (A t y (e i y)) (e i y)
  let tr : ℝ → M → ℝ := fun t y => ∑ i : Fin 3, r i t y
  let psi : ℝ → M → ℝ := fun t y => r 2 t y - m * tr t y
  have hsmooth (i : Fin 3) (t : ℝ) : ContMDiff I 𝓘(ℝ) ∞ (r i t) :=
    (ContMDiff.clm_bundle_apply (b := id) (A t).contMDiff
      (e i).contMDiff).inner_bundle (e i).contMDiff
  have htrsmooth (t : ℝ) : ContMDiff I 𝓘(ℝ) ∞ (tr t) :=
    ContMDiff.sum (fun i _ => hsmooth i t)
  have hpsismooth (t : ℝ) : ContMDiff I 𝓘(ℝ) ∞ (psi t) :=
    (hsmooth 2 t).sub (contMDiff_const.mul (htrsmooth t))
  have hrt (i : Fin 3) : DifferentiableAt ℝ (fun t => r i t x) 0 :=
    (htime.clm_apply (differentiableAt_const (c := e i x))).inner ℝ
      (differentiableAt_const (c := e i x))
  have htrt : DifferentiableAt ℝ (fun t => tr t x) 0 :=
    DifferentiableAt.fun_sum (fun i _ => hrt i)
  have hpsit : DifferentiableAt ℝ (fun t => psi t x) 0 :=
    (hrt 2).sub (htrt.const_mul m)
  have heigen (i : Fin 3) : A 0 x (e i x) = lam i • e i x := by
    rw [hevalue i]
    exact (hsym 0 x).apply_eigenvectorBasis (hd x) i
  have hunit (i : Fin 3) : ∀ᶠ y in 𝓝 x, inner ℝ (e i y) (e i y) = 1 := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    simpa using orthonormal_iff_ite.mp (heON y hy) i i
  have hcenter (i : Fin 3) : r i 0 x = lam i := by
    dsimp only [r]
    rw [heigen, real_inner_smul_left, hunit i |>.self_of_nhds, mul_one]
  have htr (t : ℝ) (y : M) (hy : y ∈ U) : tr t y =
      LinearMap.trace ℝ (V y) (A t y).toLinearMap :=
    trace_eq_orthonormal_three_sum (hd y) (A t y).toLinearMap _ (heON y hy)
  have hlam : lam 2 = m * LinearMap.trace ℝ (V x) (A 0 x).toLinearMap := by
    rw [← htouch]
    exact (lowerKyFan_one_eq_last (hd x) (A 0 x) (hsym 0 x)).symm
  have hzero : psi 0 x = 0 := by simp only [psi, hcenter, htr 0 x hxU, hlam, sub_self]
  have hnonneg : ∀ᶠ p : ℝ × M in 𝓝[Icc a 0 ×ˢ (univ : Set M)] (0, x),
      0 ≤ psi p.1 p.2 := by
    have hnear : ∀ᶠ p : ℝ × M in 𝓝[Icc a 0 ×ˢ (univ : Set M)] (0, x), p.2 ∈ U :=
      (continuousAt_snd.eventually (hU.mem_nhds hxU)).filter_mono inf_le_left
    filter_upwards [hlower, hnear] with p hp hy
    have hsingle : Orthonormal ℝ (fun _ : Fin 1 => e 2 p.2) := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i; fin_cases j
      simpa using orthonormal_iff_ite.mp (heON p.2 hy) 2 2
    have hray := (hsym p.1 p.2).lowerKyFanSum_le_frame
      (show 1 ≤ Module.finrank ℝ (V p.2) by rw [hd]; norm_num) hsingle
    simp only [Fin.sum_univ_one] at hray
    dsimp only [psi]
    rw [htr p.1 p.2 hy]
    exact sub_nonneg.mpr (hp.trans hray)
  have hmin : IsLocalMinOn (fun p : ℝ × M => psi p.1 p.2)
      (Icc a 0 ×ˢ (univ : Set M)) (0, x) := by
    unfold IsLocalMinOn IsMinFilter
    simpa only [hzero] using hnonneg
  have hineq := derivWithin_sub_heatOperatorWithDrift_nonpos_at_spacetime_min
    G (fun _ _ => 0) ha hmin hx ((hpsismooth 0).mdifferentiableAt (by simp))
    (Filter.Eventually.of_forall (fun y => (hpsismooth 0).mdifferentiableAt (by simp)))
    ((gradientFun_smooth (G.metric 0) (hpsismooth 0)).mdifferentiableAt (by simp))
  rw [hpsit.derivWithin ((uniqueDiffOn_Icc ha).uniqueDiffWithinAt ⟨ha.le, le_rfl⟩)] at hineq
  have hineq' : parabolicOperatorWithDrift G 1 (fun _ _ => 0) psi 0 x ≤ 0 := by
    unfold parabolicOperatorWithDrift
    rw [hpsit.derivWithin ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)).uniqueDiffWithinAt
      (by norm_num : (0 : ℝ) ∈ Icc 0 1))]
    exact hineq
  let R := (curvatureOperatorReactionEndomorphism3 (A 0 x).toLinearMap).toContinuousLinearMap
  have hres : deriv (fun t => A t x) 0 -
      rawBundleEndomorphismConnLap (G.metric 0) cov (fun y => A 0 y) x -
      HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov
        (fun y => A 0 y) x 0 = R := by
    rw [hevolution, map_zero, sub_zero]
    abel
  have hrOp (i : Fin 3) : parabolicOperatorWithDrift G 1 (fun _ _ => 0) (r i) 0 x =
      inner ℝ (R (e i x)) (e i x) := by
    have h := derivWithin_sub_heatOperatorWithDrift_inner_endomorphism_apply_of_normal_eigenvector
      G cov hcov (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ∈ Icc 0 1)
      A (e i) x hx (fun _ _ => 0) hconn htime (hsym 0 x) (heigen i) (heD i) (hunit i)
    simpa only [hres] using h
  have htrOp : parabolicOperatorWithDrift G 1 (fun _ _ => 0) tr 0 x =
      ∑ i : Fin 3, inner ℝ (R (e i x)) (e i x) := by
    have h := parabolicOperatorWithDrift_sum_inner_endomorphism_apply_of_normal_eigenframe
      G cov hcov (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ∈ Icc 0 1)
      A e x hx (fun _ _ => 0) lam hconn htime (hsym 0 x) heigen heD hunit
    simpa only [hres] using h
  have hpsiOp : parabolicOperatorWithDrift G 1 (fun _ _ => 0) psi 0 x =
      inner ℝ (R (e 2 x)) (e 2 x) - m * LinearMap.trace ℝ (V x) R.toLinearMap := by
    rw [parabolic_sub_nhds 1 (fun _ _ => 0) (r 2) (fun t y => m * tr t y) 0 x
      (hrt 2).differentiableWithinAt (htrt.const_mul m).differentiableWithinAt
      (Filter.Eventually.of_forall (fun y => (hsmooth 2 0).mdifferentiableAt (by simp)))
      (Filter.Eventually.of_forall (fun y =>
        (contMDiff_const.mul (htrsmooth 0)).mdifferentiableAt (by simp)))
      ((gradientFun_smooth (G.metric 0) (hsmooth 2 0)).mdifferentiableAt (by simp))
      ((gradientFun_smooth (G.metric 0)
        (contMDiff_const.mul (htrsmooth 0))).mdifferentiableAt (by simp))]
    rw [parabolic_smul_nhds 1 (fun _ _ => 0) m tr 0 x
      (Filter.Eventually.of_forall (fun y => (htrsmooth 0).mdifferentiableAt (by simp)))
      ((gradientFun_smooth (G.metric 0) (htrsmooth 0)).mdifferentiableAt (by simp)), hrOp, htrOp]
    have hh := trace_eq_orthonormal_three_sum (hd x) R.toLinearMap _ (heON x hxU)
    change (∑ i : Fin 3, inner ℝ (R (e i x)) (e i x)) =
      LinearMap.trace ℝ (V x) R.toLinearMap at hh
    rw [hh]
  have hmEq : m = lam 2 / LinearMap.trace ℝ (V x) (A 0 x).toLinearMap := by
    apply (eq_div_iff htrace.ne').mpr
    exact hlam.symm
  have hnegative : lam 2 < 0 := by rw [hlam]; exact mul_neg_of_neg_of_pos hmneg htrace
  have hpositive := minimumRayleigh_intrinsic_reaction_pos (hd x) (A 0 x).toLinearMap
    (hsym 0 x) htrace hnegative (heigen 2) ((heON x hxU).norm_eq_one 2)
  rw [hpsiOp, hmEq] at hineq'
  exact (not_lt_of_ge hineq') hpositive

end RicciFlow.VolumeDichotomy

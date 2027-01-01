/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ChartCutoff
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime
import DifferentialGeometry.Geometry.Operator.HessianComposition
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Geometry.Operator.Restriction
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalIsometry

/-!
# The chart cutoff along a Ricci flow under a Shi-shaped hypothesis (CP-G2b)

This file proves Theorem W0 of the design for Lemma 9.19(b) along a Ricci flow, under the
explicit hypothesis (H4) on `|∇Rm|`: one smooth, **time-independent** cutoff `w`, built at the
reference time `t₂`, whose gradient and Laplacian are bounded by `C/r` and `C/r²` at every time
of the slab `[t₁, t₂]`, `t₂ - t₁ ≤ A r²`, with `C = C(n, A, C₁)`.

## Route

1. The single-time cutoff `w = Φ(A / N₀)` of `exists_metricCutoff_of_curvature_bound` (CP-G2a) is
   re-run at the metric `g t₂` with a **two-sided Hessian bound** (`|Hess w| ≤ C/r²`), not only a
   Laplacian bound: the time transfer needs the full Hessian. The new ingredients are
   - `neg_div_norm_le_hessFun_norm_of_pullback_extension`: the lower Hessian bound
     `Hess ‖·‖ ≥ -g / ‖z‖` of the cover norm (from `Hess(½‖·‖²) > 0` below the conjugate radius
     and `|d‖·‖| ≤ 1`), which with the upper bound of Lemma H gives
     `abs_hessFun_coverProfile_le_of_pullback_extension`;
   - `hessFun_comp_of_local_isometry_on`: the Hessian is natural under local isometries;
   - `hessFun_finset_sum_of_contMDiff`: the Hessian of a finite sum;
   - `coverSum_hessian_bound` and `exists_metricCutoff_hessian_of_curvature_bound`.
2. Lemma T (`flow_derivative_bounds_of_hessFun_bound`, in `ChartComparisonTime`) transfers the
   gradient and Hessian bounds at `t₂` to every time, at each point of `tsupport w`. Off
   `tsupport w` the function vanishes near the point; on `B(p, r/4)` it is `1`.

## The hypothesis (H4)

`∀ s ∈ (t₁, t₂), ∀ y ∈ B_{g t₂}(p, r/2), |∇Rm_{g s}|(y) ≤ C₁ / (r² √(s - t₁))`.
This is the shape of Shi's local derivative estimate (`|∇Rm| ≤ C K (s - t₁)^{-1/2}` with
`K = r⁻²`, for `s - t₁ ≤ A r²`), integrable in time (`∫ (s - t₁)^{-1/2} ≤ 2 √A r`) but not
bounded near `t₁`. It is asked only at **interior** times, where DifferentialGeometry's Shi
estimates apply (the regular times of a closed slab), and only on `B(p, r/2) ⊇ tsupport w`.
A uniform bound `|∇Rm| ≤ C₁' r⁻³` implies it with `C₁ = C₁' √A`.

## Main results

- `exists_metricCutoff_hessian_of_curvature_bound`: the single-metric cutoff with the Hessian.
- `exists_flowCutoff_of_curvature_bound`: **Theorem W0 under (H4)** (CP-G2b).

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `hessFun_const_eq_zero` from private `hessFun_const` in
`Geometry/Comparison/Distance/Exhaustion.lean`; `hessFun_comp_of_local_isometry_on` from
`laplacian_comp_of_local_isometry_on` in `Geometry/Operator/Laplacian/LocalIsometry.lean`. Changes:
the first lemma is renamed and stated publicly; the second proves the composition rule for the
Hessian in place of the Laplacian, with the first part of the proof copied.
-/

noncomputable section

open Bundle Function Manifold Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace RicciFlow.Geometry.ChartCutoff

open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open Exponential NormalCoordinates
open DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Operator

section HessianAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The Hessian of a constant function vanishes. -/
theorem hessFun_const_eq_zero (g : SmoothRiemannianMetric I M) (c : ℝ) (x : M) :
    hessFun g (fun _ : M => c) x = 0 := by
  have hzero : hessFun g (fun _ : M => (0 : ℝ)) x = 0 := by
    have hsmul := congrFun (hessFun_smul g 0 (fun _ : M => (1 : ℝ))) x
    change hessFun g (0 : M → ℝ) x = 0
    simpa using hsmul
  have hadd := Geometry.Connection.hessFun_add_const g c (U := Set.univ)
    (f := fun _ : M => (0 : ℝ)) isOpen_univ contMDiffOn_const (Set.mem_univ x)
  simpa [hzero] using hadd

/-- The Hessian is additive on globally smooth functions. -/
theorem hessFun_add_of_contMDiff (g : SmoothRiemannianMetric I M) {u w : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) (x : M)
    (a b : TangentSpace I x) :
    hessFun g (fun y => u y + w y) x a b = hessFun g u x a b + hessFun g w x a b := by
  have hgrad : (fun y => gradFun g (fun z => u z + w z) y) =
      (fun y => gradFun g u y) + fun y => gradFun g w y := by
    funext y
    exact Geometry.Connection.gradFun_add g ((hu y).mdifferentiableAt (by simp))
      ((hw y).mdifferentiableAt (by simp))
  have hc := congrArg (fun L => L a)
    ((Geometry.Connection.LeviCivita g).isCovariantDerivativeOnUniv.add
      ((gradFun_contMDiff_total g hu).mdifferentiable (by simp) x)
      ((gradFun_contMDiff_total g hw).mdifferentiable (by simp) x))
  change (Geometry.Connection.LeviCivita g).toFun
      ((fun y => gradFun g u y) + fun y => gradFun g w y) x a =
    (Geometry.Connection.LeviCivita g).toFun (fun y => gradFun g u y) x a +
      (Geometry.Connection.LeviCivita g).toFun (fun y => gradFun g w y) x a at hc
  have huw : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => u y + w y) := hu.add hw
  rw [Geometry.Connection.hessFun_eq_cov_grad g huw x a b,
    Geometry.Connection.hessFun_eq_cov_grad g hu x a b,
    Geometry.Connection.hessFun_eq_cov_grad g hw x a b, hgrad, hc, map_add,
    add_apply]

/-- The Hessian of a finite sum of globally smooth functions is the sum of the Hessians. -/
theorem hessFun_finset_sum_of_contMDiff (g : SmoothRiemannianMetric I M) {ι : Type*}
    (s : Finset ι) {u : ι → M → ℝ} (hu : ∀ i ∈ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i)) (x : M)
    (a b : TangentSpace I x) :
    hessFun g (fun y => ∑ i ∈ s, u i y) x a b = ∑ i ∈ s, hessFun g (u i) x a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [hessFun_const_eq_zero]
    rfl
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [hessFun_add_of_contMDiff g (hu i (Finset.mem_insert_self i s))
      (contMDiff_finsetSum fun j hj => hu j (Finset.mem_insert_of_mem hj)) x a b,
      ih fun j hj => hu j (Finset.mem_insert_of_mem hj)]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

/-- **Transfer of the Hessian along a local isometry**: if `Φ` is a local diffeomorphism on an open
`U` with `Φ^* h = g` there, then `Hess_g (f ∘ Φ)(v, w) = Hess_h f(dΦ v, dΦ w)` on `U`. -/
theorem hessFun_comp_of_local_isometry_on [SigmaCompactSpace M] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N) {Phi : M → N}
    {U : Set M} (hU : IsOpen U) (hPhi : IsLocalDiffeomorphOn I I ∞ Phi U)
    (hmetric : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (Phi x) (mfderiv I I Phi x v) (mfderiv I I Phi x w))
    {f : N → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : M} (hx : x ∈ U)
    (v w : TangentSpace I x) :
    hessFun g (f ∘ Phi) x v w =
      hessFun h f (Phi x) (mfderiv I I Phi x v) (mfderiv I I Phi x w) := by
  let O : Opens M := ⟨U, hU⟩
  let _ : SigmaCompactSpace O :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I hU)
  let PhiO : O → N := fun z => Phi (z : M)
  have hPhiO : IsLocalDiffeomorph I I ∞ PhiO :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open O hPhi
  have hD (z : O) (u : TangentSpace I z) :
      mfderiv I I PhiO z u = mfderiv I I Phi (z : M) u := by
    have hc := mfderiv_comp_apply z ((hPhi z).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := I) (U := O) (n := ∞)).mdifferentiable (by simp) z) u
    have hi : mfderiv I I (fun w : O => (w : M)) z u = u :=
      mfderiv_subtype_val_apply (I := I) O z u
    exact hc.trans (congrArg (mfderiv I I Phi (z : M)) hi)
  have hmetricO : g.restrictOpen O = localPullMetric h PhiO hPhiO := by
    apply SmoothRiemannianMetric.ext_inner
    intro z a b
    rw [SmoothRiemannianMetric.restrictOpen_inner, localPullMetric_inner, hD, hD]
    exact hmetric z z.2 a b
  have hPhiSm : ContMDiffOn I I ∞ Phi U := fun z hz =>
    (hPhi ⟨z, hz⟩).contMDiffAt.contMDiffWithinAt
  obtain ⟨F, hF, hFeq⟩ := DifferentialGeometry.exists_smooth_germ hU hx
    (hf.comp_contMDiffOn hPhiSm)
  let xO : O := ⟨x, hx⟩
  have hgerm : (fun y : O => F (y : M)) =ᶠ[𝓝 xO] (f ∘ PhiO) :=
    (continuous_subtype_val.tendsto xO).eventually hFeq
  have h1 := hessFun_restrictOpen_of_contMDiff g O F hF xO v w
  have hv : mfderiv I I (Subtype.val : O → M) xO v = v :=
    mfderiv_subtype_val_apply (I := I) O xO v
  have hw : mfderiv I I (Subtype.val : O → M) xO w = w :=
    mfderiv_subtype_val_apply (I := I) O xO w
  rw [hv, hw] at h1
  have h2 := hessFun_localPull h PhiO hPhiO ⟨f, hf⟩ xO v w
  have hDv : mfderiv I I PhiO xO v = mfderiv I I Phi x v := hD xO v
  have hDw : mfderiv I I PhiO xO w = mfderiv I I Phi x w := hD xO w
  rw [hDv, hDw] at h2
  calc hessFun g (f ∘ Phi) x v w = hessFun g F x v w := by
        rw [Geometry.Connection.hessFun_congr g hFeq]
    _ = hessFun (g.restrictOpen O) (fun y : O => F (y : M)) xO v w := h1.symm
    _ = hessFun (localPullMetric h PhiO hPhiO) (f ∘ PhiO) xO v w := by
        rw [Geometry.Connection.hessFun_congr _ hgerm, hmetricO]
    _ = _ := h2

end HessianAlgebra

section CoverHessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] in
/-- The differential of the cover norm satisfies `|d‖·‖(Y)|² ≤ |Y|²_{gExt}` (Gauss lemma). -/
theorem mvfderiv_norm_sq_le_of_pullback_extension (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) {B : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    {z : E} (hz0 : z ≠ 0) (hzB : ‖z‖ ≤ B) (Y : E) :
    mvfderiv 𝓘(ℝ, E) (fun x : E => ‖x‖) z Y ^ 2 ≤ gExt.inner z Y Y := by
  set G := gradientFun gExt (fun x : E => ‖x‖) z with hG_def
  rw [← inner_gradientFun gExt (fun x : E => ‖x‖) z Y]
  have hcs := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic gExt z G Y
  have hG := inner_gradientFun_norm_le_one_of_pullback_extension g p gExt hdom hmetric hz0 hzB
  have hY0 := metric_inner_self_nonneg gExt z Y
  have h1 : Real.sqrt (gExt.inner z G G) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hG
  calc gExt.inner z G Y ^ 2 = |gExt.inner z G Y| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt (gExt.inner z G G) * Real.sqrt (gExt.inner z Y Y)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ ≤ (1 * Real.sqrt (gExt.inner z Y Y)) ^ 2 := by gcongr
    _ = gExt.inner z Y Y := by rw [one_mul, Real.sq_sqrt hY0]

/-- **Lemma H, lower Hessian bound of the cover norm.** If `sec_{gExt} ≤ K` on `B(0, B)` and
`K ‖z‖² < (π / 2)²`, then `Hess_{gExt} ‖·‖(Y, Y) ≥ -|Y|²_{gExt} / ‖z‖`: the Hessian of
`½ ‖·‖²` is positive below the conjugate radius and `|d‖·‖| ≤ 1`. -/
theorem neg_div_norm_le_hessFun_norm_of_pullback_extension (g : SmoothRiemannianMetric I M)
    (p : M) (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) (hcomplete : RiemannianMetricComplete gExt)
    {B K : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    (hcurv : ∀ z : E, ‖z‖ < B → ∀ v w : TangentSpace 𝓘(ℝ, E) z,
      gExt.inner z
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita gExt) z) v w w) v ≤
        K * gExt.inner z v v * gExt.inner z w w)
    {z : E} (hz0 : z ≠ 0) (hzB : ‖z‖ < B) (hsmall : K * ‖z‖ ^ 2 < (Real.pi / 2) ^ 2) (Y : E) :
    -(gExt.inner z Y Y / ‖z‖) ≤ hessFun gExt (fun x : E => ‖x‖) z Y Y := by
  have hz : 0 < ‖z‖ := norm_pos_iff.2 hz0
  obtain ⟨N, hN, hNeq⟩ := DifferentialGeometry.exists_smooth_germ (I := 𝓘(ℝ, E))
    isOpen_compl_singleton (show z ∈ ({0}ᶜ : Set E) from hz0) contMDiffOn_norm_compl_zero
  have hφ : ContDiff ℝ ∞ (fun t : ℝ => 1 / 2 * t ^ 2) := by fun_prop
  have hφd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 / 2 * t ^ 2) t t := fun t => by
    simpa using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
  have hφ' : deriv (fun t : ℝ => 1 / 2 * t ^ 2) = fun t => t := funext fun t => (hφd t).deriv
  have hφ'' : deriv (deriv (fun t : ℝ => 1 / 2 * t ^ 2)) = fun _ => (1 : ℝ) := by
    rw [hφ']
    exact funext fun t => deriv_id t
  have hchain := hessFun_comp gExt hφ hN z Y Y
  rw [hφ'', hφ'] at hchain
  have hNz : N z = ‖z‖ := hNeq.eq_of_nhds
  have hhalf : (fun y => 1 / 2 * N y ^ 2) =ᶠ[𝓝 z] fun y : E => (1 / 2 : ℝ) * ‖y‖ ^ 2 :=
    hNeq.mono fun y hy => by simp only [hy]
  have hdN : mvfderiv 𝓘(ℝ, E) N z Y = mvfderiv 𝓘(ℝ, E) (fun x : E => ‖x‖) z Y := by
    unfold mvfderiv
    rw [hNeq.mfderiv_eq, hNeq.eq_of_nhds]
    rfl
  rw [Geometry.Connection.hessFun_congr gExt hhalf, hNz,
    Geometry.Connection.hessFun_congr gExt hNeq, hdN] at hchain
  have hpos : 0 ≤ hessFun gExt (fun y : E => (1 / 2 : ℝ) * ‖y‖ ^ 2) z Y Y := by
    by_cases hY : Y = 0
    · subst hY
      exact le_of_eq (LinearMap.map_zero₂ _ _).symm
    · exact (hess_half_norm_sq_pos_of_pullback_extension g p gExt hcomplete hdom hmetric hcurv
        hzB hsmall Y hY).le
  have hd2 := mvfderiv_norm_sq_le_of_pullback_extension g p gExt hdom hmetric hz0 hzB.le Y
  rw [hchain] at hpos
  have hmul : -(gExt.inner z Y Y) ≤ ‖z‖ * hessFun gExt (fun x : E => ‖x‖) z Y Y := by
    nlinarith
  rw [← neg_div, div_le_iff₀ hz]
  linarith

/-- **Two-sided Hessian bound for the cover profile.** Let `gExt` be a complete pullback extension
on `B̄(0, B)` with `-r⁻² ≤ sec_{gExt} ≤ r⁻²` on `B(0, B)`. Then at every `z` with `‖z‖ < B`,
`|Hess_{gExt} F(Y, Y)| ≤ 320 D / r² |Y|²_{gExt}`, where `D` bounds the first two derivatives of
the cutoff profile. -/
theorem abs_hessFun_coverProfile_le_of_pullback_extension (g : SmoothRiemannianMetric I M)
    (p : M) (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) (hcomplete : RiemannianMetricComplete gExt)
    {B r : ℝ} (hr : 0 < r)
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    (hsec : ∀ z : E, ‖z‖ < B → SectionalBoundedBelowAt gExt z (-(r ^ 2)⁻¹))
    (hcurv : ∀ z : E, ‖z‖ < B → ∀ v w : TangentSpace 𝓘(ℝ, E) z,
      gExt.inner z
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita gExt) z) v w w) v ≤
        (r ^ 2)⁻¹ * gExt.inner z v v * gExt.inner z w w)
    {z : E} (hzB : ‖z‖ < B) (Y : E) :
    |hessFun gExt (coverProfile r) z Y Y| ≤
      320 * CutoffProfile.derivBound / r ^ 2 * gExt.inner z Y Y := by
  have hD : 0 ≤ CutoffProfile.derivBound := CutoffProfile.derivBound_nonneg
  have hY0 := metric_inner_self_nonneg gExt z Y
  have hconst : 0 ≤ 320 * CutoffProfile.derivBound / r ^ 2 * gExt.inner z Y Y := by positivity
  by_cases hz0 : z = 0
  · subst hz0
    rw [Geometry.Connection.hessFun_congr gExt (coverProfile_eventuallyEq_one (E := E) hr),
      hessFun_const_eq_zero]
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    exact hconst
  have hz : 0 < ‖z‖ := norm_pos_iff.2 hz0
  obtain ⟨N, hN, hNeq⟩ := DifferentialGeometry.exists_smooth_germ (I := 𝓘(ℝ, E))
    isOpen_compl_singleton (show z ∈ ({0}ᶜ : Set E) from hz0) contMDiffOn_norm_compl_zero
  have hψ : ContDiff ℝ ∞ (radialProfile r) := by
    unfold radialProfile
    exact CutoffProfile.contDiff.comp (by fun_prop)
  have hchain := hessFun_comp gExt hψ hN z Y Y
  have hNz : N z = ‖z‖ := hNeq.eq_of_nhds
  have hgermF : (fun y => radialProfile r (N y)) =ᶠ[𝓝 z] coverProfile r :=
    hNeq.mono fun y hy => by simp only [coverProfile, hy]
  have hdN : mvfderiv 𝓘(ℝ, E) N z Y = mvfderiv 𝓘(ℝ, E) (fun x : E => ‖x‖) z Y := by
    unfold mvfderiv
    rw [hNeq.mfderiv_eq, hNeq.eq_of_nhds]
    rfl
  rw [Geometry.Connection.hessFun_congr gExt hgermF, hNz,
    Geometry.Connection.hessFun_congr gExt hNeq, hdN] at hchain
  rw [hchain]
  by_cases hband : ‖z‖ ≤ 3 * r / 8 ∨ 7 * r / 16 ≤ ‖z‖
  · obtain ⟨h1, h2⟩ := deriv_radialProfile_eq_zero hr hband
    rw [h1, h2]
    simpa using hconst
  push Not at hband
  obtain ⟨hlow, hhigh⟩ := hband
  have hK : -(r ^ 2)⁻¹ ≤ 0 := neg_nonpos.2 (inv_nonneg.2 (sq_nonneg r))
  have hsqrt : Real.sqrt (-(-(r ^ 2)⁻¹)) = 1 / r := by
    rw [neg_neg, Real.sqrt_inv, Real.sqrt_sq hr.le, one_div]
  have hup := hessFun_norm_le_of_pullback_extension g p gExt hcomplete hK hdom hmetric hsec hz0
    hzB Y
  rw [hsqrt] at hup
  have hsmall : (r ^ 2)⁻¹ * ‖z‖ ^ 2 < (Real.pi / 2) ^ 2 := by
    have hlt : ‖z‖ / r < Real.pi / 2 := by
      rw [div_lt_iff₀ hr]
      nlinarith [Real.pi_gt_three]
    have hsq : (‖z‖ / r) ^ 2 < (Real.pi / 2) ^ 2 :=
      pow_lt_pow_left₀ hlt (div_nonneg hz.le hr.le) (by norm_num)
    calc (r ^ 2)⁻¹ * ‖z‖ ^ 2 = (‖z‖ / r) ^ 2 := by rw [div_pow]; ring
      _ < _ := hsq
  have hlo := neg_div_norm_le_hessFun_norm_of_pullback_extension g p gExt hcomplete hdom hmetric
    hcurv hz0 hzB hsmall Y
  have hd2 := mvfderiv_norm_sq_le_of_pullback_extension g p gExt hdom hmetric hz0 hzB.le Y
  have hd1 := abs_deriv_radialProfile_le hr ‖z‖
  have hdd := abs_deriv_deriv_radialProfile_le hr ‖z‖
  have hinvz : 1 / ‖z‖ ≤ 8 / (3 * r) := by
    rw [div_le_div_iff₀ hz (by positivity)]
    linarith
  set Hn := hessFun gExt (fun x : E => ‖x‖) z Y Y with hHn_def
  set d := mvfderiv 𝓘(ℝ, E) (fun x : E => ‖x‖) z Y with hd_def
  set q := gExt.inner z Y Y with hq_def
  set D := CutoffProfile.derivBound with hD_def
  have hHn : |Hn| ≤ 11 / (3 * r) * q := by
    have e : 11 / (3 * r) = 8 / (3 * r) + 1 / r := by
      field_simp
      ring
    have hq1 : q / ‖z‖ ≤ 8 / (3 * r) * q := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right hinvz hY0
    have hq2 : 1 / ‖z‖ * q ≤ 8 / (3 * r) * q := mul_le_mul_of_nonneg_right hinvz hY0
    have hq3 : 0 ≤ 1 / r * q := by positivity
    rw [abs_le, e]
    constructor
    · nlinarith
    · nlinarith
  have h1 : |deriv (deriv (radialProfile r)) ‖z‖ * d * d| ≤ (16 / r) ^ 2 * D * q := by
    rw [mul_assoc, abs_mul, abs_mul_self]
    exact mul_le_mul hdd (by nlinarith) (mul_self_nonneg d) (by positivity)
  have h2 : |deriv (radialProfile r) ‖z‖ * Hn| ≤ 16 / r * D * (11 / (3 * r) * q) := by
    rw [abs_mul]
    exact mul_le_mul hd1 hHn (abs_nonneg _) (by positivity)
  calc |deriv (deriv (radialProfile r)) ‖z‖ * d * d + deriv (radialProfile r) ‖z‖ * Hn| ≤
        (16 / r) ^ 2 * D * q + 16 / r * D * (11 / (3 * r) * q) :=
        (abs_add_le _ _).trans (add_le_add h1 h2)
    _ = 944 / 3 * (D * q) / r ^ 2 := by
        field_simp
        ring
    _ ≤ 320 * D / r ^ 2 * q := by
        rw [show 320 * D / r ^ 2 * q = 320 * (D * q) / r ^ 2 by ring]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [mul_nonneg hD hY0]

end CoverHessian

section CoverSumHessian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
/-- **Transfer of the Hessian from the cover to `M`.** If `gExt = π^* g` on `B̄(0, B)` and `π` is a
local diffeomorphism on `B(0, R) ⊇ B(0, B)`, then for `‖z‖ < B`, `y = π z` and `h` smooth on `M`,
`Hess_g h(dπ v, dπ w) = Hess_{gExt}(h ∘ π)(v, w)`. -/
theorem hessFun_eq_hessFun_comp_of_pullback_extension
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) {R B : ℝ} (hBR : B ≤ R)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (framedExpMap g p)
      (Metric.ball (0 : E) R))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (framedExpMap g p) z w))
    {z : E} (hz : ‖z‖ < B) {y : M} (hy : framedExpMap g p z = y) {h : M → ℝ}
    (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h) (v w : E) :
    hessFun g h y (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (framedExpMap g p) z w) =
      hessFun gExt (h ∘ framedExpMap g p) z v w := by
  subst hy
  have hlocB : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (framedExpMap g p)
      (Metric.ball (0 : E) B) := fun x => hloc ⟨x, Metric.ball_subset_ball hBR x.2⟩
  have hzB : z ∈ Metric.ball (0 : E) B := by rw [Metric.mem_ball, dist_zero_right]; exact hz
  exact (hessFun_comp_of_local_isometry_on gExt g Metric.isOpen_ball hlocB
    (fun x hx v w => hmetric x (by
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact hx.le) v w) hh hzB v w).symm

/-- **Hessian bound for the cover sum.** Let the closure of `B(p, 2r)` be compact and `|Rm| ≤ r⁻²`
on `B(p, 2r)`. For the cover sum `A` of the cover profile over `B(0, 3r/2)`, at every point
`|Hess A(Y, Y)| ≤ N₀ · 320 D / r² · |Y|²`, where `N₀ = #(π⁻¹ p ∩ B(0, r))`. -/
theorem coverSum_hessian_bound (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) {r : ℝ}
    (hr : 0 < r)
    (hcpt : IsCompact (closure {y | riemannianEDistOf g p y < ENNReal.ofReal (2 * r)}))
    (hRm : ∀ y, riemannianEDistOf g p y < ENNReal.ofReal (2 * r) →
      CheegerGromovCompactness.curvDerivNorm 0 g y ≤ (r ^ 2)⁻¹) (y₀ : M)
    (Y : TangentSpace 𝓘(ℝ, E) y₀) :
    |hessFun g (coverSum g p (3 / 2 * r) (coverProfile r)) y₀ Y Y| ≤
      ((fiberCount g p p r).toNat : ℝ) * (320 * CutoffProfile.derivBound / r ^ 2) *
        g.inner y₀ Y Y := by
  classical
  set R : ℝ := 3 / 2 * r with hR_def
  set b : ℝ := 7 * r / 16 with hb_def
  have hb0 : 0 ≤ b := by positivity
  have hbR : b < R := by rw [hb_def, hR_def]; linarith
  have hRπ : R < Real.pi / 2 * r := by
    rw [hR_def]
    nlinarith [Real.pi_gt_three]
  have hcptR := isCompact_closure_ball_of_le g p (by rw [hR_def]; linarith : R ≤ 2 * r) hcpt
  have hRmR : ∀ y, riemannianEDistOf g p y < ENNReal.ofReal R →
      CheegerGromovCompactness.curvDerivNorm 0 g y ≤ (r ^ 2)⁻¹ := fun y hy =>
    hRm y (hy.trans_le (ENNReal.ofReal_le_ofReal (by rw [hR_def]; linarith)))
  have hloc := isLocalDiffeomorphOn_framedExpMap_of_curvDerivNorm_le g p hr hRπ hcptR hRmR
  have hdomR : ∀ z ∈ Metric.ball (0 : E) R, normalFrame g p z ∈ expDomain g p := fun z hz =>
    normalFrame_mem_expDomain_of_isCompact g p hcptR
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  -- a complete pullback extension around the support of the profile
  obtain ⟨gExt, hcomplete, B₁, hbB₁, hB₁R, hmetric⟩ :=
    exists_complete_pullback_extension g p hb0 hbR hloc
  have hdom₁ : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B₁) (expDomain g p) :=
    fun z hz => hdomR z (Metric.closedBall_subset_ball hB₁R hz)
  have hcurvExt : ∀ z : E, ‖z‖ < B₁ →
      CheegerGromovCompactness.curvDerivNorm 0 gExt z ≤ (r ^ 2)⁻¹ := by
    intro z hz
    rw [curvDerivNorm_pullback_extension_eq g p gExt hB₁R.le hloc hmetric hz 0]
    apply hRmR
    have hzR : z ∈ Metric.ball (0 : E) R := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hz.trans hB₁R
    exact (riemannianEDistOf_framedExpMap_le g p (hdomR z hzR)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (hb0.trans_lt hbR)).2
        (by simpa only [Metric.mem_ball, dist_zero_right] using hzR))
  have hsec : ∀ z : E, ‖z‖ < B₁ → SectionalBoundedBelowAt gExt z (-(r ^ 2)⁻¹) :=
    fun z hz => sectionalBoundedBelowAt_neg_of_curvDerivNorm_le gExt z
      (inv_nonneg.2 (sq_nonneg r)) (hcurvExt z hz)
  have hcurv : ∀ z : E, ‖z‖ < B₁ → ∀ v w : TangentSpace 𝓘(ℝ, E) z,
      gExt.inner z
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita gExt) z) v w w) v ≤
        (r ^ 2)⁻¹ * gExt.inner z v v * gExt.inner z w w :=
    fun z hz v w => inner_riemannOp_le_of_curvDerivNorm_le gExt z (hcurvExt z hz) v w
  -- the local sheet form of the cover sum at `y₀`
  have hFsupp := support_coverProfile_subset (E := E) hr
  have hFs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (coverProfile (E := E) r) :=
    (contDiff_coverProfile hr).contMDiff
  obtain ⟨Z, Φ, W, hW, hy₀W, hZ, hrep⟩ := exists_coverSum_eq_sum_sheets g p hb0 hbR hloc y₀
  set A : M → ℝ := coverSum g p R (coverProfile r) with hA_def
  have hAsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ A :=
    contMDiff_coverSum g p hb0 hbR hloc (contDiff_coverProfile hr) hFsupp
  let h : E → M → ℝ := fun z y => coverProfile r ((Φ z).symm y)
  have hhs : ∀ z ∈ Z, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (h z) (Φ z).target := fun z _ =>
    hFs.comp_contMDiffOn (Φ z).contMDiffOn_invFun
  have hy₀T : ∀ z ∈ Z, y₀ ∈ (Φ z).target := fun z hz => (hZ z hz).2.2.2.2.2 hy₀W
  have hhat : ∀ z ∈ Z, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (h z) y₀ := fun z hz =>
    (hhs z hz y₀ (hy₀T z hz)).contMDiffAt ((Φ z).open_target.mem_nhds (hy₀T z hz))
  have hsum_eq : A =ᶠ[𝓝 y₀] ∑ z ∈ Z, h z :=
    Filter.eventually_of_mem (hW.mem_nhds hy₀W) fun y hy => by
      rw [Finset.sum_apply]
      exact hrep _ hFsupp y hy
  have hsum_smooth : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (∑ z ∈ Z, h z) y₀ := by
    have : (∑ z ∈ Z, h z) = fun y => ∑ z ∈ Z, h z y := by
      funext y
      exact Finset.sum_apply y Z h
    rw [this]
    exact contMDiffAt_finsetSum fun z hz => hhat z hz
  -- each sheet term on the cover
  have hy₀π : ∀ z ∈ Z, framedExpMap g p z = y₀ := fun z hz => (hZ z hz).2.1
  have hzB₁ : ∀ z ∈ Z, ‖z‖ < B₁ := fun z hz => by
    have := (hZ z hz).1
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans_lt hbB₁
  have hcomp_eq : ∀ z ∈ Z, (h z ∘ framedExpMap g p) =ᶠ[𝓝 z] coverProfile r := by
    intro z hz
    filter_upwards [(Φ z).open_source.mem_nhds (hZ z hz).2.2.1] with x hx
    change coverProfile r ((Φ z).symm (framedExpMap g p x)) = coverProfile r x
    rw [(hZ z hz).2.2.2.2.1 hx]
    exact congrArg (coverProfile r) ((Φ z).left_inv hx)
  have hcompat : ∀ z ∈ Z, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (h z ∘ framedExpMap g p) z :=
    fun z hz => hFs.contMDiffAt.congr_of_eventuallyEq (hcomp_eq z hz)
  -- the number of sheets is at most `N₀`
  have hcard : (Z.card : ℝ) ≤ ((fiberCount g p p r).toNat : ℝ) := by
    rcases Z.eq_empty_or_nonempty with hZe | ⟨z₀, hz₀⟩
    · rw [hZe, Finset.card_empty, Nat.cast_zero]
      exact Nat.cast_nonneg _
    have hfin : fiberCount g p p r < ⊤ :=
      fiberCount_lt_top g p p (by rw [hR_def]; linarith : r < R) hloc
    have hdist : riemannianEDistOf g p y₀ < ENNReal.ofReal (15 * r / 32) := by
      rw [← hy₀π z₀ hz₀]
      have hz₀b : ‖z₀‖ ≤ b := by
        have := (hZ z₀ hz₀).1
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      exact (riemannianEDistOf_framedExpMap_le g p (hdomR z₀ (Metric.closedBall_subset_ball hbR
        (hZ z₀ hz₀).1))).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
          (by rw [hb_def] at hz₀b; linarith))
    have hF2 := fiberCount_le_fiberCount_center_of_dist_lt g (ρ := 15 * r / 32) hdist
      (by rw [hR_def]; linarith) hdomR hloc
    have hsub : (Z : Set E) ⊆
        {z : E | z ∈ Metric.ball (0 : E) (15 * r / 32) ∧ framedExpMap g p z = y₀} :=
      fun z hz => ⟨Metric.closedBall_subset_ball (by rw [hb_def]; linarith) (hZ z hz).1,
        hy₀π z hz⟩
    have hle : (Z.card : ℕ∞) ≤ fiberCount g p p r := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact (Set.encard_le_encard hsub).trans (hF2.trans
        (fiberCount_mono g p p (by linarith : 15 * r / 32 + 15 * r / 32 ≤ r)))
    have hle' : Z.card ≤ (fiberCount g p p r).toNat := by
      have h1 := ENat.toNat_le_toNat hle hfin.ne
      rwa [ENat.toNat_natCast] at h1
    exact_mod_cast hle'
  -- germ-replace each sheet by a globally smooth function
  have hglob : ∀ z ∈ Z, ∃ Hz : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ Hz ∧ Hz =ᶠ[𝓝 y₀] h z :=
    fun z hz => DifferentialGeometry.exists_smooth_germ (Φ z).open_target (hy₀T z hz) (hhs z hz)
  choose! Hs hHs hHeq using hglob
  have hsumH : A =ᶠ[𝓝 y₀] fun y => ∑ z ∈ Z, Hs z y := by
    have hall : ∀ᶠ y in 𝓝 y₀, ∀ z ∈ Z, Hs z y = h z y :=
      (Filter.eventually_all_finset Z).2 hHeq
    filter_upwards [hsum_eq, hall] with y hy hyall
    rw [hy, Finset.sum_apply]
    exact Finset.sum_congr rfl fun z hz => (hyall z hz).symm
  have hY0 := metric_inner_self_nonneg g y₀ Y
  have hD : 0 ≤ CutoffProfile.derivBound := CutoffProfile.derivBound_nonneg
  rw [Geometry.Connection.hessFun_congr g hsumH, hessFun_finset_sum_of_contMDiff g Z hHs y₀ Y Y]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ z ∈ Z, |hessFun g (Hs z) y₀ Y Y| ≤
      ∑ _z ∈ Z, 320 * CutoffProfile.derivBound / r ^ 2 * g.inner y₀ Y Y := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hzR : z ∈ Metric.ball (0 : E) R := by
          rw [Metric.mem_ball, dist_zero_right]
          exact (hzB₁ z hz).trans hB₁R
        have hlocz := hloc ⟨z, hzR⟩
        obtain ⟨v, hv⟩ : ∃ v : E,
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (framedExpMap g p) z v = Y :=
          ⟨(hlocz.mfderivToContinuousLinearEquiv (by simp)).symm Y,
            (hlocz.mfderivToContinuousLinearEquiv (by simp)).apply_symm_apply Y⟩
        have hgerm : (Hs z ∘ framedExpMap g p) =ᶠ[𝓝 z] coverProfile r := by
          have hπc : ContinuousAt (framedExpMap g p) z := hlocz.contMDiffAt.continuousAt
          have hH' : Hs z =ᶠ[𝓝 (framedExpMap g p z)] h z := by
            rw [hy₀π z hz]
            exact hHeq z hz
          have h1 : (Hs z ∘ framedExpMap g p) =ᶠ[𝓝 z] (h z ∘ framedExpMap g p) :=
            hπc.tendsto.eventually hH'
          exact h1.trans (hcomp_eq z hz)
        have htr := hessFun_eq_hessFun_comp_of_pullback_extension g p gExt hB₁R.le hloc hmetric
          (hzB₁ z hz) (hy₀π z hz) (hHs z hz) v v
        rw [Geometry.Connection.hessFun_congr gExt hgerm] at htr
        have hb := abs_hessFun_coverProfile_le_of_pullback_extension g p gExt hcomplete hr hdom₁
          hmetric hsec hcurv (hzB₁ z hz) v
        have hmet : g.inner y₀ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (framedExpMap g p) z v)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (framedExpMap g p) z v) = gExt.inner z v v := by
          rw [hmetric z (hzB₁ z hz).le v v, hy₀π z hz]
        rw [← hv, htr, hmet]
        exact hb
    _ = Z.card * (320 * CutoffProfile.derivBound / r ^ 2 * g.inner y₀ Y Y) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((fiberCount g p p r).toNat : ℝ) * (320 * CutoffProfile.derivBound / r ^ 2 *
          g.inner y₀ Y Y) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end CoverSumHessian

section Theorem

universe u

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **Theorem W0 for a single metric, with the Hessian.** There is `C = C(n) > 0` such that for
every Riemannian manifold `(M, g)` modelled on `E` (not assumed complete, compact or connected),
every `p ∈ M` and every `r > 0` such that the closure of `B(p, 2r)` is compact and `|Rm| ≤ r⁻²`
on `B(p, 2r)`, there is a smooth `w : M → [0, 1]` with `w = 1` on `B(p, r/4)`,
`tsupport w ⊆ B(p, r/2)`, `|∇w| ≤ C/r` and the two-sided Hessian bound
`|Hess w(v, v)| ≤ C/r² |v|²`. It is the cutoff of `exists_metricCutoff_of_curvature_bound`
(the same `w = Φ(A / N₀)`), with the full Hessian controlled instead of only its trace. -/
theorem exists_metricCutoff_hessian_of_curvature_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) {r : ℝ},
      0 < r →
      IsCompact (closure {y | riemannianEDistOf g p y < ENNReal.ofReal (2 * r)}) →
      (∀ y, riemannianEDistOf g p y < ENNReal.ofReal (2 * r) →
        CheegerGromovCompactness.curvDerivNorm 0 g y ≤ (r ^ 2)⁻¹) →
      ∃ w : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ y, w y ∈ Icc (0 : ℝ) 1) ∧
        (∀ y, riemannianEDistOf g p y < ENNReal.ofReal (r / 4) → w y = 1) ∧
        tsupport w ⊆ {y | riemannianEDistOf g p y < ENNReal.ofReal (r / 2)} ∧
        ∀ y, Real.sqrt (g.inner y (gradientFun g w y) (gradientFun g w y)) ≤ C / r ∧
          ∀ v : TangentSpace 𝓘(ℝ, E) y, |hessFun g w y v v| ≤ C / r ^ 2 * g.inner y v v := by
  set n : ℕ := Module.finrank ℝ E with hn_def
  set D : ℝ := CutoffProfile.derivBound with hD_def
  have hD : 0 ≤ D := CutoffProfile.derivBound_nonneg
  set DW : ℝ := 17 ^ n * Real.exp (((n - 1 : ℕ) : ℝ) * (17 / 16)) with hDW_def
  have hDW : 0 < DW := by positivity
  set κ₀ : ℝ := 4 * DW with hκ₀_def
  have hκ₀ : 0 < κ₀ := by positivity
  refine ⟨κ₀ * (16 * D) * D + κ₀ ^ 2 * D * (16 * D) ^ 2 + κ₀ * D * (320 * D) + 1,
    by positivity, ?_⟩
  intro M _ _ _ _ _ g p r hr hcpt hRm
  -- standing data at radius `R = 3r/2`
  set R : ℝ := 3 / 2 * r with hR_def
  have hRπ : R < Real.pi / 2 * r := by
    rw [hR_def]
    nlinarith [Real.pi_gt_three]
  have hcptR := isCompact_closure_ball_of_le g p (by rw [hR_def]; linarith : R ≤ 2 * r) hcpt
  have hRmR : ∀ y, riemannianEDistOf g p y < ENNReal.ofReal R →
      CheegerGromovCompactness.curvDerivNorm 0 g y ≤ (r ^ 2)⁻¹ := fun y hy =>
    hRm y (hy.trans_le (ENNReal.ofReal_le_ofReal (by rw [hR_def]; linarith)))
  have hloc := isLocalDiffeomorphOn_framedExpMap_of_curvDerivNorm_le g p hr hRπ hcptR hRmR
  have hdomR : ∀ z ∈ Metric.ball (0 : E) R, normalFrame g p z ∈ expDomain g p := fun z hz =>
    normalFrame_mem_expDomain_of_isCompact g p hcptR
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  -- the normalization `N₀`
  have hN₀fin : fiberCount g p p r < ⊤ :=
    fiberCount_lt_top g p p (by rw [hR_def]; linarith : r < R) hloc
  set N : ℝ := ((fiberCount g p p r).toNat : ℝ) with hN_def
  have hN1 : 1 ≤ N := by
    have h1 := one_le_fiberCount_self g p hr
    have h2 : 1 ≤ (fiberCount g p p r).toNat := by
      have := ENat.toNat_le_toNat h1 hN₀fin.ne
      simpa using this
    rw [hN_def]
    exact Nat.one_le_cast.2 h2
  have hN : 0 < N := one_pos.trans_le hN1
  -- the cover sum and the cutoff
  set A : M → ℝ := coverSum g p R (coverProfile r) with hA_def
  have hFsupp := support_coverProfile_subset (E := E) hr
  have hb0 : (0 : ℝ) ≤ 7 * r / 16 := by positivity
  have hbR : 7 * r / 16 < R := by rw [hR_def]; linarith
  have hAsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ A :=
    contMDiff_coverSum g p hb0 hbR hloc (contDiff_coverProfile hr) hFsupp
  set κ : ℝ := κ₀ / N with hκ_def
  have hκ : 0 < κ := div_pos hκ₀ hN
  have hw1 : ∀ y, riemannianEDistOf g p y < ENNReal.ofReal (r / 4) →
      (stepProfile κ ∘ A) y = 1 := by
    intro y hy
    have hD' := fiberCount_le_doublingConst_mul_fiberCount g p hr hRπ
      (by rw [hR_def]; linarith : 17 / 16 * r < R) hcptR hRmR hy
    have hfin' : fiberCount g p y (15 * r / 32) < ⊤ :=
      fiberCount_lt_top g p y (by rw [hR_def]; linarith : 15 * r / 32 < R) hloc
    have hV1 := fiberCount_le_ofReal_coverSum g p y (R := R) (a := 3 * r / 8)
      (b := 7 * r / 16) (b' := 15 * r / 32) (by rw [hR_def]; linarith) (by linarith)
      (fun z => (coverProfile_mem_Icc r z).1)
      (fun z hz => coverProfile_eq_one hr (by
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact hz.le)) hFsupp hfin'
    have hchain : (fiberCount g p p r : ℝ≥0∞) ≤ ENNReal.ofReal (DW * A y) := by
      rw [ENNReal.ofReal_mul hDW.le]
      exact hD'.trans (mul_le_mul_right hV1 _)
    rw [fiberCount_toENNReal_eq _ hN₀fin] at hchain
    have hNA : N ≤ DW * A y := by
      rcases (ENNReal.ofReal_le_ofReal_iff' (p := N) (q := DW * A y)).1 hchain with h | h
      · exact h
      · exact absurd h (not_le.2 hN)
    apply stepProfile_eq_one
    rw [hκ_def, hκ₀_def, div_mul_eq_mul_div, le_div_iff₀ hN]
    nlinarith
  refine ⟨stepProfile κ ∘ A, (contDiff_stepProfile κ).contMDiff.comp hAsmooth,
    fun y => stepProfile_mem_Icc κ (A y), hw1, ?_, ?_⟩
  · -- the support
    refine (tsupport_comp_subset (stepProfile_zero κ) A).trans ?_
    refine (tsupport_coverSum_subset g p hdomR hFsupp).trans fun y hy => ?_
    exact (show riemannianEDistOf g p y ≤ ENNReal.ofReal (7 * r / 16) from hy).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  · -- the derivative bounds
    intro y
    obtain ⟨hgA, -⟩ := coverSum_derivative_bounds g p hr hcpt hRm y
    change Real.sqrt (g.inner y (gradientFun g A y) (gradientFun g A y)) ≤ N * (16 / r * D) at hgA
    have hAd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) A y := hAsmooth.mdifferentiable (by simp) y
    have hgradw : gradientFun g (stepProfile κ ∘ A) y =
        deriv (stepProfile κ) (A y) • gradientFun g A y :=
      gradientFun_comp g ((contDiff_stepProfile κ).differentiable (by simp) _) hAd
    set GA := gradientFun g A y with hGA
    have hGA0 : 0 ≤ g.inner y GA GA := metric_inner_self_nonneg g y GA
    have hd1 := abs_deriv_stepProfile_le hκ.le (A y)
    have hd2 := abs_deriv_deriv_stepProfile_le κ (A y)
    have hκN : κ * N = κ₀ := by rw [hκ_def]; field_simp
    refine ⟨?_, fun v => ?_⟩
    · rw [hgradw, SmoothRiemannianMetric.metric_inner_smul_self, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq_eq_abs]
      calc |deriv (stepProfile κ) (A y)| * Real.sqrt (g.inner y GA GA) ≤
            (κ * D) * (N * (16 / r * D)) :=
            mul_le_mul hd1 hgA (Real.sqrt_nonneg _) (mul_nonneg hκ.le hD)
        _ = κ₀ * (16 * D) * D / r := by
            rw [← hκN]
            field_simp
        _ ≤ _ := by
            apply div_le_div_of_nonneg_right _ hr.le
            have : 0 ≤ κ₀ ^ 2 * D * (16 * D) ^ 2 + κ₀ * D * (320 * D) := by positivity
            linarith
    · have hv0 := metric_inner_self_nonneg g y v
      have hHA := coverSum_hessian_bound g p hr hcpt hRm y v
      change |hessFun g A y v v| ≤ N * (320 * D / r ^ 2) * g.inner y v v at hHA
      have hchain := hessFun_comp g (contDiff_stepProfile κ) hAsmooth y v v
      change hessFun g (stepProfile κ ∘ A) y v v = _ at hchain
      rw [hchain]
      -- `|dA(v)| ≤ |∇A| |v|`
      have hdA : mvfderiv 𝓘(ℝ, E) A y v = g.inner y GA v := (inner_gradientFun g A y v).symm
      have hcs := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g y GA v
      have hdA2 : mvfderiv 𝓘(ℝ, E) A y v * mvfderiv 𝓘(ℝ, E) A y v ≤
          (N * (16 / r * D)) ^ 2 * g.inner y v v := by
        rw [hdA, ← abs_mul_abs_self]
        have h1 : |g.inner y GA v| ≤ N * (16 / r * D) * Real.sqrt (g.inner y v v) :=
          hcs.trans (mul_le_mul_of_nonneg_right hgA (Real.sqrt_nonneg _))
        have h0 : 0 ≤ N * (16 / r * D) * Real.sqrt (g.inner y v v) := by positivity
        calc |g.inner y GA v| * |g.inner y GA v| ≤
            (N * (16 / r * D) * Real.sqrt (g.inner y v v)) *
              (N * (16 / r * D) * Real.sqrt (g.inner y v v)) :=
              mul_le_mul h1 h1 (abs_nonneg _) h0
          _ = (N * (16 / r * D)) ^ 2 * g.inner y v v := by
              rw [show ∀ a b : ℝ, a * b * (a * b) = a ^ 2 * (b * b) from fun a b => by ring,
                Real.mul_self_sqrt hv0]
      have hdA20 : 0 ≤ mvfderiv 𝓘(ℝ, E) A y v * mvfderiv 𝓘(ℝ, E) A y v := mul_self_nonneg _
      have e1 : |deriv (deriv (stepProfile κ)) (A y) * mvfderiv 𝓘(ℝ, E) A y v *
          mvfderiv 𝓘(ℝ, E) A y v| ≤ κ ^ 2 * D * ((N * (16 / r * D)) ^ 2 * g.inner y v v) := by
        rw [mul_assoc, abs_mul, abs_of_nonneg hdA20]
        exact mul_le_mul hd2 hdA2 hdA20 (by positivity)
      have e2 : |deriv (stepProfile κ) (A y) * hessFun g A y v v| ≤
          κ * D * (N * (320 * D / r ^ 2) * g.inner y v v) := by
        rw [abs_mul]
        exact mul_le_mul hd1 hHA (abs_nonneg _) (by positivity)
      calc |deriv (deriv (stepProfile κ)) (A y) * mvfderiv 𝓘(ℝ, E) A y v *
            mvfderiv 𝓘(ℝ, E) A y v + deriv (stepProfile κ) (A y) * hessFun g A y v v| ≤
            κ ^ 2 * D * ((N * (16 / r * D)) ^ 2 * g.inner y v v) +
              κ * D * (N * (320 * D / r ^ 2) * g.inner y v v) :=
            (abs_add_le _ _).trans (add_le_add e1 e2)
        _ = (κ₀ ^ 2 * D * (16 * D) ^ 2 + κ₀ * D * (320 * D)) / r ^ 2 * g.inner y v v := by
            rw [← hκN]
            field_simp
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ hv0
            apply div_le_div_of_nonneg_right _ (by positivity)
            have : 0 ≤ κ₀ * (16 * D) * D := by positivity
            linarith

end Theorem

section FlowTheorem

universe u

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **Theorem W0 along a Ricci flow under (H4) (CP-G2b): the time-independent chart cutoff.**
Fix `A` and `C₁`. There is `C = C(n, A, C₁) > 0` such that the following holds for every
smooth Ricci flow `g` (the repository's `IsRicciFlowOn`; not assumed complete, compact, connected
or noncollapsed) on a manifold modelled on `E`, every slab `[t₁, t₂]` of its times with
`t₂ - t₁ ≤ A r²`, and every `p`, `r > 0`, writing `B(ρ)` for the `g t₂`-ball `B_{g t₂}(p, ρ)`:
* (H2) the closure of `B(2r)` is compact;
* (H3) `|Rm_{g s}| ≤ r⁻²` on `B(2r)` for all `s ∈ [t₁, t₂]`;
* (H4) `|∇Rm_{g s}| ≤ C₁ / (r² √(s - t₁))` on `B(r/2)` for all interior times `s ∈ (t₁, t₂)`
  (the shape of Shi's local estimate, integrable at `t₁`).

Then there is ONE smooth function `w : M → [0, 1]`, built at the reference time `t₂`, with
`w = 1` on `B(r/4)` and `tsupport w ⊆ B(r/2)`, such that at EVERY time `s ∈ [t₁, t₂]`:
`|∇w|_{g s} ≤ C / r`, `|Δ_{g s} w| ≤ C / r²`, and `Δ_{g s} w = 0` on `B(r/4)`.

No sign condition on `A` or `C₁` is needed (R-AIR4 AD-5): for `A < 0` the slab condition
`t₂ - t₁ ≤ A r²` contradicts `t₁ < t₂`, and for `C₁ < 0` (H4) implies (H4) with `C₁ = 0`. -/
theorem exists_flowCutoff_of_curvature_bound (A C₁ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [SigmaCompactSpace M] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
      {J : Set ℝ}, RicciFlow.Geometry.IsRicciFlowOn g J →
      ∀ {t₁ t₂ r : ℝ} (p : M), t₁ < t₂ → Icc t₁ t₂ ⊆ J → 0 < r → t₂ - t₁ ≤ A * r ^ 2 →
      IsCompact (closure {y | riemannianEDistOf (g t₂) p y < ENNReal.ofReal (2 * r)}) →
      (∀ s ∈ Icc t₁ t₂, ∀ y, riemannianEDistOf (g t₂) p y < ENNReal.ofReal (2 * r) →
        CheegerGromovCompactness.curvDerivNorm 0 (g s) y ≤ (r ^ 2)⁻¹) →
      (∀ s ∈ Ioo t₁ t₂, ∀ y, riemannianEDistOf (g t₂) p y < ENNReal.ofReal (r / 2) →
        CheegerGromovCompactness.curvDerivNorm 1 (g s) y ≤ C₁ / (r ^ 2 * Real.sqrt (s - t₁))) →
      ∃ w : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ y, w y ∈ Icc (0 : ℝ) 1) ∧
        (∀ y, riemannianEDistOf (g t₂) p y < ENNReal.ofReal (r / 4) → w y = 1) ∧
        tsupport w ⊆ {y | riemannianEDistOf (g t₂) p y < ENNReal.ofReal (r / 2)} ∧
        ∀ s ∈ Icc t₁ t₂, ∀ y,
          Real.sqrt ((g s).inner y (gradientFun (g s) w y) (gradientFun (g s) w y)) ≤ C / r ∧
          |laplacian (Geometry.Connection.LeviCivita (g s)) (g s) w y| ≤ C / r ^ 2 ∧
          (laplacian (Geometry.Connection.LeviCivita (g s)) (g s) w y ≠ 0 →
            ENNReal.ofReal (r / 4) ≤ riemannianEDistOf (g t₂) p y) := by
  -- `A < 0`: the slab condition cannot hold
  wlog hA : 0 ≤ A generalizing A
  · obtain ⟨C, hC, -⟩ := this 0 le_rfl
    refine ⟨C, hC, ?_⟩
    intro M _ _ _ _ _ g J hg t₁ t₂ r p h12 hJ hr hA12
    have hneg : A * r ^ 2 < 0 := mul_neg_of_neg_of_pos (not_le.1 hA) (pow_pos hr 2)
    exact absurd hA12 (not_le.2 (by linarith))
  -- `C₁ < 0`: (H4) implies (H4) with `C₁ = 0`
  wlog hC₁ : 0 ≤ C₁ generalizing C₁
  · obtain ⟨C, hC, hcut⟩ := this 0 le_rfl
    refine ⟨C, hC, ?_⟩
    intro M _ _ _ _ _ g J hg t₁ t₂ r p h12 hJ hr hA12 hcpt hRm hDRm
    refine hcut M g hg p h12 hJ hr hA12 hcpt hRm fun s hs y hy => (hDRm s hs y hy).trans ?_
    exact div_le_div_of_nonneg_right (not_le.1 hC₁).le (by positivity)
  obtain ⟨C₀, hC₀, hcut⟩ := exists_metricCutoff_hessian_of_curvature_bound.{u} E
  set L : ℝ := Real.exp (2 * ((Module.finrank ℝ E : ℝ) ^ 2 * A)) with hL_def
  have hL0 : 0 < L := Real.exp_pos _
  set Cg : ℝ := Real.sqrt L * C₀ with hCg_def
  set CΔ : ℝ := (Module.finrank ℝ E : ℝ) * ((C₀ + 6 * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) *
    C₁ * (L * Real.sqrt L) * Real.sqrt A * C₀) * L) with hCΔ_def
  have hCg : 0 ≤ Cg := by positivity
  have hCΔ : 0 ≤ CΔ := by positivity
  refine ⟨Cg + CΔ + 1, by positivity, ?_⟩
  intro M _ _ _ _ _ g J hg t₁ t₂ r p h12 hJ hr hA12 hcpt hRm hDRm
  have ht₂ : t₂ ∈ Icc t₁ t₂ := right_mem_Icc.2 h12.le
  obtain ⟨w, hws, hw01, hw1, hwsupp, hwb⟩ :=
    hcut M (g t₂) p hr hcpt (fun y hy => hRm t₂ ht₂ y hy)
  refine ⟨w, hws, hw01, hw1, hwsupp, fun s hs y => ?_⟩
  have hr2 : 0 < r ^ 2 := by positivity
  -- `Δ_{g s} w = 0` on `B(p, r/4)`, where `w ≡ 1`
  have hlast : laplacian (Geometry.Connection.LeviCivita (g s)) (g s) w y ≠ 0 →
      ENNReal.ofReal (r / 4) ≤ riemannianEDistOf (g t₂) p y := by
    intro hne
    by_contra hlt
    apply hne
    have hopen : IsOpen {z | riemannianEDistOf (g t₂) p z < ENNReal.ofReal (r / 4)} :=
      isOpen_lt (continuous_riemannianEDist (g t₂) p) continuous_const
    have hev : w =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds (not_le.1 hlt)) fun z hz => hw1 z hz
    rw [laplacian_congr_of_eventuallyEq _ (g s) hws.contMDiffAt contMDiffAt_const hev,
      laplacian_const]
  by_cases hy : y ∈ tsupport w
  · -- on the support: Lemma T at `y`
    have hyB : riemannianEDistOf (g t₂) p y < ENNReal.ofReal (r / 2) := hwsupp hy
    have hyB2 : riemannianEDistOf (g t₂) p y < ENNReal.ofReal (2 * r) :=
      hyB.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    obtain ⟨hG, hH⟩ := hwb y
    have hLb : Real.exp (2 * ((Module.finrank ℝ E : ℝ) ^ 2 * (r ^ 2)⁻¹) * (t₂ - t₁)) ≤ L := by
      apply Real.exp_le_exp.2
      have h1 : (r ^ 2)⁻¹ * (t₂ - t₁) ≤ A := by
        rw [inv_mul_le_iff₀ hr2]
        linarith
      have h2 : 0 ≤ (Module.finrank ℝ E : ℝ) ^ 2 := by positivity
      nlinarith
    obtain ⟨hTg, hTl⟩ := flow_derivative_bounds_of_hessFun_bound g hg h12 hJ hws (x := y)
      (K₀ := (r ^ 2)⁻¹) (K₁ := C₁ / r ^ 2) (G := C₀ / r) (B := C₀ / r ^ 2) (L := L)
      (by positivity) (by positivity) hLb (fun σ hσ => hRm σ hσ y hyB2)
      (fun σ hσ => by rw [div_div]; exact hDRm σ hσ y hyB) hG hH hs
    refine ⟨?_, ?_, hlast⟩
    · calc _ ≤ Real.sqrt L * (C₀ / r) := hTg
        _ = Cg / r := by rw [hCg_def]; ring
        _ ≤ (Cg + CΔ + 1) / r := div_le_div_of_nonneg_right (by linarith) hr.le
    · have hsq : Real.sqrt (t₂ - t₁) ≤ Real.sqrt A * r := by
        rw [← Real.sqrt_sq hr.le, ← Real.sqrt_mul hA]
        exact Real.sqrt_le_sqrt (by linarith)
      set K := 6 * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) with hK_def
      have hK : 0 ≤ K := by positivity
      have hkey : K * (C₁ / r ^ 2) * (L * Real.sqrt L) * Real.sqrt (t₂ - t₁) * (C₀ / r) ≤
          K * C₁ * (L * Real.sqrt L) * Real.sqrt A * C₀ / r ^ 2 := by
        have h0 : 0 ≤ K * (C₁ / r ^ 2) * (L * Real.sqrt L) * (C₀ / r) := by positivity
        calc _ = K * (C₁ / r ^ 2) * (L * Real.sqrt L) * (C₀ / r) * Real.sqrt (t₂ - t₁) := by
              ring
          _ ≤ K * (C₁ / r ^ 2) * (L * Real.sqrt L) * (C₀ / r) * (Real.sqrt A * r) :=
              mul_le_mul_of_nonneg_left hsq h0
          _ = _ := by
              field_simp
      have hstep : C₀ / r ^ 2 + K * (C₁ / r ^ 2) * (L * Real.sqrt L) * Real.sqrt (t₂ - t₁) *
          (C₀ / r) ≤ (C₀ + K * C₁ * (L * Real.sqrt L) * Real.sqrt A * C₀) / r ^ 2 := by
        rw [add_div]
        linarith
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstep hL0.le)
        (Nat.cast_nonneg (Module.finrank ℝ E) : (0 : ℝ) ≤ Module.finrank ℝ E)
      refine hTl.trans (hmul.trans ?_)
      calc (Module.finrank ℝ E : ℝ) *
            ((C₀ + K * C₁ * (L * Real.sqrt L) * Real.sqrt A * C₀) / r ^ 2 * L) = CΔ / r ^ 2 := by
            rw [hCΔ_def]
            ring
        _ ≤ (Cg + CΔ + 1) / r ^ 2 := div_le_div_of_nonneg_right (by linarith) hr2.le
  · -- off the support everything vanishes
    have hev : w =ᶠ[𝓝 y] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hy
    refine ⟨?_, ?_, hlast⟩
    · rw [gradientFun_eq_zero_of_eventuallyEq_const (g s) hev]
      simp only [map_zero, Real.sqrt_zero]
      positivity
    · rw [laplacian_congr_of_eventuallyEq _ (g s) hws.contMDiffAt contMDiffAt_const hev,
        laplacian_const, abs_zero]
      positivity

end FlowTheorem

end RicciFlow.Geometry.ChartCutoff

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonFiber
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.Convexity
import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
import DifferentialGeometry.Geometry.Comparison.RadialLength
import DifferentialGeometry.Geometry.Metric.Construction.CompactPerturbationCompleteness
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.SectionalFromCurvatureBound
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalOrthonormalTrace
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalIsometry
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-!
# The two-sided Hessian of the cover norm

Let `π = framedExpMap g p` be a local diffeomorphism on `B(0, R)` (Lemma C). A **complete pullback
extension** is a complete metric `gExt` on the model space `E` that agrees with `π^* g` on a
closed ball `B̄(0, B)`, `B < R`. On `(E, gExt)` the radial segments from `0` are minimizing up to
radius `B`, even when `π` wraps around a collapsed region of `M`, so the classical comparison
theorems for the distance from `0` apply to the Euclidean norm `‖·‖` on `B(0, B)`.

This file proves the existence of complete pullback extensions and Lemma H of the W0 design: if
`|Rm| ≤ r⁻²` on `B(p, R)` and `R < (π / 2) r`, then at every `z` with `0 < ‖z‖ < B` and for every
`Y`,

`-gExt(Y, Y) / ‖z‖ ≤ Hess ‖·‖ (Y, Y) ≤ (1 / ‖z‖ + 1 / r) gExt(Y, Y)`.

The upper bound is the Hessian comparison for minimizing geodesics under `sec ≥ -r⁻²`
(DifferentialGeometry, `branchHess_le_of_minimizing_of_sectional_lower_bound`); the lower bound
comes from the positivity of `Hess (½‖·‖²)` below the conjugate radius under `sec ≤ r⁻²`
(DifferentialGeometry, `hess_half_norm_sq_pos_of_pullback_extension`) and `|∇‖·‖| ≤ 1`.

## Main results

- `exists_complete_pullback_extension`: complete pullback extensions exist.
- `ofReal_norm_le_pathELength_of_pullback_extension`: `‖η b‖ ≤ length_{gExt}(η)` for curves
  from `0` (radial segments minimize).
- `hessFun_norm_le_of_pullback_extension`: **Lemma H**, upper Hessian bound.
- `inner_gradientFun_norm_le_one_of_pullback_extension`: `|∇‖·‖| ≤ 1`.
- `laplacian_norm_le_of_pullback_extension`,
  `neg_inv_norm_le_laplacian_norm_of_pullback_extension`: the two-sided Laplacian bound
  `-1/‖z‖ ≤ Δ‖·‖ ≤ n (1/‖z‖ + √(-K))`.
- `curvDerivNorm_pullback_extension_eq`: the curvature of `gExt` is that of `g` (model `E`).
- `laplacian_eq_laplacian_comp_of_pullback_extension`,
  `inner_gradientFun_le_of_pullback_extension`: transfer of `Δ` and `|∇|` along `π`.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `pullback_extension_inner_zero` from private
`extension_inner_zero` in `Geometry/Exponential/NormalCoordinates/Convexity.lean`;
`ofReal_norm_le_pathELength_of_pullback_extension` from
`mapsTo_ball_of_pathELength_lt_of_pullback_extension` in
`Geometry/Exponential/NormalCoordinates/MetricExtension.lean`. Changes: the first lemma is renamed
and stated publicly; the second takes over part of DG's proof (the extended metric and the radial
lower bound) as a separate lower bound for the length.
-/

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace RicciFlow.Geometry.ChartCutoff

open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open Exponential NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Extension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- **Complete pullback extensions exist.** If `π = framedExpMap g p` is a local diffeomorphism
on `B(0, R)` and `0 ≤ B < R`, there is a complete Riemannian metric `gExt` on `E` and a radius
`B < B₁ < R` such that `gExt = π^* g` on the closed ball `B̄(0, B₁)`. -/
theorem exists_complete_pullback_extension (g : SmoothRiemannianMetric I M) (p : M)
    {R B : ℝ} (hB : 0 ≤ B) (hBR : B < R)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (framedExpMap g p) (Metric.ball (0 : E) R)) :
    ∃ gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E, RiemannianMetricComplete gExt ∧
      ∃ B₁ : ℝ, B < B₁ ∧ B₁ < R ∧ ∀ z : E, ‖z‖ ≤ B₁ → ∀ v w : E,
        gExt.inner z v w = g.inner (framedExpMap g p z)
          (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
          (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w) := by
  classical
  set B₁ : ℝ := (2 * B + R) / 3 with hB₁_def
  set B₂ : ℝ := (B + 2 * R) / 3 with hB₂_def
  have hB₁ : B < B₁ := by rw [hB₁_def]; linarith
  have hB₁B₂ : B₁ < B₂ := by rw [hB₁_def, hB₂_def]; linarith
  have hB₂R : B₂ < R := by rw [hB₂_def]; linarith
  have hB₁pos : 0 < B₁ := hB.trans_lt hB₁
  let U : TopologicalSpace.Opens E := ⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) U.isOpen)
  let f : U → M := fun z => framedExpMap g p z
  have hf : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ f := isLocalDiffeomorph_restrict_open U hloc
  let gU : SmoothRiemannianMetric 𝓘(ℝ, E) U := localPullMetric g f hf
  let χ : ContDiffBump (0 : E) := ⟨B₁, B₂, hB₁pos, hB₁B₂⟩
  have hχs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (χ : E → ℝ) := χ.contDiff.contMDiff
  have hχ01 : ∀ x, (χ : E → ℝ) x ∈ Icc (0 : ℝ) 1 := fun x => ⟨χ.nonneg, χ.le_one⟩
  have hχsupp : tsupport (χ : E → ℝ) ⊆ (U : Set E) := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball hB₂R
  have hχcpt : IsCompact (tsupport (χ : E → ℝ)) := by
    rw [χ.tsupport_eq]
    exact isCompact_closedBall _ _
  have hVU : Metric.closedBall (0 : E) B₁ ⊆ (U : Set E) :=
    Metric.closedBall_subset_ball (hB₁B₂.trans hB₂R)
  refine ⟨(flatModelMetric E).bumpExtendOpen U gU χ hχs hχ01 hχsupp,
    RiemannianMetricComplete.bumpExtend_complete _ RiemannianMetricComplete.flatModel_complete
      U gU _ hχs hχ01 hχsupp hχcpt,
    B₁, hB₁, hB₁B₂.trans hB₂R, fun z hz v w => ?_⟩
  have hzmem : z ∈ Metric.closedBall (0 : E) B₁ := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  rw [bumpExtendOpen_eq_gU_on (flatModelMetric E) U gU χ hχs hχ01 hχsupp
    (Metric.closedBall (0 : E) B₁) (fun x hx => χ.one_of_mem_closedBall hx) hVU z hzmem v w]
  change g.inner (f ⟨z, hVU hzmem⟩) (mfderiv 𝓘(ℝ, E) I f ⟨z, hVU hzmem⟩ v)
    (mfderiv 𝓘(ℝ, E) I f ⟨z, hVU hzmem⟩ w) = _
  rw [mfderiv_restrict_open (framedExpMap g p) U ⟨z, hVU hzmem⟩]
  rfl

/-- The radial Gauss bound for a pullback extension: `⟪z, v⟫ ≤ ‖z‖ |v|_{gExt}` on `B̄(0, B)`. -/
theorem inner_le_norm_mul_sqrt_of_pullback_extension (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) {B : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    {z : E} (hz : ‖z‖ ≤ B) (v : E) :
    inner ℝ z v ≤ ‖z‖ * Real.sqrt (gExt.inner z v v) := by
  rw [hmetric z hz v v]
  exact (le_abs_self _).trans (framedExpMap_radial_lower_bound g p v
    (hdom (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)))

/-- **Curves from the origin are at least as long as their Euclidean displacement.** For a
complete pullback extension `gExt` on `B̄(0, B)`, every `C¹` curve `η` with `η a = 0` satisfies
`min(‖η b‖, B) ≤ length_{gExt}(η)`; in particular `‖η b‖ ≤ length_{gExt}(η)` when `‖η b‖ < B`. -/
theorem ofReal_norm_le_pathELength_of_pullback_extension (g : SmoothRiemannianMetric I M)
    (p : M) (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) {B : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    {η : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hη : ContDiffOn ℝ 1 η (Icc a b)) (hηa : η a = 0)
    (hηb : ‖η b‖ < B) :
    let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) := ⟨gExt.toRiemannianMetric⟩
    ENNReal.ofReal ‖η b‖ ≤ Manifold.pathELength 𝓘(ℝ, E) η a b := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) := ⟨gExt.toRiemannianMetric⟩
  have hExt : ∀ (z : E) (v : TangentSpace 𝓘(ℝ, E) z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z v v)) := by
    intro z v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  by_cases hlen : Manifold.pathELength 𝓘(ℝ, E) η a b < ENNReal.ofReal (B - ‖η a‖)
  · have hmaps := mapsTo_ball_of_pathELength_lt_of_pullback_extension g p gExt hdom hmetric
      hab hη hlen
    have h := Manifold.norm_sub_le_pathELength_comp_of_radial_bound
      gExt.toContinuousRiemannianMetric hExt id hab hη (fun _ _ => contMDiffAt_id)
      (fun x hx v => by
        have hxB : ‖η x‖ ≤ B := by
          have := hmaps (Ioo_subset_Icc_self hx)
          rw [Metric.mem_ball, dist_zero_right] at this
          exact this.le
        simpa only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] using!
          inner_le_norm_mul_sqrt_of_pullback_extension g p gExt hdom hmetric hxB v)
    rw [hηa, norm_zero, sub_zero] at h
    exact h
  · rw [not_lt, hηa, norm_zero, sub_zero] at hlen
    exact (ENNReal.ofReal_le_ofReal hηb.le).trans hlen

/-- At the origin a pullback extension is the Euclidean inner product: `normalFrame` is a
`g_p`-isometry and `d π_0 = normalFrame`. -/
theorem pullback_extension_inner_zero (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) {B : ℝ} (hB : 0 ≤ B)
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    (v w : E) : gExt.inner (0 : E) v w = inner ℝ v w := by
  rw [hmetric 0 (by simpa only [norm_zero] using hB)]
  have h0 : normalFrame g p (0 : E) ∈ expDomain g p := by
    simpa only [map_zero] using zero_mem_expDomain g p
  have hF0 : framedExpMap g p (0 : E) = p := by
    rw [framedExpMap_apply, map_zero, expMap_zero]
  have hD0 : mfderiv 𝓘(ℝ, E) I (framedExpMap g p) (0 : E) =
      (normalFrame g p).toContinuousLinearMap := by
    rw [mfderiv_framedExpMap g p h0, map_zero]
    have hraw := mfderiv_expMap_at_zero g p
    have hcomp := congrArg
      (fun D : E →L[ℝ] E => D.comp (normalFrame g p).toContinuousLinearMap) hraw
    simpa only [ContinuousLinearMap.id_comp] using! hcomp
  rw [hF0, hD0]
  exact normalFrame_inner g p v w

end Extension

section HessianBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Lemma H (upper Hessian bound of the cover norm).** Let `gExt` be a complete pullback
extension on `B̄(0, B)` with `sec_{gExt} ≥ K`, `K ≤ 0`, on `B(0, B)`. At every `z` with
`0 < ‖z‖ < B`, `Hess_{gExt} ‖·‖ ≤ (1 / ‖z‖ + √(-K)) gExt`. The radial segment from `0` to `z` is
`gExt`-minimizing, even if `π` is far from injective. -/
theorem hessFun_norm_le_of_pullback_extension (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) (hcomplete : RiemannianMetricComplete gExt)
    {B K : ℝ} (hK : K ≤ 0)
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    (hsec : ∀ z : E, ‖z‖ < B → SectionalBoundedBelowAt gExt z K)
    {z : E} (hz0 : z ≠ 0) (hzB : ‖z‖ < B) (Y : E) :
    Geometry.Operator.hessFun gExt (fun x : E => ‖x‖) z Y Y ≤
      (1 / ‖z‖ + Real.sqrt (-K)) * gExt.inner z Y Y := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  have hB : 0 ≤ B := (norm_nonneg z).trans hzB.le
  have hgeo : ∀ {y : E} {t : ℝ}, ‖t • y‖ < B →
      intrinsicGeodesic gExt hExt (0 : E) y t = t • y := fun ht => by
    simpa only using!
      intrinsicGeodesic_zero_eq_smul_of_pullback_extension g p gExt hcomplete hdom hmetric ht
  let hom : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    { toPartialEquiv := PartialEquiv.ofSet (Metric.ball (0 : E) B)
      open_source := Metric.isOpen_ball
      open_target := Metric.isOpen_ball
      contMDiffOn_toFun := contMDiff_id.contMDiffOn
      contMDiffOn_invFun := contMDiff_id.contMDiffOn }
  let β : ExponentialInverseBranch gExt hExt (0 : E) :=
    { hom := hom
      hom_eq := by
        intro y hy
        have hy' : ‖y‖ < B := by
          simpa only [hom, PartialEquiv.ofSet_source, Metric.mem_ball, dist_zero_right] using hy
        change intrinsicGeodesic gExt hExt (0 : E) y 1 = y
        simpa only [one_smul] using hgeo (y := y) (t := 1) (by simpa only [one_smul] using hy') }
  have hbr : branchRadius gExt β = fun x : E => ‖x‖ := by
    funext x
    change Real.sqrt (gExt.inner (0 : E) x x) = ‖x‖
    rw [pullback_extension_inner_zero g p gExt hB hmetric, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg x)]
  set L : ℝ := ‖z‖ with hL_def
  have hL : 0 < L := norm_pos_iff.2 hz0
  set u : E := L⁻¹ • z with hu_def
  have hLu : L • u = z := by rw [hu_def, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hunorm : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le), inv_mul_cancel₀ hL.ne']
  have hu : gExt.inner (0 : E) u u = 1 := by
    rw [pullback_extension_inner_zero g p gExt hB hmetric, real_inner_self_eq_norm_sq, hunorm,
      one_pow]
  have hnorm_tu : ∀ t : ℝ, 0 ≤ t → ‖t • u‖ = t := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg ht, hunorm, mul_one]
  have hsrc : tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) (0 : E) (L • u) ∈
      β.hom.source := by
    change L • u ∈ Metric.ball (0 : E) B
    rw [Metric.mem_ball, dist_zero_right, hnorm_tu L hL.le]
    exact hzB
  have hγL : intrinsicGeodesic gExt hExt (0 : E) u L = z := by
    rw [hgeo (by rw [hnorm_tu L hL.le]; exact hzB), hLu]
  have hmin : ∀ η : ℝ → E, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η (Icc 0 L) → η 0 = 0 →
      η L = intrinsicGeodesic gExt hExt (0 : E) u L →
      Variation.arcLength gExt (intrinsicGeodesic gExt hExt (0 : E) u) 0 L ≤
        Variation.arcLength gExt η 0 L := by
    intro η hη hη0 hηL
    rw [hγL] at hηL
    have hγlen : Variation.arcLength gExt (intrinsicGeodesic gExt hExt (0 : E) u) 0 L = L := by
      unfold Variation.arcLength
      calc _ = ∫ _ in (0 : ℝ)..L, (1 : ℝ) := intervalIntegral.integral_congr (fun t _ =>
            (congrArg Real.sqrt ((intrinsicGeodesic_speedSq_eq gExt hExt (0 : E) u t).trans
              hu)).trans Real.sqrt_one)
        _ = L := by simp
    rw [hγlen]
    have hηC : ContDiffOn ℝ 1 η (Icc 0 L) := contMDiffOn_iff_contDiffOn.mp hη
    have hlow := ofReal_norm_le_pathELength_of_pullback_extension g p gExt hdom hmetric hL.le
      hηC hη0 (by rw [hηL]; exact hzB)
    simp only at hlow
    rw [hηL] at hlow
    have hlen := Geodesic.pathELength_eq_arcLength_of_enorm_eq gExt hL.le
      ((Geodesic.speedSqrt_integrableOn_Icc_of_C1 gExt hL.le hη).mono_set Ioo_subset_Icc_self)
      (fun t _ => hExt _ _)
    rw [hlen] at hlow
    have harc0 : 0 ≤ Variation.arcLength gExt η 0 L := by
      unfold Variation.arcLength
      exact intervalIntegral.integral_nonneg hL.le fun t _ => Real.sqrt_nonneg _
    exact (ENNReal.ofReal_le_ofReal_iff harc0).1 hlow
  have hsec' : ∀ t ∈ Icc (0 : ℝ) L,
      SectionalBoundedBelowAt gExt (intrinsicGeodesic gExt hExt (0 : E) u t) K := by
    intro t ht
    have htu : ‖t • u‖ < B := by rw [hnorm_tu t ht.1]; exact ht.2.trans_lt hzB
    rw [hgeo htu]
    exact hsec _ htu
  have hpt : intrinsicGeodesic gExt hExt (0 : E) (L • u) 1 = z := by
    rw [hgeo (by rw [one_smul, hnorm_tu L hL.le]; exact hzB), one_smul, hLu]
  have h := branchHess_le_of_minimizing_of_sectional_lower_bound gExt hExt (0 : E) u L K β hK hL
    hu hsrc hmin hsec' Y
  rw [hbr] at h
  have key : ∀ q : E, intrinsicGeodesic gExt hExt (0 : E) (L • u) 1 = q →
      Geometry.Operator.hessFun gExt (fun x : E => ‖x‖) q Y Y ≤
        modelRadialLogDeriv K L * gExt.inner q Y Y := by
    intro q hq
    subst hq
    exact h
  have hY : 0 ≤ gExt.inner z Y Y := metric_inner_self_nonneg gExt z Y
  exact (key z hpt).trans (mul_le_mul_of_nonneg_right (modelRadialLogDeriv_le hK hL) hY)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
/-- The Euclidean norm is smooth off the origin. -/
theorem contMDiffOn_norm_compl_zero :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : E => ‖x‖) {0}ᶜ :=
  contMDiffOn_iff_contDiffOn.2 fun _ hx => (contDiffAt_norm ℝ hx).contDiffWithinAt

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
/-- The derivative of the Euclidean norm off the origin: `d‖·‖_z v = ⟪z, v⟫ / ‖z‖`. -/
theorem norm_mul_fderiv_norm {z : E} (hz : z ≠ 0) (v : E) :
    ‖z‖ * fderiv ℝ (fun x : E => ‖x‖) z v = inner ℝ z v := by
  have hd : DifferentiableAt ℝ (fun x : E => ‖x‖) z :=
    (contDiffAt_norm ℝ hz (n := 1)).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun x : E => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
    simpa only [two_smul] using (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h2 := hd.hasFDerivAt.pow 2
  have h := congrArg (fun L : E →L[ℝ] ℝ => L v) (h2.unique h1)
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  linarith

omit [NeZero (Module.finrank ℝ E)] in
/-- **The gradient of the cover norm has length at most one** (the Gauss lemma). -/
theorem inner_gradientFun_norm_le_one_of_pullback_extension (g : SmoothRiemannianMetric I M)
    (p : M) (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) {B : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    {z : E} (hz0 : z ≠ 0) (hzB : ‖z‖ ≤ B) :
    gExt.inner z (Geometry.Operator.gradientFun gExt (fun x : E => ‖x‖) z)
      (Geometry.Operator.gradientFun gExt (fun x : E => ‖x‖) z) ≤ 1 := by
  set G : E := Geometry.Operator.gradientFun gExt (fun x : E => ‖x‖) z
  have hG := Geometry.Operator.inner_gradientFun gExt (fun x : E => ‖x‖) z G
  have hmv : mvfderiv 𝓘(ℝ, E) (fun x : E => ‖x‖) z G = fderiv ℝ (fun x : E => ‖x‖) z G := by
    simp only [mvfderiv, mfderiv_eq_fderiv]
    rfl
  have hz : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hgauss := inner_le_norm_mul_sqrt_of_pullback_extension g p gExt hdom hmetric hzB G
  have hd := norm_mul_fderiv_norm hz0 G
  set s : ℝ := Real.sqrt (gExt.inner z G G)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = gExt.inner z G G := Real.mul_self_sqrt (metric_inner_self_nonneg gExt z G)
  have hle : ‖z‖ * (s * s) ≤ ‖z‖ * s := by
    rw [hss, hG, hmv, hd]
    exact hgauss
  have hs1 : s ≤ 1 := by
    by_contra h
    have h' : 1 < s := not_le.1 h
    nlinarith [mul_pos hz (mul_pos (one_pos.trans h') (sub_pos.2 h'))]
  rw [← hss]
  nlinarith

/-- **Laplacian upper bound for the cover norm.** Under the hypotheses of the Hessian upper bound,
`Δ_{gExt} ‖·‖ ≤ n (1 / ‖z‖ + √(-K))` at every `z` with `0 < ‖z‖ < B`. -/
theorem laplacian_norm_le_of_pullback_extension (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) (hcomplete : RiemannianMetricComplete gExt)
    {B K : ℝ} (hK : K ≤ 0)
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    (hsec : ∀ z : E, ‖z‖ < B → SectionalBoundedBelowAt gExt z K)
    {z : E} (hz0 : z ≠ 0) (hzB : ‖z‖ < B) :
    Geometry.Operator.laplacian (Geometry.Connection.LeviCivita gExt) gExt
        (fun x : E => ‖x‖) z ≤
      (Module.finrank ℝ E : ℝ) * (1 / ‖z‖ + Real.sqrt (-K)) := by
  rw [Geometry.Operator.laplacian_eq_sum_hessFun_of_contMDiffOn_orthonormal gExt
    isOpen_compl_singleton contMDiffOn_norm_compl_zero hz0 (normalBasis gExt z)
    (normalBasis_inner gExt z)]
  calc ∑ i, Geometry.Operator.hessFun gExt (fun x : E => ‖x‖) z (normalBasis gExt z i)
          (normalBasis gExt z i) ≤
        ∑ _i : Fin (Module.finrank ℝ E), (1 / ‖z‖ + Real.sqrt (-K)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := hessFun_norm_le_of_pullback_extension g p gExt hcomplete hK hdom hmetric hsec
          hz0 hzB (normalBasis gExt z i)
        simp only [normalBasis_inner, ↓reduceIte, mul_one] at h
        exact h
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Laplacian lower bound for the cover norm.** If `sec_{gExt} ≤ K` on `B(0, B)` and
`K ‖z‖² < (π / 2)²`, then `Δ_{gExt} ‖·‖ ≥ -1 / ‖z‖` at `z` with `0 < ‖z‖ < B`: the Hessian of
`½‖·‖²` is positive below the conjugate radius and `|∇‖·‖| ≤ 1`. -/
theorem neg_inv_norm_le_laplacian_norm_of_pullback_extension (g : SmoothRiemannianMetric I M)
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
    {z : E} (hz0 : z ≠ 0) (hzB : ‖z‖ < B) (hsmall : K * ‖z‖ ^ 2 < (Real.pi / 2) ^ 2) :
    -(1 / ‖z‖) ≤ Geometry.Operator.laplacian (Geometry.Connection.LeviCivita gExt) gExt
        (fun x : E => ‖x‖) z := by
  have hz : 0 < ‖z‖ := norm_pos_iff.2 hz0
  let φ : ℝ → ℝ := fun t => 1 / 2 * t ^ 2
  have hφd : ∀ t, HasDerivAt φ t t := fun t => by
    simpa [φ] using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
  have hφ' : deriv φ = fun t => t := funext fun t => (hφd t).deriv
  have hφ'' : deriv (deriv φ) = fun _ => (1 : ℝ) := by
    rw [hφ']
    exact funext fun t => deriv_id t
  have hesmooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : E => φ ‖x‖) univ := by
    refine contMDiffOn_iff_contDiffOn.2 ?_
    exact ((contDiff_norm_sq ℝ).const_smul (1 / 2 : ℝ)).contDiffOn.congr fun x _ => by
      simp [φ, smul_eq_mul]
  have hpos : 0 ≤ Geometry.Operator.laplacian (Geometry.Connection.LeviCivita gExt) gExt
      (fun x : E => φ ‖x‖) z := by
    rw [Geometry.Operator.laplacian_eq_sum_hessFun_of_contMDiffOn_orthonormal gExt
      isOpen_univ hesmooth (mem_univ z) (normalBasis gExt z) (normalBasis_inner gExt z)]
    refine Finset.sum_nonneg fun i _ => ?_
    have hne : (normalBasis gExt z i : E) ≠ 0 := (normalBasis gExt z).ne_zero i
    exact (hess_half_norm_sq_pos_of_pullback_extension g p gExt hcomplete hdom hmetric hcurv
      hzB hsmall _ hne).le
  have hchain := Geometry.Operator.laplacian_comp_at
    (Geometry.Connection.LeviCivita gExt) gExt (phi := φ) (f := fun x : E => ‖x‖) (x := z)
    (fun t => (hφd t).differentiableAt) (by rw [hφ']; exact differentiableAt_id)
    (Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hz0) fun y hy =>
      ((contMDiffOn_norm_compl_zero y hy).contMDiffAt
        (isOpen_compl_singleton.mem_nhds hy)).mdifferentiableAt (by simp))
    (Geometry.Operator.gradientFun_mdiffOn gExt isOpen_compl_singleton
      contMDiffOn_norm_compl_zero hz0)
  rw [hφ'] at hchain
  simp only [deriv_id'', one_mul] at hchain
  have hgrad := inner_gradientFun_norm_le_one_of_pullback_extension g p gExt hdom hmetric hz0
    hzB.le
  rw [hchain] at hpos
  have hmul : -1 ≤ ‖z‖ * Geometry.Operator.laplacian (Geometry.Connection.LeviCivita gExt) gExt
      (fun x : E => ‖x‖) z := by linarith
  rw [show -(1 / ‖z‖) = (-1) / ‖z‖ by ring, div_le_iff₀ hz]
  linarith

end HessianBound


section Transfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

/-- **Sectional lower bound from a curvature bound.** If `|Rm| ≤ K` at `y`, then
`sec ≥ -K` at `y`. -/
theorem sectionalBoundedBelowAt_neg_of_curvDerivNorm_le
    (g : SmoothRiemannianMetric I N) (y : N) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : CheegerGromovCompactness.curvDerivNorm 0 g y ≤ K) :
    SectionalBoundedBelowAt g y (-K) := by
  have hdef : CheegerGromovCompactness.curvDerivNorm 0 g y =
      Real.sqrt (Tensor0SBundle.normSq0S g y 4
        (DifferentialGeometry.Geometry.Curvature.metricRm04At g y)) := by
    unfold CheegerGromovCompactness.curvDerivNorm CheegerGromovCompactness.curvDerivNormSq
    rw [show CheegerGromovCompactness.curvCovDeriv g 0 =
        DifferentialGeometry.Geometry.Curvature.metricRm04 g from rfl,
      DifferentialGeometry.Geometry.Curvature.metricRm04_apply]
  rw [hdef] at hK
  have hsq : Tensor0SBundle.normSq0S g y 4
      (DifferentialGeometry.Geometry.Curvature.metricRm04At g y) ≤ K ^ 2 := by
    set x := Tensor0SBundle.normSq0S g y 4
      (DifferentialGeometry.Geometry.Curvature.metricRm04At g y)
    by_cases hx : 0 ≤ x
    · have h1 := Real.sq_sqrt hx
      nlinarith [Real.sqrt_nonneg x]
    · have : 0 ≤ K ^ 2 := sq_nonneg _
      linarith
  have hsec := DifferentialGeometry.PDE.RicciFlow.sectionalBoundedBelowAt_neg_sqrt_of_normSq0S_le
    g y hsq
  rwa [Real.sqrt_sq hK0] at hsec

end Transfer

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **The curvature of a pullback extension.** If `π` is a local diffeomorphism on `B(0, R)` and
`gExt = π^* g` on `B̄(0, B)`, `B ≤ R`, then `|∇^q Rm_{gExt}|(z) = |∇^q Rm_g|(π z)` for
`‖z‖ < B`. (The model of `M` is `E` itself.) -/
theorem curvDerivNorm_pullback_extension_eq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) {R B : ℝ} (hBR : B ≤ R)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (framedExpMap g p)
      (Metric.ball (0 : E) R))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (framedExpMap g p) z w))
    {z : E} (hz : ‖z‖ < B) (q : ℕ) :
    CheegerGromovCompactness.curvDerivNorm q gExt z =
      CheegerGromovCompactness.curvDerivNorm q g (framedExpMap g p z) := by
  have hzR : z ∈ Metric.ball (0 : E) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.trans_le hBR
  obtain ⟨Φ, hzΦ, hFΦ⟩ := hloc ⟨z, hzR⟩
  let U : TopologicalSpace.Opens E :=
    ⟨Φ.source ∩ Metric.ball (0 : E) B, Φ.open_source.inter Metric.isOpen_ball⟩
  have hU : (U : Set E) ⊆ Φ.source := inter_subset_left
  have hmet : ∀ x ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, E) x,
      gExt.inner x v w = g.inner (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ : E → M) x v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ : E → M) x w) := by
    intro x hx v w
    have hev : (Φ : E → M) =ᶠ[𝓝 x] framedExpMap g p :=
      Filter.eventually_of_mem (Φ.open_source.mem_nhds hx.1) fun y hy => (hFΦ hy).symm
    rw [hev.mfderiv_eq, ← hFΦ hx.1]
    have hxB : ‖x‖ ≤ B := by
      have := hx.2
      rw [Metric.mem_ball, dist_zero_right] at this
      exact this.le
    exact hmetric x hxB v w
  have hzU : z ∈ U := ⟨hzΦ, by rw [Metric.mem_ball, dist_zero_right]; exact hz⟩
  have h := CheegerGromovCompactness.curvDerivNorm_eq_of_local_pullback gExt g Φ U hU hmet q
    ⟨z, hzU⟩
  rw [h]
  simp only
  rw [hFΦ hzΦ]

variable [SigmaCompactSpace M]

/-- **Transfer of the Laplacian from the cover to `M`.** If `gExt = π^* g` on `B̄(0, B)`, `π` is a
local diffeomorphism on `B(0, R) ⊇ B(0, B)` and `h` is smooth on an open `V ∋ π z`, then
`Δ_g h (π z) = Δ_{gExt} (h ∘ π) z` for `‖z‖ < B`. -/
theorem laplacian_eq_laplacian_comp_of_pullback_extension
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) {R B : ℝ} (hBR : B ≤ R)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (framedExpMap g p)
      (Metric.ball (0 : E) R))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (framedExpMap g p) z w))
    {z : E} (hz : ‖z‖ < B) {h : M → ℝ} {V : Set M} (hV : IsOpen V)
    (hzV : framedExpMap g p z ∈ V) (hh : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h V) :
    Geometry.Operator.laplacian (Geometry.Connection.LeviCivita g) g h (framedExpMap g p z) =
      Geometry.Operator.laplacian (Geometry.Connection.LeviCivita gExt) gExt
        (h ∘ framedExpMap g p) z := by
  have hlocB : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (framedExpMap g p)
      (Metric.ball (0 : E) B) := fun x => hloc ⟨x, Metric.ball_subset_ball hBR x.2⟩
  have hzB : z ∈ Metric.ball (0 : E) B := by rw [Metric.mem_ball, dist_zero_right]; exact hz
  exact (Geometry.Operator.laplacian_comp_of_local_isometry_on gExt g Metric.isOpen_ball hlocB
    (fun x hx v w => hmetric x (by
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact hx.le) v w) hV hh hzB hzV).symm

omit [T2Space M] [SigmaCompactSpace M] in
/-- **Transfer of the gradient from the cover to `M`.** Under the same hypotheses,
`|∇_g h|²(π z) ≤ |∇_{gExt}(h ∘ π)|²(z)` (in fact equality holds). -/
theorem inner_gradientFun_le_of_pullback_extension
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) {R B : ℝ} (hBR : B ≤ R)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (framedExpMap g p)
      (Metric.ball (0 : E) R))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (framedExpMap g p) z w))
    {z : E} (hz : ‖z‖ < B) {h : M → ℝ}
    (hh : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h (framedExpMap g p z)) :
    g.inner (framedExpMap g p z)
        (Geometry.Operator.gradientFun g h (framedExpMap g p z))
        (Geometry.Operator.gradientFun g h (framedExpMap g p z)) ≤
      gExt.inner z (Geometry.Operator.gradientFun gExt (h ∘ framedExpMap g p) z)
        (Geometry.Operator.gradientFun gExt (h ∘ framedExpMap g p) z) := by
  have hzR : z ∈ Metric.ball (0 : E) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.trans_le hBR
  have hlocz : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (framedExpMap g p) z := hloc ⟨z, hzR⟩
  have hπ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (framedExpMap g p) z :=
    hlocz.mdifferentiableAt (by simp)
  obtain ⟨Gy, hGy⟩ : ∃ Gy : E, Gy = Geometry.Operator.gradientFun g h (framedExpMap g p z) :=
    ⟨_, rfl⟩
  obtain ⟨Gz, hGz⟩ : ∃ Gz : E, Gz = Geometry.Operator.gradientFun gExt (h ∘ framedExpMap g p) z :=
    ⟨_, rfl⟩
  rw [← hGy, ← hGz]
  obtain ⟨v, hDv⟩ : ∃ v : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (framedExpMap g p) z v = Gy :=
    ⟨(hlocz.mfderivToContinuousLinearEquiv (by simp)).symm Gy,
      (hlocz.mfderivToContinuousLinearEquiv (by simp)).apply_symm_apply Gy⟩
  have hchain := mvfderiv_comp_apply z hh hπ v
  have h1 : gExt.inner z Gz v = g.inner (framedExpMap g p z) Gy Gy := by
    calc gExt.inner z Gz v = mvfderiv 𝓘(ℝ, E) (h ∘ framedExpMap g p) z v := by
          subst hGz
          exact Geometry.Operator.inner_gradientFun gExt _ z v
      _ = mvfderiv 𝓘(ℝ, E) h (framedExpMap g p z)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (framedExpMap g p) z v) := hchain
      _ = mvfderiv 𝓘(ℝ, E) h (framedExpMap g p z) Gy := by rw [hDv]
      _ = g.inner (framedExpMap g p z) Gy Gy := by
          subst hGy
          exact (Geometry.Operator.inner_gradientFun g h _ _).symm
  have h2 : gExt.inner z v v = g.inner (framedExpMap g p z) Gy Gy := by
    rw [hmetric z hz.le v v, hDv]
  have hcs := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic gExt z Gz v
  rw [h1, h2] at hcs
  have ha0 : 0 ≤ Real.sqrt (g.inner (framedExpMap g p z) Gy Gy) := Real.sqrt_nonneg _
  have hb0 : 0 ≤ Real.sqrt (gExt.inner z Gz Gz) := Real.sqrt_nonneg _
  have haa := Real.mul_self_sqrt (metric_inner_self_nonneg g (framedExpMap g p z) Gy)
  have hbb := Real.mul_self_sqrt (metric_inner_self_nonneg gExt z Gz)
  have hle : Real.sqrt (g.inner (framedExpMap g p z) Gy Gy) *
      Real.sqrt (g.inner (framedExpMap g p z) Gy Gy) ≤
      Real.sqrt (gExt.inner z Gz Gz) * Real.sqrt (g.inner (framedExpMap g p z) Gy Gy) := by
    rw [haa]
    exact (le_abs_self _).trans hcs
  have hab : Real.sqrt (g.inner (framedExpMap g p z) Gy Gy) ≤
      Real.sqrt (gExt.inner z Gz Gz) := by
    rcases eq_or_lt_of_le ha0 with h0 | hpos
    · rw [← h0]
      exact hb0
    · exact le_of_mul_le_mul_right hle hpos
  rw [← haa, ← hbb]
  exact mul_self_le_mul_self ha0 hab

end ModelSpace

end RicciFlow.Geometry.ChartCutoff

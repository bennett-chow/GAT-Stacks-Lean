/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.MyersSteenrod
import RicciFlow.Analysis.Filter.MultiplicativeSqueeze
import RicciFlow.Geometry.Manifold.TangentChartAtBase
import RicciFlow.LinearAlgebra.BilinearIsometry
import DifferentialGeometry.Geometry.Metric.ChartDistanceComparison
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Geometry.Comparison.Toponogov.CompleteTriangleEquality
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Metric.Distance.LocalCompletion

/-!
# The local Myers–Steenrod theorem

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
journal Theorem 9.12, Claim 9.12.1, and the remark after journal Definition 9.11 use the
Myers–Steenrod theorem: a distance-preserving map between Riemannian manifolds is a smooth
Riemannian isometry. This file proves the local version, completing
`RicciFlow.Bamler.Spacetime.MyersSteenrod` (the three steps listed in its section "The full
local theorem").

Throughout, `(M, g)` and `(N, h)` are smooth Riemannian manifolds without boundary, of positive
finite dimension (`SmoothRiemannianMetric`, models with `I.Boundaryless`,
`NeZero (finrank ℝ E)`), Hausdorff, `N` σ-compact, with their Riemannian distances
`riemannianEDistOf` (Mathlib's `Manifold.riemannianEDist`, the infimum of lengths of curves in
the whole manifold), and `f : M → N` is an arbitrary map (no continuity is assumed).

## Main results

- `contMDiffAt_of_riemannianEDistOf_eq`: if `d_h(f a, f b) = d_g(a, b)` for `a, b` in a
  neighbourhood of `p`, then `f` is `C^∞` at `p`.
- `inner_mfderiv_eq_of_riemannianEDistOf_eq`: under the same hypothesis `df_p` is a linear
  isometry, `h(df_p v, df_p w) = g(v, w)`.
- `contMDiffOn_and_inner_mfderiv_eq_of_riemannianEDistOf_eq` (**local Myers–Steenrod**): a map
  preserving the Riemannian distances on an open set `U` is `C^∞` on `U` with `f^* h = g` there;
  `contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq` is the version for maps
  that are only locally distance-preserving (the notion of local isometry of journal
  Definition 9.11 (3)).
- `finrank_le_of_riemannianEDistOf_eq`: then `dim M ≤ dim N`;
  `isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq`: if `dim M = dim N`, then `f` is a
  `C^∞` local diffeomorphism on `U`.

## Proof

Fix `p` and `q = f p`.
1. *Radial geodesics go to radial geodesics* (`exists_forall_comp_expMap_smul_eq_expMap_smul`).
   Short radial geodesics `s ↦ exp_p(s v)` are metric segments
   (`riemannianEDistOf_expMap_smul_eq`), so their images are metric segments of `N` starting at
   `q`. After replacing `h` by a complete metric `h'` equal to `h` near `q`
   (`exists_complete_metric_extension_of_riemannianClosedBall`), the one-sided segment theorem
   (`exists_intrinsicGeodesic_eq_short_metric_segment`) shows that the image is a radial geodesic
   `s ↦ exp^{h'}_q(s u)` of a unit vector `u`, for `s ∈ [0, L]` with `L` independent of `v`.
2. *The two-point limit* (`tendsto_riemannianEDistOf_smul_div_of_mfderiv_eq_id`): for any map
   `Φ : T_p M → M` differentiable at `0` with `dΦ_0 = id` (for example `exp_p`),
   `d(Φ(t v), Φ(t w)) / t → ‖v - w‖_{g_p}` as `t → 0⁺`. This follows from the chart comparison
   `exists_open_riemannianEDistOf_comparison` with constants `K ↓ 1`
   (`tendsto_of_forall_mul_bounds`). Applied on both sides it shows that `v ↦ u` preserves inner
   products of unit vectors (`inner_eq_of_comp_expMap_smul_eq_expMap_smul`).
3. *Linearity* (`exists_continuousLinearMap_inner_eq_of_inner_eq`): the positively homogeneous
   extension `A` of `v ↦ u` preserves all inner products and is therefore linear. Hence
   `f ∘ exp_p = exp^{h'}_q ∘ A` near `0` (`exists_linearIsometry_comp_expMap_eq`), and
   `f = exp^{h'}_q ∘ A ∘ exp_p⁻¹` near `p` is `C^∞` (`expMap_isLocalDiffeomorphAt_zero`).
4. *The metric*: `inner_mfderiv_eq_of_eventually_riemannianEDistOf_eq` (the metric part, proved
   in `MyersSteenrod`) now applies.

## General-purpose lemmas

The following lemmas used here are not specific to Riemannian geometry and live in general
modules imported by this file (names and statements unchanged; they were first stated here):
- `tendsto_of_forall_mul_bounds` (`RicciFlow.Analysis.Filter.MultiplicativeSqueeze`);
- `symmL_trivializationAt_self_apply` and `hasFDerivAt_extChartAt_comp_of_mfderiv_eq_id`
  (`RicciFlow.Geometry.Manifold.TangentChartAtBase`);
- `exists_continuousLinearMap_inner_eq_of_inner_eq` and `isInvertible_of_injective_of_finrank_eq`
  (`RicciFlow.LinearAlgebra.BilinearIsometry`).
-/

open Bundle Filter Function Manifold Set
open scoped ContDiff ENNReal Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry (exists_complete_metric_extension_of_riemannianClosedBall)
open DifferentialGeometry.Geometry.Metric (exists_open_riemannianEDistOf_comparison
  exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
  exists_pos_riemannianClosedBallOf_subset_of_mem_nhds)
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
  (exists_intrinsicGeodesic_eq_short_metric_segment)

noncomputable section

namespace RicciFlow.Geometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [RegularSpace M]

/-- **The two-point limit.** If `Φ : E → M` is differentiable at `0` with `dΦ_0 = id` (for
example `exp_p`), then `d_g(Φ(t v), Φ(t w)) / t → ‖v - w‖_{g_p}` as `t → 0⁺`, `p = Φ 0`. -/
theorem tendsto_riemannianEDistOf_smul_div_of_mfderiv_eq_id (g : SmoothRiemannianMetric I M)
    {Φ : E → M} {p : M} (hΦ0 : Φ 0 = p) (hΦ : MDifferentiableAt 𝓘(ℝ, E) I Φ 0)
    (hdΦ : mfderiv 𝓘(ℝ, E) I Φ 0 = ContinuousLinearMap.id ℝ E) (v w : E) :
    Tendsto (fun t : ℝ => (riemannianEDistOf g (Φ (t • v)) (Φ (t • w))).toReal / t)
      (𝓝[>] 0) (𝓝 (Real.sqrt (g.inner p (v - w) (v - w)))) := by
  subst hΦ0
  set p := Φ 0 with hp
  set φ := extChartAt I p with hφ
  set ψ : E → E := φ ∘ Φ with hψ
  have hψd : HasFDerivAt ψ (ContinuousLinearMap.id ℝ E) 0 :=
    hasFDerivAt_extChartAt_comp_of_mfderiv_eq_id hΦ hdΦ
  let B : E →L[ℝ] E →L[ℝ] ℝ := g.inner p
  let nE : E → ℝ := fun z => Real.sqrt (B z z)
  have hBsym : ∀ z z' : E, B z z' = B z' z := fun z z' => g.symm p z z'
  have hBnn : ∀ z : E, 0 ≤ B z z := fun z => metric_inner_self_nonneg g p z
  have hnCont : Continuous nE := (Analysis.Calculus.psd_sqrt_lipschitz B hBsym hBnn).continuous
  have hnSmul : ∀ (a : ℝ) (z : E), nE (a • z) = |a| * nE z := fun a z =>
    sqrt_inner_smul g p a z
  have hline : ∀ u : E, HasDerivAt (fun t : ℝ => ψ (t • u)) u 0 := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t • u) ((1 : ℝ) • u) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const u
    rw [one_smul] at h1
    have h2 : HasFDerivAt ψ (ContinuousLinearMap.id ℝ E) ((0 : ℝ) • u) := by
      rwa [zero_smul]
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  set D : ℝ → E := fun t => ψ (t • w) - ψ (t • v) with hD
  have hDlim : Tendsto (fun t : ℝ => t⁻¹ • D t) (𝓝[>] 0) (𝓝 (w - v)) := by
    have hw := (hline w).tendsto_slope_zero_right
    have hv := (hline v).tendsto_slope_zero_right
    refine (hw.sub hv).congr' ?_
    filter_upwards with t
    simp only [zero_add, zero_smul, hD, smul_sub]
    abel
  have hNlim : Tendsto (fun t : ℝ => nE (D t) / t) (𝓝[>] 0) (𝓝 (nE (v - w))) := by
    have h := (hnCont.tendsto (w - v)).comp hDlim
    have hvw : nE (w - v) = nE (v - w) := by
      rw [← neg_sub, ← neg_one_smul ℝ (v - w), hnSmul, abs_neg, abs_one, one_mul]
    rw [hvw] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    simp only [comp_apply, hnSmul, abs_inv, abs_of_pos ht0]
    rw [inv_mul_eq_div]
  have hcurve : ∀ u : E, Tendsto (fun t : ℝ => Φ (t • u)) (𝓝[>] 0) (𝓝 p) := by
    intro u
    have h1 : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) :=
      (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ u)
    exact (hΦ.continuousAt.tendsto.comp h1).mono_left nhdsWithin_le_nhds
  refine tendsto_of_forall_mul_bounds (Real.sqrt_nonneg _) hNlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg ENNReal.toReal_nonneg (le_of_lt ht)
  · intro K hK
    obtain ⟨U, hpU, -, hcomp⟩ := exists_open_riemannianEDistOf_comparison g p hK
    have hUn : (U : Set M) ∈ 𝓝 p := U.isOpen.mem_nhds hpU
    filter_upwards [self_mem_nhdsWithin, hcurve v hUn, hcurve w hUn] with t ht hvU hwU
    have ht0 : 0 < t := ht
    have hK0 : 0 ≤ K := zero_le_one.trans hK.le
    obtain ⟨h1, h2⟩ := hcomp _ hvU _ hwU
    dsimp only at h1 h2
    simp only [symmL_trivializationAt_self_apply] at h1 h2
    change ENNReal.ofReal (nE (D t)) ≤ _ at h1
    change _ ≤ ENNReal.ofReal K * ENNReal.ofReal (nE (D t)) at h2
    set d := riemannianEDistOf g (Φ (t • v)) (Φ (t • w)) with hd
    have hn0 : 0 ≤ nE (D t) := Real.sqrt_nonneg _
    rw [← ENNReal.ofReal_mul hK0] at h2
    have hdtop : d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
    have h2' : d.toReal ≤ K * nE (D t) := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
    rw [← ENNReal.ofReal_toReal hdtop, ← ENNReal.ofReal_mul hK0,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    constructor
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h1 ht0.le
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h2' ht0.le

end TwoPoint

section Segment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [NeZero (Module.finrank ℝ E')]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N]

/-- **Distance-preserving maps send short radial geodesics to radial geodesics.** If `f`
preserves distances on a neighbourhood `U` of `p`, there are a metric `h'` on `N` equal to `h`
at `f p` and a radius `0 < L < ρ_p` (`metricCoerciveExpRadius g p`) such that for every
`g_p`-unit vector `v` and `s ∈ [0, L]` the point `exp_p(s v)` lies in `U`, and the curve
`s ↦ f(exp_p(s v))`, `s ∈ [0, L]`, is the radial geodesic `s ↦ exp^{h'}_{f p}(s u)` of a
`h_{f p}`-unit vector `u`. (The statement exports only `h'_{f p} = h_{f p}`. In the proof, `h'`
is a complete metric equal to `h` near `f p`, so its exponential map is the one of `h` for short
vectors; but only the smoothness of `exp^{h'}` is used.) -/
theorem exists_forall_comp_expMap_smul_eq_expMap_smul
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) {f : M → N} {p : M}
    {U : Set M} (hU : U ∈ 𝓝 p)
    (hdist : ∀ a ∈ U, ∀ b ∈ U, riemannianEDistOf h (f a) (f b) = riemannianEDistOf g a b) :
    ∃ (h' : SmoothRiemannianMetric J N) (L : ℝ), 0 < L ∧ L < metricCoerciveExpRadius g p ∧
      h'.inner (f p) = h.inner (f p) ∧
      (∀ v : TangentSpace I p, g.inner p v v = 1 → ∀ s ∈ Icc 0 L, expMap g p (s • v) ∈ U) ∧
      ∀ v : TangentSpace I p, g.inner p v v = 1 → ∃ u : TangentSpace J (f p),
        h.inner (f p) u u = 1 ∧
          ∀ s ∈ Icc 0 L, f (expMap g p (s • v)) = expMap h' (f p) (s • u) := by
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  obtain ⟨R, hR, hK, -⟩ :=
    exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds h (f p) (univ_mem (f := 𝓝 (f p)))
  obtain ⟨h', W, hcomplete, -, hballW, heq, -, -, -, -, hlocal⟩ :=
    exists_complete_metric_extension_of_riemannianClosedBall h (f p) hK
  set r := R / 3 with hr
  have hr0 : 0 < r := by positivity
  have hloc := hlocal r hr0 (by rw [hr]; linarith)
  have hpW : f p ∈ W := hballW (by
    change riemannianEDistOf h (f p) (f p) ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le)
  have hinner : h'.inner (f p) = h.inner (f p) := heq (f p) hpW
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    exists_pos_riemannianClosedBallOf_subset_of_mem_nhds g p hU
  have hpU : p ∈ U := mem_of_mem_nhds hU
  let : IsManifold J 1 N := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace J N
  let : T3Space N := inferInstance
  let : RiemannianBundle (fun x : N => TangentSpace J x) := ⟨h'.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E' (fun x : N => TangentSpace J x) :=
    ⟨⟨h'.inner, h'.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace N := EMetricSpace.ofRiemannianMetric J N
  let : CompleteSpace N := hcomplete.complete
  let : IsRiemannianManifold J N := ⟨fun x y => rfl⟩
  have hEnorm : IsMetricNorm (I := J) h' :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm h' x v
  set ρ := expDiffeoRadius h' hEnorm (f p) with hρdef
  have hρ : 0 < ρ := expDiffeoRadius_pos h' hEnorm (f p)
  have hρM := metricCoerciveExpRadius_pos g p
  set L := min (min r₁ r) (min (metricCoerciveExpRadius g p) ρ) / 2 with hLdef
  have hL : 0 < L := by positivity
  have hLle : L < min (min r₁ r) (min (metricCoerciveExpRadius g p) ρ) := half_lt_self
    (by positivity)
  have hLr₁ : L < r₁ := hLle.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hLr : L < r := hLle.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hLM : L < metricCoerciveExpRadius g p :=
    hLle.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hLρ : L < ρ := hLle.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- radial distances on `M`
  have hrad : ∀ v : TangentSpace I p, g.inner p v v = 1 → ∀ s ∈ Icc 0 L,
      riemannianEDistOf g p (expMap g p (s • v)) = ENNReal.ofReal s := by
    intro v hv s hs
    have h0 := riemannianEDistOf_expMap_smul_eq g p hv (le_refl 0) hs.1 hρM
      (hs.2.trans_lt hLM)
    rwa [zero_smul, expMap_zero, zero_sub, abs_neg, abs_of_nonneg hs.1] at h0
  have hmem : ∀ v : TangentSpace I p, g.inner p v v = 1 → ∀ s ∈ Icc 0 L,
      expMap g p (s • v) ∈ U := by
    intro v hv s hs
    apply hball₁
    change riemannianEDistOf g p (expMap g p (s • v)) ≤ ENNReal.ofReal r₁
    rw [hrad v hv s hs]
    exact ENNReal.ofReal_le_ofReal (hs.2.trans hLr₁.le)
  refine ⟨h', L, hL, hLM, hinner, hmem, fun v hv => ?_⟩
  -- the image segment
  let σ : Icc (0 : ℝ) L → N := fun s => f (expMap g p ((s : ℝ) • v))
  have hσball : ∀ s : Icc (0 : ℝ) L, σ s ∈ riemannianBallOf h (f p) r := by
    intro s
    change riemannianEDistOf h (f p) (f (expMap g p ((s : ℝ) • v))) < ENNReal.ofReal r
    rw [hdist p hpU _ (hmem v hv s s.2), hrad v hv s s.2]
    exact (ENNReal.ofReal_lt_ofReal_iff hr0).2 (s.2.2.trans_lt hLr)
  have hσdist : ∀ s t : Icc (0 : ℝ) L,
      riemannianEDist J (σ s) (σ t) = ENNReal.ofReal |(s : ℝ) - t| := by
    intro s t
    rw [← riemannianEDistOf_eq_riemannianEDist h' hEnorm, hloc _ (hσball s) _ (hσball t)]
    change riemannianEDistOf h (f (expMap g p ((s : ℝ) • v))) (f (expMap g p ((t : ℝ) • v))) = _
    rw [hdist _ (hmem v hv s s.2) _ (hmem v hv t t.2)]
    exact riemannianEDistOf_expMap_smul_eq g p hv s.2.1 t.2.1 (s.2.2.trans_lt hLM)
      (t.2.2.trans_lt hLM)
  have hσ0 : σ ⟨0, ⟨le_rfl, hL.le⟩⟩ = f p := by
    change f (expMap g p ((0 : ℝ) • v)) = f p
    rw [zero_smul, expMap_zero]
  obtain ⟨u, hu, hseg⟩ :=
    exists_intrinsicGeodesic_eq_short_metric_segment h' hEnorm hL σ (by rw [hσ0]; exact hLρ) hσdist
  have key : ∀ (x : N) (hx : x = f p) (u : TangentSpace J x), h'.inner x u u = 1 →
      (∀ s : Icc (0 : ℝ) L, σ s = intrinsicGeodesic h' hEnorm x u s) →
      ∃ u : TangentSpace J (f p), h.inner (f p) u u = 1 ∧
        ∀ s ∈ Icc 0 L, f (expMap g p (s • v)) = expMap h' (f p) (s • u) := by
    rintro x rfl u hu hseg
    refine ⟨u, hinner ▸ hu, fun s hs => (hseg ⟨s, hs⟩).trans ?_⟩
    have hsu : Real.sqrt (h'.inner (f p) (s • u) (s • u)) < ρ := by
      rw [sqrt_inner_smul, hu, Real.sqrt_one, mul_one, abs_of_nonneg hs.1]
      exact hs.2.trans_lt hLρ
    rw [← intrinsicGeodesic_smul h' hEnorm (f p) u s, ← expMapIntrinsic_def,
      ← expDiffeo_eq_intr h' hEnorm (f p) hsu,
      NormalCoordinates.expMapDiffeo_apply_eq h' (f p) (expDiffeo_mem_of_lt h' hEnorm (f p) hsu)]
  exact key _ hσ0 u hu hseg

end Segment

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [NeZero (Module.finrank ℝ E')]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N]

omit [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ E')] in
/-- **The initial directions are isometric.** In the situation of
`exists_forall_comp_expMap_smul_eq_expMap_smul`, if `s ↦ f(exp_p(s v))` and `s ↦ f(exp_p(s w))`
are the radial curves `s ↦ exp^{h'}_{f p}(s u)` and `s ↦ exp^{h'}_{f p}(s u')` for `s ∈ [0, L]`,
then `h(u, u') = g(v, w)`: both sides are read off from the two-point limits
`d(γ_v(t), γ_w(t)) / t → ‖v - w‖`. -/
theorem inner_eq_of_comp_expMap_smul_eq_expMap_smul
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (h' : SmoothRiemannianMetric J N) {f : M → N} {p : M} {U : Set M}
    (hdist : ∀ a ∈ U, ∀ b ∈ U, riemannianEDistOf h (f a) (f b) = riemannianEDistOf g a b)
    {L : ℝ} (hL : 0 < L) {v w : TangentSpace I p} {u u' : TangentSpace J (f p)}
    (hv : g.inner p v v = 1) (hw : g.inner p w w = 1) (hu : h.inner (f p) u u = 1)
    (hu' : h.inner (f p) u' u' = 1)
    (hvU : ∀ s ∈ Icc 0 L, expMap g p (s • v) ∈ U) (hwU : ∀ s ∈ Icc 0 L, expMap g p (s • w) ∈ U)
    (hfv : ∀ s ∈ Icc 0 L, f (expMap g p (s • v)) = expMap h' (f p) (s • u))
    (hfw : ∀ s ∈ Icc 0 L, f (expMap g p (s • w)) = expMap h' (f p) (s • u')) :
    h.inner (f p) u u' = g.inner p v w := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional (M := N) J
  have hdiffM : MDifferentiableAt 𝓘(ℝ, E) I (fun x : E => expMap g p x) 0 :=
    ((contMDiffAt_expMap g p (zero_mem_expDomain g p)).mdifferentiableAt (by decide))
  have hdiffN : MDifferentiableAt 𝓘(ℝ, E') J (fun x : E' => expMap h' (f p) x) 0 :=
    ((contMDiffAt_expMap h' (f p) (zero_mem_expDomain h' (f p))).mdifferentiableAt (by decide))
  have hM := tendsto_riemannianEDistOf_smul_div_of_mfderiv_eq_id g (expMap_zero g p) hdiffM
    (mfderiv_expMap_at_zero g p) v w
  have hN := tendsto_riemannianEDistOf_smul_div_of_mfderiv_eq_id h (expMap_zero h' (f p)) hdiffN
    (mfderiv_expMap_at_zero h' (f p)) u u'
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (riemannianEDistOf h (expMap h' (f p) (t • u)) (expMap h' (f p) (t • u'))).toReal / t =
        (riemannianEDistOf g (expMap g p (t • v)) (expMap g p (t • w))).toReal / t := by
    filter_upwards [Ioc_mem_nhdsGT hL] with t ht
    have hts : t ∈ Icc 0 L := ⟨ht.1.le, ht.2⟩
    rw [← hfv t hts, ← hfw t hts, hdist _ (hvU t hts) _ (hwU t hts)]
  have hsq := (Real.sqrt_inj (metric_inner_self_nonneg h (f p) (u - u'))
    (metric_inner_self_nonneg g p (v - w))).1 (tendsto_nhds_unique (hN.congr' hev) hM)
  simp only [map_sub, sub_apply] at hsq
  rw [hu, hu', hv, hw, h.symm (f p) u' u, g.symm p w v] at hsq
  linarith

/-- **Local Myers–Steenrod, normal-coordinate form.** If `f` preserves distances on a
neighbourhood `U` of `p`, there are a metric `h'` on `N` equal to `h` at `f p`, a linear map
`A : T_p M → T_{f p} N` with `h(A x, A y) = g(x, y)`, and `L > 0` such that
`f(exp_p x) = exp^{h'}_{f p}(A x)` whenever `‖x‖_{g_p} ≤ L`. -/
theorem exists_linearIsometry_comp_expMap_eq
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) {f : M → N} {p : M}
    {U : Set M} (hU : U ∈ 𝓝 p)
    (hdist : ∀ a ∈ U, ∀ b ∈ U, riemannianEDistOf h (f a) (f b) = riemannianEDistOf g a b) :
    ∃ (h' : SmoothRiemannianMetric J N) (A : E →L[ℝ] E') (L : ℝ), 0 < L ∧
      h'.inner (f p) = h.inner (f p) ∧
      (∀ x y : E, h.inner (f p) (A x) (A y) = g.inner p x y) ∧
      ∀ x : E, Real.sqrt (g.inner p x x) ≤ L → f (expMap g p x) = expMap h' (f p) (A x) := by
  obtain ⟨h', L, hL, -, hinner, hmem, hseg⟩ :=
    exists_forall_comp_expMap_smul_eq_expMap_smul g h hU hdist
  choose! Ψ hΨ1 hΨ using hseg
  have hΨinner : ∀ v w : E, g.inner p v v = 1 → g.inner p w w = 1 →
      h.inner (f p) (Ψ v) (Ψ w) = g.inner p v w := fun v w hv hw =>
    inner_eq_of_comp_expMap_smul_eq_expMap_smul g h h' hdist hL hv hw (hΨ1 v hv) (hΨ1 w hw)
      (hmem v hv) (hmem w hw) (hΨ v hv) (hΨ w hw)
  obtain ⟨A, hA, hAΨ⟩ := exists_continuousLinearMap_inner_eq_of_inner_eq (V := E) (W := E')
    (g.inner p)
    (h.inner (f p)) (g.pos p) (h.pos (f p)) Ψ hΨinner
  refine ⟨h', A, L, hL, hinner, hA, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    rw [map_zero]
    change f (expMap g p (0 : TangentSpace I p)) = expMap h' (f p) (0 : TangentSpace J (f p))
    rw [expMap_zero, expMap_zero]
  set s := Real.sqrt (g.inner p x x) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (g.pos p x hx0)
  set v : E := s⁻¹ • x with hvdef
  have hxv : x = s • v := by rw [hvdef, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
  have hv : g.inner p v v = 1 := by
    have hss : s * s = g.inner p x x := Real.mul_self_sqrt (metric_inner_self_nonneg g p x)
    have key : ∀ (c : ℝ) (z : TangentSpace I p),
        g.inner p (c • z) (c • z) = c * (c * g.inner p z z) :=
      fun c z => by simp only [map_smul, smul_apply, smul_eq_mul]
    refine (key s⁻¹ x).trans ?_
    rw [← hss]
    field_simp
  have hsL : s ∈ Icc 0 L := ⟨hs0.le, hx⟩
  have h1 := hΨ v hv s hsL
  rw [← hAΨ v hv] at h1
  have h1' : f (expMap g p (s • v : E)) = expMap h' (f p) (s • A v : E') := h1
  rw [← map_smul, ← hxv] at h1'
  exact h1'

/-- **Local Myers–Steenrod: smoothness.** A map that preserves the Riemannian distances on a
neighbourhood of `p` is `C^∞` at `p`. -/
theorem contMDiffAt_of_riemannianEDistOf_eq
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) {f : M → N} {p : M}
    {U : Set M} (hU : U ∈ 𝓝 p)
    (hdist : ∀ a ∈ U, ∀ b ∈ U, riemannianEDistOf h (f a) (f b) = riemannianEDistOf g a b) :
    ContMDiffAt I J ∞ f p := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨h', A, L, hL, -, -, hfexp⟩ := exists_linearIsometry_comp_expMap_eq g h hU hdist
  have hloc := expMap_isLocalDiffeomorphAt_zero g p
  set ψ := hloc.localInverse with hψ
  have hp0 : expMap g p (0 : E) = p := expMap_zero g p
  have hsrc : p ∈ ψ.source := hp0 ▸ hloc.localInverse_mem_source
  have hψp : ψ p = 0 := by
    have h := hloc.localInverse_left_inv hloc.localInverse_mem_target
    rwa [hp0] at h
  have hψ : ContMDiffAt I 𝓘(ℝ, E) ∞ ψ p := hp0 ▸ hloc.contMDiffAt_localInverse
  let nE : E → ℝ := fun z => Real.sqrt (g.inner p z z)
  have hnCont : Continuous nE := (Analysis.Calculus.psd_sqrt_lipschitz (F := E) (g.inner p)
    (fun z z' => g.symm p z z') (fun z => metric_inner_self_nonneg g p z)).continuous
  have hsmall : ∀ᶠ y in 𝓝 p, nE (ψ y) < L := by
    have h1 : Tendsto (fun y => nE (ψ y)) (𝓝 p) (𝓝 (nE 0)) := by
      rw [← hψp]
      exact (hnCont.tendsto _).comp hψ.continuousAt.tendsto
    have h2 : nE 0 = 0 := by
      have h0 : g.inner p (0 : TangentSpace I p) (0 : TangentSpace I p) = 0 := by simp
      exact (congrArg Real.sqrt h0).trans Real.sqrt_zero
    rw [h2] at h1
    exact h1.eventually (gt_mem_nhds hL)
  have heq : f =ᶠ[𝓝 p] (fun w : E' => expMap h' (f p) w) ∘ A ∘ ψ := by
    filter_upwards [hsmall, ψ.open_source.mem_nhds hsrc] with y hy hys
    change f y = expMap h' (f p) (A (ψ y))
    have h1 := hloc.localInverse_right_inv hys
    change expMap g p (ψ y) = y at h1
    rw [← hfexp _ hy.le, h1]
  have hexp : ContMDiffAt 𝓘(ℝ, E') J ∞ (fun w : E' => expMap h' (f p) w) (A (ψ p)) := by
    rw [hψp, map_zero]
    exact contMDiffAt_expMap h' (f p) (zero_mem_expDomain h' (f p))
  exact (hexp.comp p (A.contMDiff.contMDiffAt.comp p hψ)).congr_of_eventuallyEq heq

/-- **Local Myers–Steenrod: the metric.** If `f` preserves the Riemannian distances on a
neighbourhood of `p`, then `df_p` is a linear isometry: `h(df_p v, df_p w) = g(v, w)`. -/
theorem inner_mfderiv_eq_of_riemannianEDistOf_eq
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) {f : M → N} {p : M}
    {U : Set M} (hU : U ∈ 𝓝 p)
    (hdist : ∀ a ∈ U, ∀ b ∈ U, riemannianEDistOf h (f a) (f b) = riemannianEDistOf g a b)
    (v w : TangentSpace I p) :
    h.inner (f p) (mfderiv I J f p v) (mfderiv I J f p w) = g.inner p v w :=
  inner_mfderiv_eq_of_eventually_riemannianEDistOf_eq g h
    ((contMDiffAt_of_riemannianEDistOf_eq g h hU hdist).mdifferentiableAt (by decide))
    (by filter_upwards [hU] with x hx using hdist x hx p (mem_of_mem_nhds hU)) v w

/-- **Local Myers–Steenrod.** Let `U ⊆ M` be open and let `f : M → N` preserve the Riemannian
distances on `U`: `d_h(f a, f b) = d_g(a, b)` for `a, b ∈ U`. Then `f` is `C^∞` on `U` and
`f^* h = g` on `U`. -/
theorem contMDiffOn_and_inner_mfderiv_eq_of_riemannianEDistOf_eq
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) {f : M → N} {U : Set M}
    (hU : IsOpen U)
    (hdist : ∀ a ∈ U, ∀ b ∈ U, riemannianEDistOf h (f a) (f b) = riemannianEDistOf g a b) :
    ContMDiffOn I J ∞ f U ∧ ∀ x ∈ U, ∀ v w : TangentSpace I x,
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g.inner x v w :=
  ⟨fun _ hx => (contMDiffAt_of_riemannianEDistOf_eq g h (hU.mem_nhds hx) hdist).contMDiffWithinAt,
    fun _ hx => inner_mfderiv_eq_of_riemannianEDistOf_eq g h (hU.mem_nhds hx) hdist⟩

/-- **Local Myers–Steenrod for locally distance-preserving maps.** If every point of `U` has a
neighbourhood on which `f` preserves the Riemannian distances, then `f` is `C^∞` on `U` and
`f^* h = g` on `U`. -/
theorem contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) {f : M → N} {U : Set M}
    (hloc : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V,
      riemannianEDistOf h (f a) (f b) = riemannianEDistOf g a b) :
    ContMDiffOn I J ∞ f U ∧ ∀ x ∈ U, ∀ v w : TangentSpace I x,
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g.inner x v w := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨V, hV, hd⟩ := hloc x hx
    exact (contMDiffAt_of_riemannianEDistOf_eq g h hV hd).contMDiffWithinAt
  · obtain ⟨V, hV, hd⟩ := hloc x hx
    exact inner_mfderiv_eq_of_riemannianEDistOf_eq g h hV hd

/-- The differential of a locally distance-preserving map is injective. -/
theorem injective_mfderiv_of_riemannianEDistOf_eq
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) {f : M → N} {p : M}
    {U : Set M} (hU : U ∈ 𝓝 p)
    (hdist : ∀ a ∈ U, ∀ b ∈ U, riemannianEDistOf h (f a) (f b) = riemannianEDistOf g a b) :
    Function.Injective (mfderiv I J f p) := by
  refine (injective_iff_map_eq_zero (mfderiv I J f p)).2 fun v hv => ?_
  have h1 := inner_mfderiv_eq_of_riemannianEDistOf_eq g h hU hdist v v
  rw [hv, map_zero] at h1
  by_contra hne
  exact (g.pos p v hne).ne' h1.symm

/-- **Distance-preserving maps do not lower dimension.** If `f` preserves the Riemannian distances
near some point, then `dim M ≤ dim N`. -/
theorem finrank_le_of_riemannianEDistOf_eq
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) {f : M → N} {p : M}
    {U : Set M} (hU : U ∈ 𝓝 p)
    (hdist : ∀ a ∈ U, ∀ b ∈ U, riemannianEDistOf h (f a) (f b) = riemannianEDistOf g a b) :
    Module.finrank ℝ E ≤ Module.finrank ℝ E' := by
  let T : E →L[ℝ] E' := mfderiv I J f p
  exact LinearMap.finrank_le_finrank_of_injective (f := (T : E →ₗ[ℝ] E'))
    (injective_mfderiv_of_riemannianEDistOf_eq g h hU hdist)

/-- **Local Myers–Steenrod, equal dimensions.** If `dim M = dim N` and every point of the open set
`U` has a neighbourhood on which `f` preserves the Riemannian distances, then `f` is a `C^∞` local
diffeomorphism on `U`. -/
theorem isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) {f : M → N} {U : Set M}
    (hrank : Module.finrank ℝ E = Module.finrank ℝ E') (hU : IsOpen U)
    (hloc : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V,
      riemannianEDistOf h (f a) (f b) = riemannianEDistOf g a b) :
    IsLocalDiffeomorphOn I J ∞ f U := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  rintro ⟨x, hx⟩
  obtain ⟨V, hV, hd⟩ := hloc x hx
  have hinv := isInvertible_of_injective_of_finrank_eq hrank
    (injective_mfderiv_of_riemannianEDistOf_eq g h hV hd)
  exact DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    hU hx (contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq g h hloc).1 hinv

end Main

end RicciFlow.Geometry

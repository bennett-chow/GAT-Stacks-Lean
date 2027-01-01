/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Bundle.FiberBundleHausdorff
import DifferentialGeometry.Geometry.Comparison.Distance.EndpointRate
import DifferentialGeometry.Geometry.Comparison.Variation.Curve.PathLength
import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegmentRegularity
import DifferentialGeometry.Topology.Manifold.InverseFunction

/-!
# Towards a local Myers–Steenrod theorem

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
journal Theorem 9.12, Claim 9.12.1, uses without citation the Myers–Steenrod theorem: a map
between Riemannian manifolds that preserves the Riemannian distances is a smooth Riemannian
isometry ("`χ''_t` is a family of isometries … so `χ''_t` is smooth"). The remark after
journal Definition 9.11 (`dim x` is well defined) uses it as well.

This file proves parts of a local version. Throughout, `(M, g)` and `(N, h)` are smooth
Riemannian manifolds without boundary (`SmoothRiemannianMetric`), with distances
`riemannianEDistOf` (Mathlib's `Manifold.riemannianEDist`), and `f : M → N`.

- **The metric part, for maps differentiable at a point.**
  `inner_mfderiv_eq_of_eventually_riemannianEDistOf_eq`: if `f` is differentiable at `p` and
  `d_h(f x, f p) = d_g(x, p)` for `x` near `p`, then `df_p` is a linear isometry:
  `h(df_p v, df_p w) = g(v, w)`. The proof compares the speeds of `t ↦ exp_p(t v)`
  (`expMap_smul_curve`) and of its image, which are the limits of `d(γ(t), γ(0)) / t`
  (`riemannianEDistOf_div_tendsto_speed`), and polarizes.
  `pullback_eq_of_mdifferentiableOn_of_distance_preserving`: a differentiable distance-preserving
  map on an open set pulls `h` back to `g` at every point of the set.
- **Normal coordinates of class `C^∞`.** `expMap_isLocalDiffeomorphAt_zero`: `exp_p` is a `C^∞`
  local diffeomorphism at `0` (inverse function theorem, `d(exp_p)_0 = id`).
- **Short radial geodesics are metric segments.** `riemannianEDistOf_expMap_smul_eq`: for
  `g_p(v, v) = 1` and `0 ≤ s, s' < ρ_p` (`metricCoerciveExpRadius`),
  `d_g(exp_p(s v), exp_p(s' v)) = |s - s'|`, from the radial distance
  (`edist_exp_eq_radius_of_metric`) and the radial chord bound `riemannianEDistOf_expMap_smul_le`.
- **Geodesics go to geodesics.** `contMDiffAt_comp_and_geodesicEquationAt_of_metric_segment`: if
  `f` preserves distances on `U` and `c` is a unit-speed metric segment in `U` around time `t`,
  then `f ∘ c` is `C^∞` at `t`, satisfies the geodesic equation of `h` at `t` and has unit speed
  (the regularity of metric segments in DifferentialGeometry,
  `contMDiffAt_and_geodesicEquationAt_of_metric_segment`, for a manifold `N` whose metric space
  structure is the Riemannian distance). `exists_pos_forall_geodesic_comp_expMap_smul`: if `f`
  preserves distances near `p` and `g_p(v, v) = 1`, then `s ↦ f(exp_p(s v))` is a smooth
  unit-speed geodesic of `h` on some interval `(0, ρ)`. Both lemmas are superseded by
  `RicciFlow.Bamler.Spacetime.MyersSteenrodLocal` (see below).

## The full local theorem (`MyersSteenrodLocal`)

A map preserving distances near `p` is smooth near `p` with `f^* h = g`. This file originally
listed three missing steps; all three are carried out in
`RicciFlow.Bamler.Spacetime.MyersSteenrodLocal`, which proves the local theorem
(`contMDiffOn_and_inner_mfderiv_eq_of_riemannianEDistOf_eq`) for an arbitrary map `f`, with
`ℝ≥0∞`-valued distances and no metric space structure on `N`.
1. *The image geodesic at `s = 0`*: `exists_forall_comp_expMap_smul_eq_expMap_smul`, by the
   one-sided segment theorem (`exists_intrinsicGeodesic_eq_short_metric_segment`) after a
   local completion of `h` near `f p` (`exists_complete_metric_extension_of_riemannianClosedBall`).
2. *Linearity of the initial map of directions*: the two-point limit
   `d(Φ(t v), Φ(t w)) / t → ‖v - w‖_{g_p}` (`tendsto_riemannianEDistOf_smul_div_of_mfderiv_eq_id`)
   and `exists_continuousLinearMap_inner_eq_of_inner_eq`.
3. *Assembly*: `f = exp^{h'}_{f p} ∘ A ∘ exp_p⁻¹` near `p` (`exists_linearIsometry_comp_expMap_eq`),
   which is `C^∞` by `expMap_isLocalDiffeomorphAt_zero`; the metric part of this file then gives
   `f^* h = g`.

`MyersSteenrodLocal` uses the metric part, the normal coordinates and the radial metric segments
of this file. It does not use the two geodesic lemmas that assume `[MetricSpace N]` with
`edist = riemannianEDistOf h` (`contMDiffAt_comp_and_geodesicEquationAt_of_metric_segment`,
`exists_pos_forall_geodesic_comp_expMap_smul`): its step 1 replaces them and allows a
disconnected `N`. They are kept unchanged and are not used downstream.
-/

open Bundle Filter Function Manifold Set
open scoped ContDiff ENNReal Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

noncomputable section

namespace RicciFlow.Geometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [NeZero (Module.finrank ℝ E')]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

omit [NeZero (Module.finrank ℝ E)] in
/-- The radial curve `t ↦ exp_p(t v)` is differentiable at `0`, starts at `p` and has velocity
`v` there. -/
theorem expMap_smul_curve (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    (fun t : ℝ => expMap g p (t • v)) 0 = p ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t : ℝ => expMap g p (t • v)) 0 ∧
      mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => expMap g p (t • v)) 0 1 = v := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let w : E := v
  have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => t • w) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight w) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (0 : ℝ)).smul_const w)
  have hexp : ∀ x : E, x = 0 →
      HasMFDerivAt 𝓘(ℝ, E) I (fun u : E => expMap g p u) x (ContinuousLinearMap.id ℝ E) := by
    rintro x rfl
    have h := ((contMDiffAt_expMap g p (zero_mem_expDomain g p)).mdifferentiableAt
      (by decide)).hasMFDerivAt
    have h2 : mfderiv 𝓘(ℝ, E) I (fun u : E => expMap g p u) 0 = ContinuousLinearMap.id ℝ E :=
      mfderiv_expMap_at_zero g p
    rw [← h2]
    exact h
  have hD := (hexp _ (zero_smul ℝ w)).comp 0 hlin
  refine ⟨?_, hD.mdifferentiableAt, ?_⟩
  · change expMap g p ((0 : ℝ) • w) = p
    rw [zero_smul]
    exact expMap_zero g p
  · exact (DFunLike.congr_fun hD.mfderiv 1).trans (one_smul ℝ w)

/-- **Myers–Steenrod, metric part, norms.** If `f` is differentiable at `p` and preserves the
distances from `p` near `p`, then `df_p` preserves the norms of tangent vectors. -/
theorem inner_mfderiv_self_eq_of_eventually_riemannianEDistOf_eq
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) {f : M → N} {p : M}
    (hf : MDifferentiableAt I J f p)
    (hdist : ∀ᶠ x in 𝓝 p, riemannianEDistOf h (f x) (f p) = riemannianEDistOf g x p)
    (v : TangentSpace I p) :
    h.inner (f p) (mfderiv I J f p v) (mfderiv I J f p v) = g.inner p v v := by
  obtain ⟨hγ0, hγ, hγv⟩ := expMap_smul_curve g p v
  set γ : ℝ → M := fun t : ℝ => expMap g p (t • v) with hγdef
  have hf0 : MDifferentiableAt I J f (γ 0) := by
    rw [hγ0]
    exact hf
  have hfγ : MDifferentiableAt 𝓘(ℝ, ℝ) J (f ∘ γ) 0 := hf0.comp 0 hγ
  have hfγv : mfderiv 𝓘(ℝ, ℝ) J (f ∘ γ) 0 1 = mfderiv I J f (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) := by
    rw [mfderiv_comp 0 hf0 hγ]
    rfl
  have hlimM := riemannianEDistOf_div_tendsto_speed g γ 0 hγ
  have hlimN := riemannianEDistOf_div_tendsto_speed h (f ∘ γ) 0 hfγ
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (riemannianEDistOf h ((f ∘ γ) (0 + t)) ((f ∘ γ) 0)).toReal / t =
        (riemannianEDistOf g (γ (0 + t)) (γ 0)).toReal / t := by
    have hcont : Tendsto (fun t : ℝ => γ (0 + t)) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
      have h1 : Tendsto γ (𝓝 0) (𝓝 p) := hγ0 ▸ hγ.continuousAt.tendsto
      simpa only [zero_add] using h1.mono_left nhdsWithin_le_nhds
    filter_upwards [hcont.eventually hdist] with t ht
    rw [comp_apply, comp_apply, hγ0, ht]
  have hsq := tendsto_nhds_unique (hlimN.congr' hev) hlimM
  have key : ∀ (q : M), q = p → ∀ u : TangentSpace I q, (u : E) = (v : E) →
      ∀ u' : TangentSpace J (f q), u' = mfderiv I J f q u →
      Real.sqrt (h.inner (f q) u' u') = Real.sqrt (g.inner q u u) →
      h.inner (f p) (mfderiv I J f p v) (mfderiv I J f p v) = g.inner p v v := by
    rintro q rfl u hu u' rfl hq
    have huv : u = v := hu
    subst huv
    exact (Real.sqrt_inj (metric_inner_self_nonneg h _ _) (metric_inner_self_nonneg g _ _)).1 hq
  exact key (γ 0) hγ0 _ hγv _ hfγv hsq

/-- **Myers–Steenrod, metric part.** If `f` is differentiable at `p` and preserves the distances
from `p` near `p`, then `df_p` is a linear isometry: `h(df_p v, df_p w) = g(v, w)`. -/
theorem inner_mfderiv_eq_of_eventually_riemannianEDistOf_eq
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) {f : M → N} {p : M}
    (hf : MDifferentiableAt I J f p)
    (hdist : ∀ᶠ x in 𝓝 p, riemannianEDistOf h (f x) (f p) = riemannianEDistOf g x p)
    (v w : TangentSpace I p) :
    h.inner (f p) (mfderiv I J f p v) (mfderiv I J f p w) = g.inner p v w := by
  have key := inner_mfderiv_self_eq_of_eventually_riemannianEDistOf_eq g h hf hdist
  have e := key (v + w)
  simp only [map_add, add_apply] at e
  rw [key v, key w, h.symm (f p) (mfderiv I J f p w) (mfderiv I J f p v), g.symm p w v] at e
  linarith

/-- **A differentiable distance-preserving map is a Riemannian isometry.** If `f` is
differentiable on the open set `U` and `d_h(f a, f b) = d_g(a, b)` for `a, b ∈ U`, then
`f^* h = g` at every point of `U`. -/
theorem pullback_eq_of_mdifferentiableOn_of_distance_preserving
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : MDifferentiableOn I J f U)
    (hdist : ∀ a ∈ U, ∀ b ∈ U, riemannianEDistOf h (f a) (f b) = riemannianEDistOf g a b)
    {x : M} (hx : x ∈ U) (v w : TangentSpace I x) :
    h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g.inner x v w :=
  inner_mfderiv_eq_of_eventually_riemannianEDistOf_eq g h
    ((hf x hx).mdifferentiableAt (hU.mem_nhds hx))
    (by filter_upwards [hU.mem_nhds hx] with y hy using hdist y hy x hx) v w

omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
/-- **`exp_p` is a `C^∞` local diffeomorphism at `0`** (normal coordinates of class `C^∞`): the
inverse function theorem with `d(exp_p)_0 = id`. Its local inverse is `C^∞` near `p`. -/
theorem expMap_isLocalDiffeomorphAt_zero [T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M) (p : M) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (fun u : E => expMap g p u) 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hinv : (mfderiv 𝓘(ℝ, E) I (fun u : E => expMap g p u) 0).IsInvertible := by
    have h : mfderiv 𝓘(ℝ, E) I (fun u : E => expMap g p u) 0 = ContinuousLinearMap.id ℝ E :=
      mfderiv_expMap_at_zero g p
    rw [h]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  exact DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    (isOpen_expDomain g p) (zero_mem_expDomain g p) (contMDiffOn_expMap g p) hinv

omit [NeZero (Module.finrank ℝ E)] in
/-- **The radial chord bound**: for `0 ≤ s ≤ s'` with `s' v` in the domain of `exp_p`,
`d_g(exp_p(s v), exp_p(s' v)) ≤ (s' - s) √(g_p(v, v))`, the length of the radial curve. -/
theorem riemannianEDistOf_expMap_smul_le (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) {s s' : ℝ} (hs : 0 ≤ s) (hss' : s ≤ s')
    (hdom : s' • v ∈ expDomain g p) :
    riemannianEDistOf g (expMap g p (s • v)) (expMap g p (s' • v)) ≤
      ENNReal.ofReal ((s' - s) * Real.sqrt (g.inner p v v)) := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hmem : ∀ r ∈ Icc 0 s', r • v ∈ expDomain g p := by
    intro r hr
    rcases eq_or_lt_of_le (hr.1.trans hr.2) with h0 | hpos
    · have hr0 : r = 0 := le_antisymm (h0 ▸ hr.2) hr.1
      rw [hr0, zero_smul]
      exact zero_mem_expDomain g p
    · have hrv : r • v = (r / s') • (s' • v) := by rw [smul_smul, div_mul_cancel₀ _ hpos.ne']
      rw [hrv]
      exact smul_mem_expDomain hdom ⟨div_nonneg hr.1 hpos.le, (div_le_one hpos).2 hr.2⟩
  let γ : ℝ → M := fun r => expMap g p (r • v)
  let w : E := v
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc s s') := by
    have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun r : ℝ => r • w) :=
      contMDiff_iff_contDiff.2 (contDiff_id.smul contDiff_const)
    exact ((contMDiffOn_expMap g p).comp hline.contMDiffOn
      (fun r hr => hmem r ⟨hs.trans hr.1, hr.2⟩)).of_le (by decide)
  have h1 := Geodesic.riemannianEDist_le_arcLength_of_enorm_eq g hss' hγ
    (fun t _ => tensor0SBundle_enorm_eq_riemannianBundle_enorm g _ _)
  have harc : Variation.arcLength g γ s s' = (s' - s) * Real.sqrt (g.inner p v v) := by
    unfold Variation.arcLength
    rw [intervalIntegral.integral_congr (g := fun _ => Real.sqrt (g.inner p v v))]
    · simp
    · intro r hr
      rw [uIcc_of_le hss'] at hr
      exact congrArg Real.sqrt
        (inner_curveVelocity_expMap_smul g p w (hmem r ⟨hs.trans hr.1, hr.2⟩))
  rw [harc] at h1
  exact h1

/-- **Short radial geodesics are metric segments**: if `g_p(v, v) = 1` and
`0 ≤ s, s' < ρ_p` (the radius `metricCoerciveExpRadius` of the normal ball), then
`d_g(exp_p(s v), exp_p(s' v)) = |s - s'|`. -/
theorem riemannianEDistOf_expMap_smul_eq (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : g.inner p v v = 1) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (hsρ : s < metricCoerciveExpRadius g p) (hs'ρ : s' < metricCoerciveExpRadius g p) :
    riemannianEDistOf g (expMap g p (s • v)) (expMap g p (s' • v)) = ENNReal.ofReal |s - s'| := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hnorm : ∀ r : ℝ, 0 ≤ r → Real.sqrt (g.inner p (r • v) (r • v)) = r := fun r hr => by
    have hrr : g.inner p (r • v) (r • v) = r * r := by simp [hv]
    rw [hrr, Real.sqrt_mul_self hr]
  have hrad : ∀ r : ℝ, 0 ≤ r → r < metricCoerciveExpRadius g p →
      riemannianEDistOf g p (expMap g p (r • v)) = ENNReal.ofReal r := fun r hr hrρ => by
    have h := edist_exp_eq_radius_of_metric g p (a := r • (v : E)) (by rw [hnorm r hr]; exact hrρ)
    rw [hnorm r hr] at h
    exact h
  have hdom : ∀ r : ℝ, 0 ≤ r → r < metricCoerciveExpRadius g p → r • v ∈ expDomain g p :=
    fun r hr hrρ => mem_expDomain_of_norm_lt_radius g p
      (norm_lt_expMapC2Radius_of_sqrt_inner_lt g p (x := r • (v : E))
        (by rw [hnorm r hr]; exact hrρ))
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < metricCoerciveExpRadius g p →
      riemannianEDistOf g (expMap g p (a • v)) (expMap g p (b • v)) = ENNReal.ofReal (b - a) := by
    intro a b ha hab hb
    refine le_antisymm ?_ ?_
    · have h := riemannianEDistOf_expMap_smul_le g p v ha hab (hdom b (ha.trans hab) hb)
      rwa [hv, Real.sqrt_one, mul_one] at h
    · have htri := riemannianEDistOf_triangle g p (expMap g p (a • v)) (expMap g p (b • v))
      rw [hrad b (ha.trans hab) hb, hrad a ha (hab.trans_lt hb)] at htri
      rw [ENNReal.ofReal_sub _ ha, tsub_le_iff_left]
      exact htri
  rcases le_total s s' with h | h
  · rw [key s s' hs h hs'ρ, abs_of_nonpos (sub_nonpos.2 h), neg_sub]
  · rw [riemannianEDistOf_comm, key s' s hs' h hsρ, abs_of_nonneg (sub_nonneg.2 h)]

end Metric

section Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [NeZero (Module.finrank ℝ E')]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [SigmaCompactSpace N]

/-- **Distance-preserving maps send geodesics to geodesics.** Let `N` carry its Riemannian
distance as metric space structure. If `f` preserves distances on `U ⊆ M` and `c` is a unit-speed
metric segment in `U` around time `t` (`d_g(c(t + s), c(t + s')) = |s - s'|` for `|s|, |s'| ≤ R`),
then `f ∘ c` is `C^∞` at `t`, satisfies the geodesic equation of `h` at `t`, and has unit speed.

Superseded by `RicciFlow.Bamler.Spacetime.MyersSteenrodLocal`: the local Myers–Steenrod theorem
is proved there without the metric space structure on `N` (its radial step is
`exists_forall_comp_expMap_smul_eq_expMap_smul`). This lemma is not used downstream. -/
theorem contMDiffAt_comp_and_geodesicEquationAt_of_metric_segment
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (hmetric : ∀ x y : N, edist x y = riemannianEDistOf h x y) {f : M → N} {U : Set M}
    (hdist : ∀ a ∈ U, ∀ b ∈ U, riemannianEDistOf h (f a) (f b) = riemannianEDistOf g a b)
    (c : ℝ → M) (t : ℝ) {R : ℝ} (hR : 0 < R) (hcU : ∀ s ∈ Icc (-R) R, c (t + s) ∈ U)
    (hc : ∀ s ∈ Icc (-R) R, ∀ s' ∈ Icc (-R) R,
      riemannianEDistOf g (c (t + s)) (c (t + s')) = ENNReal.ofReal |s - s'|) :
    ContMDiffAt 𝓘(ℝ, ℝ) J ∞ (f ∘ c) t ∧ Geodesic.HasGeodesicEquationAt h (f ∘ c) t ∧
      h.inner ((f ∘ c) t) (mfderiv 𝓘(ℝ, ℝ) J (f ∘ c) t 1)
        (mfderiv 𝓘(ℝ, ℝ) J (f ∘ c) t 1) = 1 := by
  refine contMDiffAt_and_geodesicEquationAt_of_metric_segment h hmetric (f ∘ c) t hR ?_
  intro s hs s' hs'
  rw [dist_edist, comp_apply, comp_apply, hmetric, hdist _ (hcU s hs) _ (hcU s' hs'),
    hc s hs s' hs', ENNReal.toReal_ofReal (abs_nonneg _)]

end Geodesic

section RadialGeodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [NeZero (Module.finrank ℝ E')]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [SigmaCompactSpace N]

/-- **Distance-preserving maps send short radial geodesics to geodesics.** Let `N` carry its
Riemannian distance as metric space structure, let `f` preserve distances on a neighbourhood `U`
of `p`, and let `g_p(v, v) = 1`. Then for some `ρ > 0` the curve `s ↦ f(exp_p(s v))` is `C^∞`,
satisfies the geodesic equation of `h` and has unit speed at every time `t ∈ (0, ρ)`.

Superseded by `RicciFlow.Bamler.Spacetime.MyersSteenrodLocal`, whose
`exists_forall_comp_expMap_smul_eq_expMap_smul` identifies `s ↦ f(exp_p(s v))` on `[0, L]`,
including `s = 0`, with the radial curve `s ↦ exp^{h'}_{f p}(s u)` of a metric `h'` with
`h'_{f p} = h_{f p}`, without the metric space structure on `N`. (That statement exports only
this equality at `f p`; completeness of `h'` and `h' = h` near `f p` are used inside its proof.)
This lemma is not used downstream. -/
theorem exists_pos_forall_geodesic_comp_expMap_smul
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (hmetric : ∀ x y : N, edist x y = riemannianEDistOf h x y) {f : M → N} {p : M} {U : Set M}
    (hU : U ∈ 𝓝 p)
    (hdist : ∀ a ∈ U, ∀ b ∈ U, riemannianEDistOf h (f a) (f b) = riemannianEDistOf g a b)
    {v : TangentSpace I p} (hv : g.inner p v v = 1) :
    ∃ ρ > 0, ∀ t ∈ Ioo 0 ρ,
      ContMDiffAt 𝓘(ℝ, ℝ) J ∞ (fun s : ℝ => f (expMap g p (s • v))) t ∧
      Geodesic.HasGeodesicEquationAt h (fun s : ℝ => f (expMap g p (s • v))) t ∧
      h.inner (f (expMap g p (t • v)))
        (mfderiv 𝓘(ℝ, ℝ) J (fun s : ℝ => f (expMap g p (s • v))) t 1)
        (mfderiv 𝓘(ℝ, ℝ) J (fun s : ℝ => f (expMap g p (s • v))) t 1) = 1 := by
  obtain ⟨hc0, hcd, -⟩ := expMap_smul_curve g p v
  set c : ℝ → M := fun s : ℝ => expMap g p (s • v) with hcdef
  have hpre : c ⁻¹' U ∈ 𝓝 (0 : ℝ) := hcd.continuousAt.preimage_mem_nhds (hc0 ▸ hU)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hpre
  set ρ := min δ (metricCoerciveExpRadius g p) with hρ
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρr : ρ ≤ metricCoerciveExpRadius g p := min_le_right _ _
  refine ⟨ρ, lt_min hδ (metricCoerciveExpRadius_pos g p), fun t ht => ?_⟩
  set R := min t (ρ - t) / 2 with hRdef
  have hR : 0 < R := half_pos (lt_min ht.1 (sub_pos.2 ht.2))
  have hRt : R < t := (half_lt_self (lt_min ht.1 (sub_pos.2 ht.2))).trans_le (min_le_left _ _)
  have hRρ : R < ρ - t :=
    (half_lt_self (lt_min ht.1 (sub_pos.2 ht.2))).trans_le (min_le_right _ _)
  have hmem : ∀ s ∈ Icc (-R) R, 0 ≤ t + s ∧ t + s < ρ := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine contMDiffAt_comp_and_geodesicEquationAt_of_metric_segment g h hmetric hdist c t hR
    (fun s hs => ?_) (fun s hs s' hs' => ?_)
  · apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hmem s hs).1]
    exact (hmem s hs).2.trans_le hρδ
  · rw [riemannianEDistOf_expMap_smul_eq g p hv (hmem s hs).1 (hmem s' hs').1
      ((hmem s hs).2.trans_le hρr) ((hmem s' hs').2.trans_le hρr)]
    congr 2
    ring

end RadialGeodesic

end RicciFlow.Geometry

end

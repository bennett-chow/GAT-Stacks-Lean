/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218RadialIntegralCurveDenseSplit
import RicciFlow.Bamler.Structure.Box218RadialIntegralCurveDescentProof

/-! # Box 2.18, (Db-2a): a starting point that is not good escapes to `𝒮_X`, over one child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18, behind l.770. The target is
(Db-2a) `Box218RadialEscapeDichotomyStatement` (`Box218RadialIntegralCurveDenseSplit.lean`).

*Proof* (`box218RadialEscapeDichotomy_of_children`). Write `F = f - c ≥ 0`, `R = r(a') = 2√F(a')`
and `V = -(√F)⁻¹ ∇f` (`radialUnitField`). If `R = 0`, the interval `[0, R)` is empty and `a'` is
good. Otherwise `a'` lies in the open set `U = {F > 0}`, on which `V` is smooth
(`RadialDescent.radialUnitField_contMDiffAt`). The generic child
`IntegralCurveEscapeOnOpenStatement` gives a forward integral curve `γ` of `V` in `U` on `[0, t₀)`,
`0 < t₀ ≤ R`, with no cluster point in `U` as `t → t₀⁻` if `t₀ < R`. As `a'` is not good,
`t₀ < R`. Along `γ`, `F(γ t) = (R - t)² / 4` (`radial_eq_of_isMIntegralCurveOn_Ico`, the ODE
comparison of J474 on the shorter interval) and `d_g(γ s, γ t) ≤ t - s` for `0 < s ≤ t < t₀`
(`riemannianEDistOf_le_of_isMIntegralCurveOn_Ico`). By clause 3 (`edist_eq`) `ι ∘ γ` is
`1`-Lipschitz, so it is Cauchy as `t → t₀⁻` and converges in the complete `X` to some `s`. If
`s = ι b`, then `γ t → b` (`ι` is an open embedding) and `F(b) = (R - t₀)² / 4 > 0`, so `b ∈ U` is
a cluster point of `γ`: a contradiction. Hence `s ∉ range ι`.

The only child is the generic escape lemma for a vector field that is `C¹` on an open set; the
library's maximal-curve theory (`maximalIntegralCurve`, TauCeti) needs a globally `C¹` field,
while `V` is not continuous where `F = 0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bundle DifferentialGeometry Metric
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-! ## The child -/

/-- **Child: forward escape lemma for a vector field `C¹` on an open set.** On a smooth Hausdorff
`n`-manifold (without boundary), let `v` be `C¹` on an open set `U ∋ x₀` and `T > 0`. Then there
is a forward integral curve `γ` of `v` from `x₀`, staying in `U`, on `[0, t₀)` for some
`0 < t₀ ≤ T`, which, if `t₀ < T`, has no cluster point in `U` as `t → t₀⁻`.
*Why true:* restrict `v` to the open submanifold `U`, where it is a `C¹` field, and take the
maximal integral curve of `v|_U` through `x₀` (`maximalIntegralCurve`, TauCeti, on
`(α, β) ∋ 0`); put `t₀ = min β T`. If `β ≤ T`, then `t₀ = β` is a finite right endpoint and
`not_mapClusterPt_nhdsLT_maximalIntegralCurve` excludes cluster points in `U`. Integral curves of
`v|_U` are integral curves of `v` in `U` (the inclusion of an open set is a local diffeomorphism).
Equivalently, without the submanifold: glue forward solutions by uniqueness up to the supremum of
existence times in `U`, and extend past `t₀ < T` by the uniform local existence time near a
cluster point `b ∈ U` (`exists_mem_nhds_forall_exists_isMIntegralCurveOn_Ioo`).
*Size:* 120–200 lines (transport of the `C¹` section and of integral curves along the open
inclusion, then the maximal-curve results). -/
def IntegralCurveEscapeOnOpenStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (v : (x : M) → TangentSpace (𝓡 n) x) (U : Set M), IsOpen U →
    (∀ y ∈ U, ContMDiffAt (𝓡 n) (𝓡 n).tangent 1
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 n) M)) y) →
    ∀ (x₀ : M) (T : ℝ), x₀ ∈ U → 0 < T →
    ∃ t₀ ∈ Ioc 0 T, ∃ γ : ℝ → M, γ 0 = x₀ ∧ IsMIntegralCurveOn (I := 𝓡 n) γ v (Ico 0 t₀) ∧
      MapsTo γ (Ico 0 t₀) U ∧ (t₀ < T → ∀ b ∈ U, ¬ MapClusterPt b (𝓝[<] t₀) γ)

namespace RadialEscape

open RadialDescent

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- **The radial identity on a shorter interval.** An integral curve of `V = -(√F)⁻¹ ∇f`,
`F = f - c`, `|∇f|² = F`, on `[0, T)` with `T ≤ r(a) = 2√F(a)` from `a` has
`F(γ t) = (r(a) - t)² / 4` there. (J474's comparison argument, on `[0, T)`.) -/
theorem radial_eq_of_isMIntegralCurveOn_Ico (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n, M; ℝ⟯) (c : ℝ)
    (hE : ∀ y : M,
      g.inner y (gradientFun (I := 𝓡 n) g f y) (gradientFun (I := 𝓡 n) g f y) = f y - c)
    {a : M} {γ : ℝ → M} {T : ℝ} (hγ0 : γ 0 = a) (hT : T ≤ 2 * Real.sqrt (f a - c))
    (hγ : IsMIntegralCurveOn (I := 𝓡 n) γ (radialUnitField g f c) (Ico 0 T)) :
    ∀ t ∈ Ico 0 T, f (γ t) - c = (2 * Real.sqrt (f a - c) - t) ^ 2 / 4 := by
  set R := 2 * Real.sqrt (f a - c) with hR
  have hF0 : ∀ y, 0 ≤ f y - c := sub_nonneg_of_gradNormSq g f c hE
  have hderAt : ∀ t ∈ Ioo 0 T, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (radialUnitField g f c (γ t))) := fun t ht =>
    (hγ.isMIntegralCurveAt (Ico_mem_nhds_iff.mpr ht)).hasMFDerivAt
  have hder : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun τ => f (γ τ) - c) (-Real.sqrt (f (γ t) - c)) t := by
    intro t ht
    have hfd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (γ t) :=
      (f.contMDiff (γ t)).mdifferentiableAt (by simp)
    have h := hfd.hasMFDerivAt.comp t (hderAt t ht)
    have h' : HasDerivAt (f ∘ γ)
        (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ t) (radialUnitField g f c (γ t))) t := by
      have h'' : HasFDerivAt (f ∘ γ) (ContinuousLinearMap.toSpanSingleton ℝ
          (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ t) (radialUnitField g f c (γ t)) : ℝ)) t := by
        refine (hasMFDerivAt_iff_hasFDerivAt.mp h).congr_fderiv ?_
        refine ContinuousLinearMap.ext_ring ?_
        change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ t) ((1 : ℝ) • radialUnitField g f c (γ t)) =
          (1 : ℝ) • (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ t) (radialUnitField g f c (γ t)) : ℝ)
        rw [one_smul, one_smul]
      exact h''
    rw [mfderiv_radialUnitField g f c hE] at h'
    exact h'.sub_const c
  have hcont : ContinuousOn (fun τ => (f (γ τ) - c - (R - τ) ^ 2 / 4) ^ 2) (Ico 0 T) := by
    have hfc : ContinuousOn (fun τ => f (γ τ)) (Ico 0 T) :=
      f.contMDiff.continuous.comp_continuousOn hγ.continuousOn
    exact ((hfc.sub continuousOn_const).sub (by fun_prop)).pow 2
  have hd : ∀ τ ∈ interior (Ico 0 T),
      HasDerivWithinAt (fun τ => (f (γ τ) - c - (R - τ) ^ 2 / 4) ^ 2)
        (2 * (f (γ τ) - c - (R - τ) ^ 2 / 4) * ((R - τ) / 2 - Real.sqrt (f (γ τ) - c)))
        (interior (Ico 0 T)) τ := by
    intro τ hτ
    rw [interior_Ico] at hτ
    have hq : HasDerivAt (fun σ : ℝ => (R - σ) ^ 2 / 4) (-((R - τ) / 2)) τ := by
      have h := (((hasDerivAt_id τ).const_sub R).pow 2).div_const 4
      convert h using 1 <;> first
        | rfl
        | (rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; simp only [id]; push_cast; ring)
    have h := ((hder τ hτ).sub hq).pow 2
    refine HasDerivAt.hasDerivWithinAt ?_
    convert h using 1
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    simp only [Pi.sub_apply]
    push_cast
    ring
  have hnonpos : ∀ τ ∈ interior (Ico 0 T),
      2 * (f (γ τ) - c - (R - τ) ^ 2 / 4) * ((R - τ) / 2 - Real.sqrt (f (γ τ) - c)) ≤ 0 := by
    intro τ hτ
    rw [interior_Ico] at hτ
    have hsq : Real.sqrt ((R - τ) ^ 2 / 4) = (R - τ) / 2 := by
      rw [show (R - τ) ^ 2 / 4 = ((R - τ) / 2) ^ 2 by ring]
      exact Real.sqrt_sq (by linarith [hτ.2])
    rcases le_total (f (γ τ) - c) ((R - τ) ^ 2 / 4) with hle | hle
    · have h1 := Real.sqrt_le_sqrt hle
      rw [hsq] at h1
      have h2 : f (γ τ) - c - (R - τ) ^ 2 / 4 ≤ 0 := by linarith
      have h3 : 0 ≤ (R - τ) / 2 - Real.sqrt (f (γ τ) - c) := by linarith
      nlinarith
    · have h1 := Real.sqrt_le_sqrt hle
      rw [hsq] at h1
      have h2 : 0 ≤ f (γ τ) - c - (R - τ) ^ 2 / 4 := by linarith
      have h3 : (R - τ) / 2 - Real.sqrt (f (γ τ) - c) ≤ 0 := by linarith
      nlinarith
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) hcont hd hnonpos
  intro t ht
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, lt_of_le_of_lt ht.1 ht.2⟩
  have hle := hanti h0 ht ht.1
  have hE0 : f (γ 0) - c - (R - 0) ^ 2 / 4 = 0 := by
    rw [hγ0, hR, sub_zero, mul_pow, Real.sq_sqrt (hF0 a)]
    ring
  simp only [hE0] at hle
  have hsq0 : (f (γ t) - c - (R - t) ^ 2 / 4) ^ 2 = 0 :=
    le_antisymm (by simpa using hle) (sq_nonneg _)
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq0)

/-- **Unit speed on a shorter interval.** An integral curve of `V` on `[0, T)` along which
`F > 0` has `d_g(γ s, γ t) ≤ t - s` for `0 < s ≤ t < T`. -/
theorem riemannianEDistOf_le_of_isMIntegralCurveOn_Ico [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯) (c : ℝ)
    (hE : ∀ y : M,
      g.inner y (gradientFun (I := 𝓡 n) g f y) (gradientFun (I := 𝓡 n) g f y) = f y - c)
    {γ : ℝ → M} {T : ℝ}
    (hγ : IsMIntegralCurveOn (I := 𝓡 n) γ (radialUnitField g f c) (Ico 0 T))
    (hpos : ∀ t ∈ Ico 0 T, 0 < f (γ t) - c) :
    ∀ s t : ℝ, 0 < s → s ≤ t → t < T →
      riemannianEDistOf (I := 𝓡 n) g (γ s) (γ t) ≤ ENNReal.ofReal (t - s) := by
  have hderAt : ∀ t ∈ Ioo 0 T, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (radialUnitField g f c (γ t))) := fun t ht =>
    (hγ.isMIntegralCurveAt (Ico_mem_nhds_iff.mpr ht)).hasMFDerivAt
  have hC1 : ∀ t ∈ Ioo 0 T, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) 1 γ t := fun t ht =>
    ((hγ.isMIntegralCurveAt (Ico_mem_nhds_iff.mpr ht)).contMDiffAt_two
      (radialUnitField_contMDiffAt g f.contMDiff c (hpos t (Ioo_subset_Ico_self ht)))).of_le
      (by norm_num)
  have hspeed : ∀ t ∈ Ioo 0 T, Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) ≤ 1 := by
    intro t ht
    rw [(hderAt t ht).mfderiv]
    change Real.sqrt (g.inner (γ t) ((1 : ℝ) • radialUnitField g f c (γ t))
      ((1 : ℝ) • radialUnitField g f c (γ t))) ≤ 1
    rw [one_smul]
    calc Real.sqrt (g.inner (γ t) (radialUnitField g f c (γ t)) (radialUnitField g f c (γ t)))
        ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (inner_radialUnitField_le_one g f c hE (γ t))
      _ = 1 := Real.sqrt_one
  intro s t hs hst htT
  have hcont : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc s t) := fun σ hσ =>
    (hC1 σ ⟨lt_of_lt_of_le hs hσ.1, lt_of_le_of_lt hσ.2 htT⟩).contMDiffWithinAt
  have h := riemannianEDistOf_le_of_curve_speed_bound (C := 1) g hst hcont
    (fun σ hσ => hspeed σ ⟨hs.trans hσ.1, hσ.2.trans htT⟩)
  rwa [ENNReal.ofReal_one, one_mul] at h

end RadialEscape

open RadialDescent RadialEscape

/-- **(Db-2a) from the generic escape lemma.** A starting point `a'` that is not good escapes:
its maximal forward integral curve of `V = -∇r` in `{F > 0}` stops at a time `t₀ < r(a')`, and
`ι ∘ γ` converges there to a point of `𝒮_X`. -/
theorem box218RadialEscapeDichotomy_of_children (hesc : IntegralCurveEscapeOnOpenStatement) :
    Box218RadialEscapeDichotomyStatement := by
  intro n X _ reg f c hE a' hgood
  -- `r(a') > 0`
  have hRpos : 0 < 2 * Real.sqrt (f a' - c) := by
    by_contra hle
    have h0 : 2 * Real.sqrt (f a' - c) = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    apply hgood
    refine ⟨fun _ => a', rfl, ?_⟩
    rw [h0]
    intro t ht
    exact absurd ht (by simp)
  -- the open set `U = {F > 0}` and the smoothness of `V` there
  let U : Set reg.R := {y | 0 < f y - c}
  have hUo : IsOpen U := isOpen_lt continuous_const (f.contMDiff.continuous.sub continuous_const)
  have hVC : ∀ y ∈ U, ContMDiffAt (𝓡 n) (𝓡 n).tangent 1
      (fun x => (⟨x, radialUnitField reg.g f c x⟩ : TangentBundle (𝓡 n) reg.R)) y :=
    fun y hy => radialUnitField_contMDiffAt reg.g f.contMDiff c hy
  have ha'U : a' ∈ U := by
    change 0 < f a' - c
    exact Real.sqrt_pos.mp (by linarith)
  obtain ⟨t₀, ⟨ht₀pos, ht₀R⟩, γ, hγ0, hγ, hγU, hγesc⟩ :=
    hesc reg.R (radialUnitField reg.g f c) U hUo hVC a' (2 * Real.sqrt (f a' - c)) ha'U hRpos
  -- not good: `t₀ < r(a')`
  have ht₀lt : t₀ < 2 * Real.sqrt (f a' - c) := by
    rcases ht₀R.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hgood
      refine ⟨γ, hγ0, ?_⟩
      rw [← h]
      exact hγ
  -- the radial identity and unit speed along `γ`
  have hrad := radial_eq_of_isMIntegralCurveOn_Ico reg.g f c hE hγ0 ht₀R hγ
  have hpos : ∀ t ∈ Ico 0 t₀, 0 < f (γ t) - c := fun t ht => hγU ht
  have hlip := riemannianEDistOf_le_of_isMIntegralCurveOn_Ico reg.g f c hE hγ hpos
  have hdist : ∀ s t : ℝ, 0 < s → s ≤ t → t < t₀ →
      dist (reg.ι (γ s)) (reg.ι (γ t)) ≤ t - s := by
    intro s t hs hst ht
    have h := hlip s t hs hst ht
    rw [← reg.singular.edist_eq, edist_dist] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp h
  -- `ι ∘ γ` is Cauchy as `t → t₀⁻`
  have hcauchy : Cauchy (map (fun t => reg.ι (γ t)) (𝓝[<] t₀)) := by
    rw [Metric.cauchy_iff]
    refine ⟨map_neBot, fun ε hε => ?_⟩
    refine ⟨(fun t => reg.ι (γ t)) '' Ioo (max 0 (t₀ - ε / 2)) t₀,
      image_mem_map (Ioo_mem_nhdsLT (max_lt ht₀pos (by linarith))), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs.1
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht.1
    have hsε : t₀ - ε / 2 < s := lt_of_le_of_lt (le_max_right _ _) hs.1
    have htε : t₀ - ε / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
    rcases le_total s t with hst | hst
    · calc dist (reg.ι (γ s)) (reg.ι (γ t)) ≤ t - s := hdist s t hs0 hst ht.2
        _ < ε := by linarith [ht.2]
    · rw [dist_comm]
      calc dist (reg.ι (γ t)) (reg.ι (γ s)) ≤ s - t := hdist t s ht0 hst hs.2
        _ < ε := by linarith [hs.2]
  have := reg.singular.complete
  obtain ⟨s₀, hs₀⟩ := CompleteSpace.complete hcauchy
  refine ⟨t₀, ht₀pos, ht₀lt, γ, hγ0, hγ, s₀, ?_, hs₀⟩
  rw [mem_compl_iff]
  rintro ⟨b, rfl⟩
  -- a regular limit `b` would have `F(b) = (r(a') - t₀)² / 4 > 0`, a cluster point in `U`
  have hγb : Tendsto γ (𝓝[<] t₀) (𝓝 b) :=
    reg.singular.isOpenEmbedding.isInducing.tendsto_nhds_iff.mpr hs₀
  have hFb : f b - c = (2 * Real.sqrt (f a' - c) - t₀) ^ 2 / 4 := by
    have h1 : Tendsto (fun t => f (γ t) - c) (𝓝[<] t₀) (𝓝 (f b - c)) :=
      ((f.contMDiff.continuous.tendsto b).comp hγb).sub_const c
    have h3 : Tendsto (fun t : ℝ => (2 * Real.sqrt (f a' - c) - t) ^ 2 / 4) (𝓝[<] t₀)
        (𝓝 ((2 * Real.sqrt (f a' - c) - t₀) ^ 2 / 4)) :=
      (((continuous_const.sub continuous_id).pow 2).div_const 4).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun t => f (γ t) - c) (𝓝[<] t₀)
        (𝓝 ((2 * Real.sqrt (f a' - c) - t₀) ^ 2 / 4)) := by
      refine h3.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ht₀pos] with t ht
      exact (hrad t ⟨ht.1.le, ht.2⟩).symm
    exact tendsto_nhds_unique h1 h2
  have hbU : b ∈ U := by
    change 0 < f b - c
    rw [hFb]
    have : 0 < 2 * Real.sqrt (f a' - c) - t₀ := by linarith
    positivity
  exact hγesc ht₀lt b hbU hγb.mapClusterPt

end RicciFlow.Bamler.Structure

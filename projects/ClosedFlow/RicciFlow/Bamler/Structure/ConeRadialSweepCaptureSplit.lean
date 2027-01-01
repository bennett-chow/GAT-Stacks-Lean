/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeRadialSweepAvoidanceSplit
import RicciFlow.Bamler.Structure.HomothetyFlowConformalSplit
import RicciFlow.Bamler.Structure.HomothetyFlowCurveUniqueProof
import RicciFlow.Bamler.Structure.ConeRadialFlowDisplacementProof

/-! # Box 2.18, (Sw-cap): capture of a failing sweep, split over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18, l.770 (route J457). The target
is (Sw-cap) `ConeRadialSweepCaptureStatement` (`ConeRadialSweepAvoidanceSplit.lean`, frozen).
Write `W = -2∇f` (`coneRadialHomothetyField`), `F = f - c`, `T = log 2`, `D_t`
(`homothetyFlowDomain`) and `Φ_t` (`homothetyFlowMap`).

* (Cf-1, open sibling, J504/J514) `HomothetyFlowDomainSmoothStatement`: only its first part, `D_t`
  open, is used (by (Cp-1)).
* (Cp-1, child, generic ODE) `HomothetyFlowMinimalExitStatement`: if `D_t` is open for `t ≥ 0`
  and some `σ s ∉ D_T`, the existence time along `σ([0, 1])` has a minimum `τ₀ ∈ (0, T]`, attained
  at `s₀`, every `σ s` lies in `D_t` for `t < τ₀`, and the curve from `σ s₀` escapes at `τ₀`.
* (Cp-2, PROVED here: `homothetyFlowSingularLimit`) `HomothetyFlowSingularLimitStatement`: an
  escaping `W`-curve on `[0, τ₀)` with `2√F(γ 0) ≤ ρ` converges in `X` to a singular point `z`
  with `d(ι γ t, z) ≤ ρ (τ₀ - t)`.
* (Cp-3, child, generic Riemannian) `HomothetyFlowCurveLipschitzStatement`: for `∇²f = g/2`,
  `Φ_t` maps a `d_g`-`L`-Lipschitz curve in `D_t` to an `L`-Lipschitz one.
* (Hv-1, PROVED, J505) `homothetyFlowCurveUnique`: `Φ_t (γ 0) = γ t`.
* (Glue, PROVED here) `coneRadialSweepCapture_of_children`; with (Cp-2) inserted,
  `coneRadialSweepCapture_of_openChildren` rests on (Cf-1), (Cp-1) and (Cp-3) only.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Children -/

/-- **Child (Cp-1): the minimal exit time along a curve is attained.** On a Hausdorff manifold
with a Riemannian metric `g` and a smooth `f`, suppose every `D_t` (`t ≥ 0`) is open. Let
`σ : ℝ → M` be continuous on `[0, 1]`, `T > 0`, and `σ s ∉ D_T` for some `s ∈ [0, 1]`. Then there
are `s₀ ∈ [0, 1]` and `τ₀ ∈ (0, T]` such that `σ s ∈ D_t` for all `s ∈ [0, 1]`, `t ∈ [0, τ₀)`, and
an integral curve `γ₀` of `W` from `σ s₀` on `[0, τ₀)` without cluster points as `t → τ₀⁻`.
*Why true:* put `E(p) = sup {τ ∈ [0, T + 1] : p ∈ D_τ}` (the `D_τ` decrease in `τ`). The generic
escape lemma `integralCurveEscapeOnOpen` (`U = M`, horizon `T + 1`) gives `E(p) > 0`, and `D_τ`
open makes `E` lower semicontinuous; so `E ∘ σ` attains its minimum `τ₀ = E(σ s₀) > 0` on the
compact `[0, 1]`, and `τ₀ ≤ T` since `E(σ s) ≤ T` for the failing `s`. For `t < τ₀ ≤ E(σ s)`
some `τ > t` has `σ s ∈ D_τ ⊆ D_t`. The escape lemma at `σ s₀` gives `t₀ ∈ (0, T + 1]` and a curve
on `[0, t₀)` with `t₀ ≤ E(σ s₀) = τ₀ < T + 1`, so it escapes at `t₀`; and `t₀ = τ₀`, else a
curve on `[0, τ]`, `τ ∈ (t₀, τ₀)`, agrees with it on `[0, t₀)` (`homothetyFlowCurveUnique`) and
gives the cluster point `γ(t₀)`.
*Size:* 100–150 lines (sup/inf bookkeeping, a sequence `s_k → s₀`, the escape lemma). -/
def HomothetyFlowMinimalExitStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯),
    (∀ τ : ℝ, 0 ≤ τ → IsOpen (homothetyFlowDomain g f τ)) →
    ∀ (σ : ℝ → M) (T : ℝ), 0 < T → ContinuousOn σ (Icc 0 1) →
    (∃ s ∈ Icc (0 : ℝ) 1, σ s ∉ homothetyFlowDomain g f T) →
    ∃ s₀ ∈ Icc (0 : ℝ) 1, ∃ τ₀ ∈ Ioc 0 T,
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico 0 τ₀, σ s ∈ homothetyFlowDomain g f t) ∧
      ∃ γ₀ : ℝ → M, γ₀ 0 = σ s₀ ∧
        IsMIntegralCurveOn (I := 𝓡 n) γ₀ (coneRadialHomothetyField g f) (Ico 0 τ₀) ∧
        ∀ b : M, ¬ MapClusterPt b (𝓝[<] τ₀) γ₀

/-- **Child (Cp-2): an escaping homothety curve converges to a singular point.** On a singular
space with `|∇f|² = f - c`, let `γ` be an integral curve of `W = -2∇f` on `[0, τ₀)`, `τ₀ > 0`,
with `2√F(γ 0) ≤ ρ` and no cluster point in `ℛ_X` as `t → τ₀⁻`. Then there is `z ∈ 𝒮_X` with
`d(ι γ t, z) ≤ ρ (τ₀ - t)` for `t ∈ [0, τ₀)`.
*Why true:* `(F ∘ γ)' = dF(W) = -2|∇f|² = -2F ∘ γ`, so `F(γ t) = e^{-2t} F(γ 0)` and the speed
`|γ'| = 2√F(γ t) ≤ ρ`; hence `d(ι γ t₁, ι γ t₂) = d_g(γ t₁, γ t₂) ≤ ρ |t₁ - t₂|` (clause 3,
`riemannianEDistOf_le_of_curve_speed_bound`). So `ι γ t` is Cauchy as `t → τ₀⁻` and converges
(clause 1, `X` complete) to some `z`, with `d(ι γ t, z) ≤ ρ (τ₀ - t)` in the limit. If `z = ι p`,
then `γ t → p` (`ι` is an open embedding), a cluster point; so `z ∈ 𝒮_X`.
*Compare:* `box218RadialEscapeDichotomy_of_children` (J492), the same limit for `V = -∇r`.
*Size:* 100–150 lines. -/
def HomothetyFlowSingularLimitStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X)
    (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ),
    (∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
      (gradientFun (I := 𝓡 n) reg.g f y) = f y - c) →
    ∀ (γ : ℝ → reg.R) (τ₀ ρ : ℝ), 0 < τ₀ →
    IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField reg.g f) (Ico 0 τ₀) →
    2 * Real.sqrt (f (γ 0) - c) ≤ ρ →
    (∀ b : reg.R, ¬ MapClusterPt b (𝓝[<] τ₀) γ) →
    ∃ z ∈ (range reg.ι)ᶜ, ∀ t ∈ Ico 0 τ₀, dist (reg.ι (γ t)) z ≤ ρ * (τ₀ - t)

/-- **Child (Cp-3): the homothety flow does not stretch Lipschitz curves.** On a Hausdorff
Riemannian `n`-manifold with `∇²f = g/2`, let `t ≥ 0` and `σ : ℝ → M` be continuous on `[0, 1]`
with `σ([0, 1]) ⊆ D_t` and `d_g(σ s₁, σ s₂) ≤ L |s₁ - s₂|` on `[0, 1]`. Then
`d_g(Φ_t σ s₁, Φ_t σ s₂) ≤ L |s₁ - s₂|` on `[0, 1]`.
*Why true:* by (Hv-2) `D_t` is open and `Φ_t^* g = e^{-2t} g` there, so by (HD-2L) each point of
`D_t` has a neighbourhood on which `Φ_t` is `e^{-t}`-, hence `1`-Lipschitz for `d_g`. The compact
`σ([s₁, s₂])` has a Lebesgue number for this cover: subdivide `s₁ = u₀ < … < u_k = s₂` so that
consecutive `σ u_i` share a neighbourhood; then
`d_g(Φ_t σ s₁, Φ_t σ s₂) ≤ Σ d_g(σ u_i, σ u_{i+1}) ≤ L Σ (u_{i+1} - u_i) = L |s₁ - s₂|`
(chain lemma as `edist_le_half_eVariationOn_of_locally`, factor `1`).
*Size:* 80–150 lines over (Hv-2) `HomothetyFlowConformalStatement` and (HD-2L)
`RiemannianConformalLocalLipschitzStatement` (chain lemma with factor `1`). -/
def HomothetyFlowCurveLipschitzStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯),
    (∀ (y : M) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) g f y v w = (1 / 2) * g.inner y v w) →
    ∀ t : ℝ, 0 ≤ t → ∀ (σ : ℝ → M) (L : ℝ),
    (∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ homothetyFlowDomain g f t) → ContinuousOn σ (Icc 0 1) →
    (∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
      riemannianEDistOf (I := 𝓡 n) g (σ s₁) (σ s₂) ≤ ENNReal.ofReal (L * |s₁ - s₂|)) →
    ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
      riemannianEDistOf (I := 𝓡 n) g (homothetyFlowMap g f t (σ s₁))
        (homothetyFlowMap g f t (σ s₂)) ≤ ENNReal.ofReal (L * |s₁ - s₂|)

/-! ## Glue -/

/-- **(Sw-cap) `ConeRadialSweepCaptureStatement`** over (Cf-1) (openness of `D_t`), (Cp-1),
(Cp-2) and (Cp-3). (Cp-1) gives `s₀`, `τ₀` and the escaping curve `γ₀` from `σ s₀`; (Cp-2) its
singular limit `z`, with `d(ι σ s₀, z) ≤ ρ τ₀` at `t = 0`. For `s ∈ [0, 1]`, `t < τ₀` take any
curve `γ` from `σ s` on `[0, t]`; `γ t = Φ_t σ s` and `γ₀ t = Φ_t σ s₀` (Hv-1), and (Cp-3)
with clause 3 gives `d(ι γ t, ι γ₀ t) ≤ L |s - s₀|`; the triangle inequality finishes. -/
theorem coneRadialSweepCapture_of_children (hsm : HomothetyFlowDomainSmoothStatement)
    (hexit : HomothetyFlowMinimalExitStatement) (hlim : HomothetyFlowSingularLimitStatement)
    (hflip : HomothetyFlowCurveLipschitzStatement) : ConeRadialSweepCaptureStatement := by
  intro n X _ _ reg f c hhess hgrad σ L ρ hLip hρ hbad
  have hL : 0 ≤ L := by
    have h := hLip 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    rw [show |(0 : ℝ) - 1| = 1 by norm_num, mul_one] at h
    exact dist_nonneg.trans h
  have hcont : ContinuousOn σ (Icc 0 1) := by
    rw [reg.singular.isOpenEmbedding.isInducing.continuousOn_iff]
    have hlw : LipschitzOnWith (Real.toNNReal L) (reg.ι ∘ σ) (Icc 0 1) :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        rw [Real.coe_toNNReal _ hL, Real.dist_eq]
        exact hLip x hx y hy
    exact hlw.continuousOn
  have hT : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨s₀, hs₀, τ₀, ⟨hτ₀, hτ₀T⟩, hall, γ₀, hγ₀0, hγ₀, hesc⟩ :=
    hexit reg.R reg.g f (fun τ hτ => (hsm reg.R reg.g f τ hτ).1) σ (Real.log 2) hT hcont hbad
  obtain ⟨z, hz, hzd⟩ :=
    hlim reg f c hgrad γ₀ τ₀ ρ hτ₀ hγ₀ (by rw [hγ₀0]; exact hρ s₀ hs₀) hesc
  have hRlip : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
      riemannianEDistOf (I := 𝓡 n) reg.g (σ s₁) (σ s₂) ≤ ENNReal.ofReal (L * |s₁ - s₂|) := by
    intro s₁ h₁ s₂ h₂
    rw [← reg.singular.edist_eq, edist_le_ofReal (by positivity)]
    exact hLip s₁ h₁ s₂ h₂
  refine ⟨s₀, hs₀, τ₀, hτ₀, hτ₀T, z, hz, ?_, ?_⟩
  · have h := hzd 0 ⟨le_rfl, hτ₀⟩
    rwa [hγ₀0, sub_zero] at h
  intro s hs t ht
  obtain ⟨γ, hγ0, hγ⟩ := hall s hs t ht
  refine ⟨γ, hγ0, hγ, ?_⟩
  have hγ₀t : IsMIntegralCurveOn (I := 𝓡 n) γ₀ (coneRadialHomothetyField reg.g f) (Icc 0 t) :=
    hγ₀.mono (Icc_subset_Ico_right ht.2)
  have h1 : homothetyFlowMap reg.g f t (σ s) = γ t := by
    rw [← hγ0]
    exact homothetyFlowMap_eq_of_isMIntegralCurveOn homothetyFlowCurveUnique reg.g f ht.1 hγ
  have h2 : homothetyFlowMap reg.g f t (σ s₀) = γ₀ t := by
    rw [← hγ₀0]
    exact homothetyFlowMap_eq_of_isMIntegralCurveOn homothetyFlowCurveUnique reg.g f ht.1 hγ₀t
  have h3 := hflip reg.R reg.g f hhess t ht.1 σ L (fun s' hs' => hall s' hs' t ht) hcont hRlip
    s hs s₀ hs₀
  rw [h1, h2, ← reg.singular.edist_eq, edist_le_ofReal (by positivity)] at h3
  calc dist (reg.ι (γ t)) z ≤ dist (reg.ι (γ t)) (reg.ι (γ₀ t)) + dist (reg.ι (γ₀ t)) z :=
        dist_triangle _ _ _
    _ ≤ L * |s - s₀| + ρ * (τ₀ - t) := add_le_add h3 (hzd t ht)

/-! ## (Cp-2) -/

/-- **(Cp-2) `HomothetyFlowSingularLimitStatement`, PROVED.** `F(γ t) = e^{-2t} F(γ 0)` (as in
(HD-1), `coneRadialFlowDisplacement_of_children`), so the speed `2√F(γ t)` is `≤ ρ` and
`d(ι γ t₁, ι γ t₂) ≤ ρ (t₂ - t₁)`; the Cauchy limit `z` is singular, since a regular limit
would be a cluster point (as in `box218RadialEscapeDichotomy_of_children`). -/
theorem homothetyFlowSingularLimit : HomothetyFlowSingularLimitStatement := by
  intro n X _ reg f c hE γ τ₀ ρ hτ₀ hγ hρ hesc
  have hF0 : ∀ x, 0 ≤ f x - c := fun x => by
    rw [← hE x]
    rcases eq_or_ne (gradientFun (I := 𝓡 n) reg.g f x) 0 with hv | hv
    · rw [hv]
      simp
    · exact (reg.g.pos x _ hv).le
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
  have hrate : ∀ x : reg.R,
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x (coneRadialHomothetyField reg.g f x) = -2 * (f x - c) := by
    intro x
    have h1 : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x (coneRadialHomothetyField reg.g f x) =
        reg.g.inner x (gradientFun (I := 𝓡 n) reg.g f x) (coneRadialHomothetyField reg.g f x) :=
      (inner_gradientFun (I := 𝓡 n) reg.g f x _).symm
    rw [h1, coneRadialHomothetyField, map_smul, smul_eq_mul, hE x]
    rfl
  -- `F(γ t) ≤ F(γ 0)` on `[0, τ₀)`, from `F(γ t) = e^{-2t} F(γ 0)`
  have hdec : ∀ b ∈ Ico 0 τ₀, f (γ b) - c ≤ f (γ 0) - c := by
    intro b hb
    have hγb : IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField reg.g f) (Icc 0 b) :=
      hγ.mono (Icc_subset_Ico_right hb.2)
    have hderiv : ∀ t ∈ Icc 0 b,
        HasDerivWithinAt (fun s => f (γ s)) (-2 * (f (γ t) - c)) (Icc 0 b) t := by
      intro t ht
      have h := DifferentialGeometry.Manifold.hasDerivWithinAt_scalar_comp_integralCurve hγb ht
        ((f.contMDiff.mdifferentiable (by simp)) (γ t))
      rw [hrate] at h
      exact h
    have hD : ∀ t ∈ Icc 0 b,
        HasDerivWithinAt (fun s => Real.exp (2 * s) * (f (γ s) - c)) 0 (Icc 0 b) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => Real.exp (2 * s)) (Real.exp (2 * t) * (2 * 1)) t :=
        ((hasDerivAt_id' t).const_mul 2).exp
      have h2 := h1.hasDerivWithinAt.mul ((hderiv t ht).sub_const c)
      convert h2 using 1
      ring
    have hn := (convex_Icc 0 b).norm_image_sub_le_of_norm_hasDerivWithin_le hD
      (C := 0) (fun _ _ => by simp) (left_mem_Icc.mpr hb.1) (right_mem_Icc.mpr hb.1)
    have he : Real.exp (2 * b) * (f (γ b) - c) - Real.exp (2 * 0) * (f (γ 0) - c) = 0 :=
      norm_le_zero_iff.mp (by simpa only [zero_mul] using hn)
    rw [mul_zero, Real.exp_zero, one_mul] at he
    have h1 : 1 ≤ Real.exp (2 * b) := Real.one_le_exp (by linarith [hb.1])
    have h2 : f (γ b) - c ≤ Real.exp (2 * b) * (f (γ b) - c) :=
      le_mul_of_one_le_left (hF0 _) h1
    linarith
  -- the velocity and the speed bound on `(0, τ₀)`
  have hsp : ∀ t ∈ Ioo 0 τ₀, Real.sqrt (reg.g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) ≤ ρ := by
    intro t ht
    have h := (hγ t (Ioo_subset_Ico_self ht)).hasMFDerivAt (Ico_mem_nhds ht.1 ht.2)
    rw [h.mfderiv]
    change Real.sqrt (reg.g.inner (γ t) ((1 : ℝ) • coneRadialHomothetyField reg.g f (γ t))
      ((1 : ℝ) • coneRadialHomothetyField reg.g f (γ t))) ≤ ρ
    rw [one_smul]
    have hin : reg.g.inner (γ t) (coneRadialHomothetyField reg.g f (γ t))
        (coneRadialHomothetyField reg.g f (γ t)) = (2 * Real.sqrt (f (γ t) - c)) ^ 2 := by
      simp only [coneRadialHomothetyField, map_smul, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      rw [hE, mul_pow, Real.sq_sqrt (hF0 _)]
      ring
    rw [hin, Real.sqrt_sq (by positivity)]
    refine le_trans ?_ hρ
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hdec t ⟨ht.1.le, ht.2⟩)) (by norm_num)
  -- `d(ι γ t₁, ι γ t₂) ≤ ρ (t₂ - t₁)`
  have hsec : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 1
      (fun x => (⟨x, coneRadialHomothetyField reg.g f x⟩ : TangentBundle (𝓡 n) reg.R)) :=
    ((gradientFun_smooth (I := 𝓡 n) reg.g f.contMDiff).const_smul_section
      (a := -(2 : ℝ))).of_le (by simp)
  have hdist : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ < τ₀ →
      dist (reg.ι (γ t₁)) (reg.ι (γ t₂)) ≤ ρ * (t₂ - t₁) := by
    intro t₁ t₂ h1 h12 h2
    have hγ12 : IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField reg.g f)
        (Icc t₁ t₂) := hγ.mono fun t ht => ⟨h1.trans ht.1, ht.2.trans_lt h2⟩
    have hC1 := integralCurveIccContMDiff reg.R (coneRadialHomothetyField reg.g f) hsec γ t₁ t₂
      hγ12
    have hmain := riemannianEDistOf_le_intervalIntegral_speed_Ioo reg.g h12 hC1
      (speed := fun _ => ρ) continuousOn_const (fun _ _ => hρ0)
      (fun t ht => hsp t ⟨h1.trans_lt ht.1, ht.2.trans h2⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul, ← reg.singular.edist_eq,
      edist_dist] at hmain
    have h := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h12) hρ0)).mp hmain
    calc _ ≤ (t₂ - t₁) * ρ := h
      _ = ρ * (t₂ - t₁) := mul_comm _ _
  -- `ι ∘ γ` is Cauchy as `t → τ₀⁻`
  have hcauchy : Cauchy (map (fun t => reg.ι (γ t)) (𝓝[<] τ₀)) := by
    rw [Metric.cauchy_iff]
    refine ⟨map_neBot, fun ε hε => ?_⟩
    set δ : ℝ := ε / (ρ + 1) with hδ
    have hδ0 : 0 < δ := div_pos hε (by linarith)
    have hρδ : ρ * δ < ε := by
      rw [hδ, mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    refine ⟨(fun t => reg.ι (γ t)) '' Ioo (max 0 (τ₀ - δ)) τ₀,
      image_mem_map (Ioo_mem_nhdsLT (max_lt hτ₀ (by linarith))), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hs0 : 0 ≤ s := (le_max_left _ _).trans hs.1.le
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht.1.le
    have hsδ : τ₀ - δ < s := lt_of_le_of_lt (le_max_right _ _) hs.1
    have htδ : τ₀ - δ < t := lt_of_le_of_lt (le_max_right _ _) ht.1
    rcases le_total s t with hst | hst
    · calc dist (reg.ι (γ s)) (reg.ι (γ t)) ≤ ρ * (t - s) := hdist s t hs0 hst ht.2
        _ ≤ ρ * δ := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hρ0
        _ < ε := hρδ
    · rw [dist_comm]
      calc dist (reg.ι (γ t)) (reg.ι (γ s)) ≤ ρ * (s - t) := hdist t s ht0 hst hs.2
        _ ≤ ρ * δ := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hρ0
        _ < ε := hρδ
  have := reg.singular.complete
  obtain ⟨z, hz⟩ := CompleteSpace.complete hcauchy
  have hz' : Tendsto (fun t => reg.ι (γ t)) (𝓝[<] τ₀) (𝓝 z) := hz
  refine ⟨z, ?_, ?_⟩
  · rw [mem_compl_iff]
    rintro ⟨b, rfl⟩
    have hγb : Tendsto γ (𝓝[<] τ₀) (𝓝 b) :=
      reg.singular.isOpenEmbedding.isInducing.tendsto_nhds_iff.mpr hz'
    exact hesc b hγb.mapClusterPt
  · intro t ht
    have h1 : Tendsto (fun t' => dist (reg.ι (γ t)) (reg.ι (γ t'))) (𝓝[<] τ₀)
        (𝓝 (dist (reg.ι (γ t)) z)) := tendsto_const_nhds.dist hz'
    have h2 : Tendsto (fun t' : ℝ => ρ * (t' - t)) (𝓝[<] τ₀) (𝓝 (ρ * (τ₀ - t))) :=
      ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto τ₀).mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [Ioo_mem_nhdsLT ht.2] with t' ht'
    exact hdist t t' ht.1 ht'.1.le ht'.2

/-- **(Sw-cap)** over (Cf-1), (Cp-1) and (Cp-3); (Cp-2) is proved. -/
theorem coneRadialSweepCapture_of_openChildren (hsm : HomothetyFlowDomainSmoothStatement)
    (hexit : HomothetyFlowMinimalExitStatement) (hflip : HomothetyFlowCurveLipschitzStatement) :
    ConeRadialSweepCaptureStatement :=
  coneRadialSweepCapture_of_children hsm hexit homothetyFlowSingularLimit hflip

end RicciFlow.Bamler.Structure

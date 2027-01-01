/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsSlice
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime
import RicciFlow.Geometry.Flow.RicciFlow.LocalDistortion

/-! # The time-shift child of the glued-map floors over a worldline child

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21(a)), for the maps `ψ_k = G.map k` of a gluing core.

`limitRowGlueFloorsTimeShift_of_worldline` proves `LimitRowGlueFloorsTimeShiftStatement E`
(`LimitRowGlueFloorsCapture.lean`) over one child,

* `LimitRowGlueFloorsWorldlineStatement E` (**worldlines**): for a compact `K ⊆ ℛ*` there are a
  compact `L'' ⊆ ℛ*` and `η > 0` such that, for large `k`, for `x ∈ K` and `|σ| ≤ η` the point
  `ψ_k x` is `ψ_k x'` for some `x' ∈ L''` at time `t(x) + σ`.

*Assembly.* Take `x_σ` from the worldline child on `K`, so `ψ_k x_σ = ψ_k x`. Every point `P` of
the closed `g_k(T_k + t(x))`-ball of radius `r_s / 2` about `ψ_k x` is `ψ_k x₂` with `x₂ ∈ L'`
at time `t(x)` (`limitRowGlueFloorsSliceCapture`, radius `r_s`), hence (worldline child on `L'`)
`ψ_k x₃` with `x₃ ∈ L₂` at any time `τ` with `|τ - t(x)| ≤ ρ²`; so `|Rm|(P, T_k + τ) ≤ A`
(`limitRowGlueFloorsCurvature` on `L₂`) and `g_k(T_k + t(x) + σ) ≤ 4 g_k(T_k + t(x))` at `P`
(`metric_inner_le_exp_of_local_ricci_norm`) for `ρ` small. The distance comparison
`edistOf_map_le_of_metric_upper_on_opens` through the identity gives
`d_{g_k(T_k + t(x) + σ)}(ψ_k x, y) ≤ 2 d_{g_k(T_k + t(x))}(ψ_k x, y) < 2ρ ≤ r`.

*Why the worldline child is true.* In a chart, the space-time reads `Ψ_k(σ, z)` of `ψ_k` have
`Ψ_k^* ∂_t = ∂_σ - X_k` with `X_k = (dΨ_k)^{-1} ∂_σ Ψ_k → 0` locally uniformly (`time_vector`
and the uniform non-degeneracy of `Ψ_k^* g_k` from `joint_metric`); the integral curve of
`∂_σ - X_k` from `(t(x), z(x))` stays in a compact chart box for `|σ| ≤ η`, and its
`Ψ_k`-image is the static worldline of `ψ_k x` in `M_k × ℝ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The worldline child -/

variable (E) in
/-- **Child (worldlines).** In the situation of the gluing core, for the maps `ψ_k` of every
core along every subsequence `κ` and every compact `K ⊆ ℛ*`, there are a compact `L'' ⊆ ℛ*`
and `η > 0` such that, for large `k`, for `x ∈ K` and `|σ| ≤ η` there is `x' ∈ L''` with
`t(x') = t(x) + σ` and `ψ_k x' = ψ_k x`. See the module docstring for why it is true. -/
def LimitRowGlueFloorsWorldlineStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
      ∀ G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 κ,
      ∀ K : Set R.flow.SpaceTime, IsCompact K →
        K ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
        ∃ L'' : Set R.flow.SpaceTime, IsCompact L'' ∧
          L'' ⊆ limitRowStar Z φ R C M a hI hIn hcompat ∧
        ∃ η : ℝ, 0 < η ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ σ : ℝ, |σ| ≤ η →
          ∃ x' ∈ L'', (x'.time : ℝ) = x.time + σ ∧ G.map k x' = G.map k x

/-! ## Two tools -/

/-- `|Rm| ≤ B` in the `rm04` form of a solution is `curvDerivNorm 0 ≤ B` (the converse of
`sqrt_rm04_le_of_curvDerivNorm`). -/
theorem curvDerivNorm_le_of_sqrt_rm04 {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] {D : Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) (B : ℝ)
    (h : Real.sqrt (normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x)) ≤ B) :
    CheegerGromovCompactness.curvDerivNorm (I := I) (M := M) 0 (S.base.metric t) x ≤ B := by
  have heq := CheegerGromovCompactness.curvNormSq_eq (I := I) S 0 t x
  change Real.sqrt (CheegerGromovCompactness.curvDerivNormSq (I := I) (M := M) 0
    (S.base.metric t) x) ≤ B
  rw [heq]
  simpa only [nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero] using h

omit [FiniteDimensional ℝ E] in
/-- **Distance comparison through the identity**: if `g ≤ L² h` on the closed `h`-ball of
radius `R` about `p`, then `d_g(p, y) ≤ L d_h(p, y)` for `d_h(p, y) < R`. -/
theorem riemannianEDistOf_le_of_metric_upper_on_closedBall {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] (g h : SmoothRiemannianMetric I M) (p y : M) {R L : ℝ}
    (hR : 0 < R) (hL : 0 < L)
    (hupper : ∀ z ∈ riemannianClosedBallOf h p R, ∀ v : TangentSpace I z,
      g.inner z v v ≤ L ^ 2 * h.inner z v v)
    (hy : riemannianEDistOf h p y < ENNReal.ofReal R) :
    riemannianEDistOf g p y ≤ ENNReal.ofReal L * riemannianEDistOf h p y := by
  let U : TopologicalSpace.Opens M := ⊤
  let f : U → M := fun z => (id : M → M) z
  have hf : IsLocalDiffeomorph I I ∞ f :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open (f := id) U
      (fun z => (Diffeomorph.refl I M ∞).isLocalDiffeomorph z.val)
  have hinj : Function.Injective f := fun z₁ z₂ h12 => Subtype.ext h12
  exact edistOf_map_le_of_metric_upper_on_opens g h U f hf hinj ⟨p, trivial⟩ ⟨y, trivial⟩
    hR hL (fun _ _ => trivial) (fun z hz v => by
      rw [DifferentialGeometry.mfderiv_restrict_open (id : M → M) U z, mfderiv_id]
      exact hupper z.val hz v) hy

/-! ## The time-shift child over the worldline child -/

/-- **The time-shift child over the worldline child** (see the module docstring). -/
theorem limitRowGlueFloorsTimeShift_of_worldline
    (hW : LimitRowGlueFloorsWorldlineStatement.{u} E) :
    LimitRowGlueFloorsTimeShiftStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G K hK hKs
  obtain ⟨L₁, hL₁, hL₁s, η₁, hη₁, hW₁⟩ :=
    hW Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G K hK hKs
  obtain ⟨L', hL', hL's, rs, hrs, hcap⟩ :=
    limitRowGlueFloorsSliceCapture Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G K hK hKs
  obtain ⟨L₂, hL₂, hL₂s, η₂, hη₂, hW₂⟩ :=
    hW Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G L' hL' hL's
  obtain ⟨A, hA⟩ :=
    limitRowGlueFloorsCurvature Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G L₂ hL₂ hL₂s
  refine ⟨L₁, hL₁, hL₁s, fun r hr => ?_⟩
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  set Kc : ℝ := n ^ 2 * |A| with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set B : ℝ := 2 * Kc + 1 with hB
  have hB0 : 0 < B := by positivity
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set θ : ℝ := min (min η₁ η₂) (Real.log 4 / B) with hθdef
  have hθ : 0 < θ := lt_min (lt_min hη₁ hη₂) (div_pos hlog hB0)
  have hθ1 : θ ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hθ2 : θ ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hθB : B * θ ≤ Real.log 4 := by
    have h := min_le_right (min η₁ η₂) (Real.log 4 / B)
    rw [← hθdef, le_div_iff₀ hB0] at h
    linarith
  set ρ : ℝ := min (min (r / 2) (rs / 2)) (Real.sqrt θ) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min (by positivity) (by positivity)) (Real.sqrt_pos.2 hθ)
  have hρr : ρ ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρs : ρ ≤ rs / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ2 : ρ ^ 2 ≤ θ := by
    calc ρ ^ 2 ≤ (Real.sqrt θ) ^ 2 := pow_le_pow_left₀ hρ.le (min_le_right _ _) 2
      _ = θ := Real.sq_sqrt hθ.le
  refine ⟨ρ, hρ, by linarith, ?_⟩
  have hκM : ∀ᶠ k in atTop, M ≤ κ k := hκ.tendsto_atTop.eventually_ge_atTop M
  filter_upwards [hW₁, hcap, hW₂, hA, hκM] with k hk1 hkc hk2 hkA hkM
  set X := Z (φ (κ k)) with hX
  intro x hx σ hσ
  obtain ⟨xσ, hxσ, htσ, hmap⟩ := hk1 x hx σ (hσ.trans (hρ2.trans hθ1))
  refine ⟨xσ, hxσ, htσ, fun y hy => ?_⟩
  rw [hmap, htσ]
  set t : ℝ := (x.time : ℝ) with ht
  -- the slab of times
  have hXlt : X.shiftStart < a := by
    have h := hlt (κ k - M)
    rwa [Nat.sub_add_cancel hkM] at h
  rw [LimitRow.shiftStart_eq] at hXlt
  have htime : ∀ s : ℝ, |s| ≤ ρ ^ 2 → a < t + s ∧ t + s < 0 := by
    intro s hs
    obtain ⟨x', hx', hx't, -⟩ := hk1 x hx s (hs.trans (hρ2.trans hθ1))
    obtain ⟨hsw, -⟩ := hL₁s hx'
    rw [hx't] at hsw
    exact hsw
  have hlo := (htime (-(ρ ^ 2)) (by rw [abs_neg, abs_of_nonneg (by positivity)])).1
  have hhi := (htime (ρ ^ 2) (by rw [abs_of_nonneg (by positivity)])).2
  have hslab : Icc (X.T + t - ρ ^ 2) (X.T + t + ρ ^ 2) ⊆ X.D.carrier := by
    refine (Icc_subset_Icc ?_ ?_).trans X.window
    · linarith
    · linarith
  have hreg : Ioo (X.T + t - ρ ^ 2) (X.T + t + ρ ^ 2) ⊆ X.D.regular := by
    refine (Ioo_subset_Ioo ?_ ?_).trans X.regularSlab
    · linarith
    · linarith
  have hsσ : X.T + (t + σ) ∈ Icc (X.T + t - ρ ^ 2) (X.T + t + ρ ^ 2) := by
    obtain ⟨h1, h2⟩ := abs_le.1 hσ
    constructor <;> linarith
  have ht0 : X.T + t ∈ Icc (X.T + t - ρ ^ 2) (X.T + t + ρ ^ 2) := by
    constructor <;> linarith [sq_nonneg ρ]
  have hexp : Real.exp (2 * Kc * |X.T + (t + σ) - (X.T + t)|) ≤ 2 ^ 2 := by
    rw [show X.T + (t + σ) - (X.T + t) = σ by ring]
    have h1 : 2 * Kc * |σ| ≤ B * θ := by
      have h2 : 2 * Kc * |σ| ≤ 2 * Kc * θ :=
        mul_le_mul_of_nonneg_left (hσ.trans hρ2) (by positivity)
      have h3 : B * θ = 2 * Kc * θ + θ := by rw [hB]; ring
      linarith
    calc Real.exp (2 * Kc * |σ|) ≤ Real.exp (Real.log 4) := Real.exp_le_exp.2 (h1.trans hθB)
      _ = 2 ^ 2 := by rw [Real.exp_log (by norm_num)]; norm_num
  -- the metric comparison on the closed ball
  have hupper : ∀ P ∈ riemannianClosedBallOf (X.S.base.metric (X.T + t)) (G.map k x) (rs / 2),
      ∀ v : TangentSpace 𝓘(ℝ, E) P, (X.S.base.metric (X.T + (t + σ))).inner P v v ≤
        2 ^ 2 * (X.S.base.metric (X.T + t)).inner P v v := by
    intro P hP v
    have hPd : riemannianEDistOf (I := 𝓘(ℝ, E)) (X.S.base.metric (X.T + t)) (G.map k x) P <
        ENNReal.ofReal rs :=
      lt_of_le_of_lt hP ((ENNReal.ofReal_lt_ofReal_iff hrs).2 (by linarith))
    obtain ⟨x₂, hx₂, hx₂t, hx₂P⟩ := hkc x hx P hPd
    have hRic : ∀ τ ∈ Icc (X.T + t - ρ ^ 2) (X.T + t + ρ ^ 2), ∀ z ∈ ({P} : Set X.M),
        Real.sqrt (normSq0S (X.S.base.metric τ) z 2 (X.S.ricciAt τ z)) ≤ Kc := by
      intro τ hτ z hz
      rw [mem_singleton_iff] at hz
      rw [hz]
      have hτ' : |τ - X.T - (x₂.time : ℝ)| ≤ η₂ := by
        rw [hx₂t, abs_le]
        obtain ⟨h1, h2⟩ := hτ
        constructor <;> linarith [hρ2, hθ2, ht]
      obtain ⟨x₃, hx₃, hx₃t, hx₃P⟩ := hk2 x₂ hx₂ _ hτ'
      have hc := hkA x₃ hx₃
      rw [hx₃P, hx₂P, hx₃t, show X.T + ((x₂.time : ℝ) + (τ - X.T - (x₂.time : ℝ))) = τ by
        ring] at hc
      have hcd := curvDerivNorm_le_of_sqrt_rm04 X.S τ _ A hc
      have hric := RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm
        X.S.base.metric X.D τ P
      refine hric.trans ?_
      rw [hKc]
      exact mul_le_mul_of_nonneg_left (hcd.trans (le_abs_self A)) (by positivity)
    have hcmp := metric_inner_le_exp_of_local_ricci_norm X.S X.isSolutionOn hslab hreg hRic
      hsσ ht0 (mem_singleton P) v
    exact hcmp.trans (mul_le_mul_of_nonneg_right hexp (metric_inner_self_nonneg _ _ _))
  have hy' : riemannianEDistOf (I := 𝓘(ℝ, E)) (X.S.base.metric (X.T + t)) (G.map k x) y <
      ENNReal.ofReal (rs / 2) := lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal hρs)
  have hd := riemannianEDistOf_le_of_metric_upper_on_closedBall
    (X.S.base.metric (X.T + (t + σ))) (X.S.base.metric (X.T + t)) (G.map k x) y
    (by positivity) two_pos hupper hy'
  refine lt_of_le_of_lt hd ?_
  calc ENNReal.ofReal 2 * riemannianEDistOf (I := 𝓘(ℝ, E)) (X.S.base.metric (X.T + t))
        (G.map k x) y < ENNReal.ofReal 2 * ENNReal.ofReal ρ :=
        ENNReal.mul_lt_mul_right (by simp) ENNReal.ofReal_ne_top hy
    _ = ENNReal.ofReal (2 * ρ) := (ENNReal.ofReal_mul (by norm_num)).symm
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by linarith)

end RicciFlow.Bamler.Structure

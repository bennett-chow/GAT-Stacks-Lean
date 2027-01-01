/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowSurvivalDensityReduction
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowStageRowCaptureProof

/-! # `L3-DU` over a row kernel bound, a density transfer and the stage children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (l.4768–4870);
Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_conv_parab_nbhd` (l.6202), proof of
Claim 9.24.1 (l.6232–6275).

`limitRowRegularScaleWindowSurvivalDensityUnscathed'_of_children` proves the child `L3-DU`
(`LimitRowRegularScaleWindowSurvivalDensityUnscathedStatement'`) over two new children and the
three open stage children of `L4a′-S⁺` (`LimitRowRegularScaleWindowStageRowCaptureProof.lean`):

* `LimitRowStaticWorldlineKernelLowerStatement'` (`DU-K`, row kernel bound): the floor
  `f ≤ ρ⁻¹` at `(x, T - s)` and `r_Rm > e` at a point `zq` at a nearby time, with `x` within
  `r < e` of `zq` at the time `T + t₁`, give a lower bound `c(n, ρ, e, r, B)` of the pole kernel
  at `x` at every time in `(T + t₁, T - s)`, `t₁ ≥ -B`;
* `LimitRowWindowDensityPassStatement'` (`DU-V`, density transfer): if row points converge
  within the window correspondence to a point of `ℛ*` and the row pole kernels at them are
  eventually `≥ c`, then `v^∞ ≥ c` at the limit point;
* `LimitRowWindowStageRowBallStatement'`, `ParabolicStageBallCaptureStatement`,
  `ParabolicStageChartEDistStatement` (the stage children, verbatim).

*Proof over the children.* Fix `δ > 0` and `σ₀ ∈ (max(T/2, T - δ), T)`. The proof of
`L4a′-S⁺` with `σ₀` in place of `-a - t₀` and `T` in place of `T*` (a stage on `(-ρ'²/8, b₁)`,
`σ₀ < b₁ < T`, Claim 9.24.1 (a), (b), the stage capture and continuity) gives a subsequence `ns`,
a limit point `w = χ(σ₀, y) ∈ P°(z; 3ρ'/8, -ρ'²/8, b₁)` and row points `yw k → w` within the
window correspondence; `yw k` is the static worldline point of `xs (ns k + M)` at the time
`t(zs (ns k)) + σ₀`. Eventually this time lies in `(t₀, -s (ns k + M))`, so `DU-K` (with
`r = ρ'/2 < ρ' ≤ e`, `t₁ = t₀`, `B = -a₀`) bounds the row kernels at `yw k` below by `c`, and
`DU-V` gives `v^∞(w) ≥ c`. As `w ∈ P°(z; 3ρ'/8, …)`, it is the point at the time
`t(w) = t₀ + σ₀ ∈ (t₀ + T - δ, t₀ + T)` of the worldline of a point of `B(z, 3ρ'/8)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child `DU-K` (pole kernel lower bound on a static worldline).** For `ρ, r, B > 0` and
`e > r` there are `c > 0` and `η > 0` such that, for every limit row, a point `x` with the
floor `f ≤ ρ⁻¹` at `T - s` (`RegularScaleFloor'`), a point `zq` with `r_Rm(zq, T + t_q) > e`,
`|t_q - t₁| ≤ η` and `d_{g(T + t₁)}(zq, x) < r`, and a time `t` with
`t₁ < t < -s ≤ t₁ + r²`, `-B ≤ t` (all times above the row start `shiftStart`), the pole kernel
satisfies `K(p, T; x, T + t) ≥ c`.

*Why it is true.* By the time modulus of `r_Rm` (`curvatureRadius_sq_le_sq_add_time`),
`r_Rm(zq, T + t₁) > r` once `η ≤ (e² - r²) / (2(n² + 1))`, so `|Rm| ≤ r⁻²` at `x` at the times
`[T + t₁, T + t₁ + r²] ⊇ [T + t, T - s]`, and `R ≤ n² r⁻²` there. Perelman's Harnack inequality
along the constant curve `x` from `τ₀ = s` to `τ₁ = -t` (`terminalPotential_curve_bound`) gives
`√τ₁ f(τ₁) ≤ √s f(s) + (n² r⁻² / 2) √τ₁ (τ₁ - s)`, hence `f(τ₁) ≤ ρ⁻¹ + n² r⁻² B / 2`, and
`K = (4πτ₁)^{-n/2} e^{-f(τ₁)} ≥ (4πB)^{-n/2} e^{-(ρ⁻¹ + n² r⁻² B / 2)}`. -/
def LimitRowStaticWorldlineKernelLowerStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (ρ e r B : ℝ), 0 < ρ → 0 < r → r < e → 0 < B →
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ (Y : ℝ) (Zr : LimitRow.{u} E Y) (x zq : Zr.M) (s t₁ tq t : ℝ),
        Zr.RegularScaleFloor' s ρ x →
        ENNReal.ofReal e < curvatureRadius Zr.S zq (Zr.T + tq) →
        riemannianEDistOf (Zr.S.base.metric (Zr.T + t₁)) zq x < ENNReal.ofReal r →
        |tq - t₁| ≤ η → Zr.shiftStart ≤ t₁ → Zr.shiftStart ≤ tq → tq ≤ 0 →
        t₁ < t → 0 < s → t < -s → -s ≤ t₁ + r ^ 2 → -B ≤ t →
        c ≤ Zr.K Zr.p Zr.T x (Zr.T + t)

variable (E) in
/-- **Child `DU-V` (lower bounds of the row pole kernels pass to `v^∞` at points of `ℛ*`).**
On a window `(a₀, 0)` of a tail `M` of an `𝔽`-limit `(φ, R, C)` of limit rows with its
`Setting`, let row points `yw k` (rows `ns k`, `ns` strictly increasing) converge within the
window correspondence to `w ∈ ℛ*`. If the row pole kernels `K(p, T; yw k)` are eventually
`≥ c`, then `v^∞(w) ≥ c`, where `v^∞ = limitRowStarDensity`.

*Why it is true* (Bamler II, Theorem 9.21). `w = K.lim(p, t)` for an atlas member `K` with `t`
interior (`exists_atlas_point`); the convergence gives chart coordinates `q k → (p, t)` of
`yw k` (`K.converges_iff`). The row pole kernels read through the glued maps converge to `v^∞`
in `C⁰` on a compact chart neighbourhood of `(p, t)` (`limitRowGlueLocalDensity`), and `v^∞` is
continuous there, so `K(p, T; yw k) → v^∞(w)`. -/
def LimitRowWindowDensityPassStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a₀ : ℝ) (M : ℕ),
        (∀ k, (Z (φ (k + M))).shiftStart < a₀) →
      ∀ (hS : Setting (limitRowWindow Z φ R M a₀) (limitRowWindowCorrespondence Z φ R C M a₀)
          (∅ ∩ Ioo a₀ 0) (bamlerHn (Module.finrank ℝ E)))
        (hIn : ∀ o, (limitRowWindow Z φ R M a₀ o).times.Nontrivial)
        (ns : ℕ → ℕ), StrictMono ns →
      ∀ (w : (limitRowWindow Z φ R M a₀ none).flow.SpaceTime)
        (yw : ∀ k, (limitRowWindow Z φ R M a₀ (some (ns k))).flow.SpaceTime),
        ((limitRowWindowCorrespondence Z φ R C M a₀).reindex (Option.map ns)).PointConvergesWithin
          (fun o => (extend (P := fun o => limitRowWindow Z φ R M a₀ (Option.map ns o)) w yw
            o).time)
          (fun o => (extend (P := fun o => limitRowWindow Z φ R M a₀ (Option.map ns o)) w yw
            o).point) (∅ ∩ Ioo a₀ 0) →
        w ∈ smoothSet (limitRowWindowCorrespondence Z φ R C M a₀) (∅ ∩ Ioo a₀ 0)
          hS.ordConnected_times hIn hS.regularPartsCompatible' →
      ∀ c : ℝ, (∀ᶠ k in atTop, c ≤ (Z (φ (ns k + M))).K (Z (φ (ns k + M))).p
          (Z (φ (ns k + M))).T (show (Z (φ (ns k + M))).M from (yw k).point.val)
          ((Z (φ (ns k + M))).T + ((yw k).time : ℝ))) →
        c ≤ limitRowStarDensity R hZ.2.1 (R.flow.restrictSpaceTimeEquiv inter_subset_right w).val

/-- Equal window points have equal manifold points. -/
private theorem lrsdu_point_congr [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {σ : ℕ → ℕ} {M : ℕ} {a₀ : ℝ} {k : ℕ} {w₁ w₂ : (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime}
    (h : w₁ = w₂) :
    (show (Z (φ (σ (k + M)))).M from w₁.point.val) =
      (show (Z (φ (σ (k + M)))).M from w₂.point.val) := by
  subst h
  rfl

/-- **`L3-DU` over its children** (see the module docstring). -/
theorem limitRowRegularScaleWindowSurvivalDensityUnscathed'_of_children
    (hK : LimitRowStaticWorldlineKernelLowerStatement'.{u} E)
    (hV : LimitRowWindowDensityPassStatement'.{u} E)
    (hTb : LimitRowWindowStageRowBallStatement'.{u} E)
    (hG : ParabolicStageBallCaptureStatement.{u})
    (hE : ParabolicStageChartEDistStatement.{u}) :
    LimitRowRegularScaleWindowSurvivalDensityUnscathedStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ a₀ ha₀ M hlt hS hIn
    ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv hrad hprox h T hT hle hsub hU hRm
  have hZ' := isLimitRowSlabLimit_subseq hZ hσ
  -- the row hypotheses of Theorem 9.24 at `zs k`, scale `ρ'/2`
  obtain ⟨α, hα, hP⟩ := selbr_window_rows_thm924 hlim hZ' hS hIn (extend z zs) hconv hρ' hρ1
    hne (by change a₀ + ρ' ^ 2 < (z.time : ℝ); rw [hzt]; exact hlo)
    (by change (z.time : ℝ) < -ρ' ^ 2; rw [hzt]; exact hhi) hrad
  have hρsq : 0 < ρ' ^ 2 := by positivity
  have h4 : (ρ' / 2) ^ 2 = ρ' ^ 2 / 4 := by ring
  have hTpos : 0 < T := hT.1
  have hTle : T ≤ ρ' ^ 2 / 4 := h4 ▸ hT.2
  have hn1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hρe : ρ' ≤ e := by nlinarith
  -- the row kernel bound `DU-K`
  obtain ⟨c, hc, η, hη, hKl⟩ := hK ρ e (ρ' / 2) (-a₀) hρ (by positivity) (by linarith)
    (by linarith)
  refine ⟨3 * ρ' / 8, by linarith, c, hc, fun δ hδ => ?_⟩
  -- the stage time `σ₀ ∈ (T - δ, T)`
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : ℝ, σ₀ = max (T / 2) (T - δ / 2) := ⟨_, rfl⟩
  have hσ₀pos : 0 < σ₀ := by rw [hσ₀]; exact lt_max_of_lt_left (by linarith)
  have hσ₀T : σ₀ < T := by rw [hσ₀]; exact max_lt (by linarith) (by linarith)
  have hσ₀δ : T - δ < σ₀ := by rw [hσ₀]; exact lt_max_of_lt_right (by linarith)
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, b₁ = (σ₀ + T) / 2 := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℝ, T₁ = ρ' ^ 2 / 8 := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = 3 * ρ' / 8 := ⟨_, rfl⟩
  have hσb : σ₀ < b₁ := by rw [hb₁]; linarith
  have hbT : b₁ < T := by rw [hb₁]; linarith
  have hT₁0 : 0 < T₁ := by rw [hT₁]; positivity
  have hr₁0 : 0 < r₁ := by rw [hr₁]; positivity
  have hr₁D : r₁ < ρ' / 2 := by rw [hr₁]; linarith
  -- the stage of the rows on `(-T₁, b₁)` with capture radius `r₁`
  obtain ⟨St⟩ := exists_parabolicStage (a := -T₁) (b := b₁) (r := r₁) hS hS.ordConnected_times
    hIn hS.regularPartsCompatible' z zs hconv (half_pos hρ') hα hP (by linarith) (by linarith)
    (by linarith) (by linarith)
    ⟨a₀ + ρ' ^ 2 / 2, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hzt]; linarith⟩
    ⟨t₀ + T, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hzt]; linarith⟩
    hr₁0 hr₁D
  -- Claim 9.24.1 (a), (b) on the stage at `D₁ = r₁`, `T₁⁻ = T₁`, `T₁⁺ = b₁`
  have hinc : Subtype.val '' (lrwcRS hS hIn).openParabolicNbhd ⟨z, h⟩ r₁ T₁ b₁ ⊆
      Subtype.val '' (lrwcRS hS hIn).openParabolicNbhd ⟨z, h⟩ (ρ' / 2) ((ρ' / 2) ^ 2) T :=
    image_mono ((RicciFlowSpacetime.openParabolicNbhd_mono_right _ _ hbT.le).trans
      (RicciFlowSpacetime.openParabolicNbhd_mono hr₁D.le (by linarith)))
  have hU₁ : (lrwcRS hS hIn).IsOpenUnscathed ⟨z, h⟩ r₁ T₁ b₁ :=
    (hU.mono_right hbT.le).mono hr₁D.le (by linarith)
  obtain ⟨κ, hκ, X, -, -, himage, -, hb9, -⟩ := ParabolicStage.claim9241_ab hS hconv St
    strictMono_id h hr₁0 hT₁0 (by linarith) le_rfl le_rfl le_rfl
    ⟨a₀ + ρ' ^ 2 / 2, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hzt]; linarith⟩
    ⟨t₀ + T, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hzt]; linarith⟩
    hU₁ (hinc.trans hsub)
  -- the row points at the base times, and their stage points
  obtain ⟨v, hv⟩ := hTb Y Z φ R C σ xs a₀ M hlt hS hIn ρ' e t₀ hρ' hne hlo hhi z zs hzt hconv
    hrad hprox
  have hsubT : Tendsto St.sub atTop atTop := St.strictMono_sub.tendsto_atTop
  obtain ⟨q, hq⟩ := hG St (by linarith) (by linarith) (ρ'' := ρ' / 4) (r' := 5 * ρ' / 16)
    (by positivity) (by linarith) (by rw [hr₁]; linarith) (fun k => v (St.sub k))
    ((hsubT.eventually hv).mono fun k hk => hk.1)
  have hιT : Tendsto (fun j => St.sub (κ j)) atTop atTop :=
    hsubT.comp hκ.tendsto_atTop
  have hall := (hκ.tendsto_atTop.eventually hq).and (hιT.eventually hv)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  -- a convergent subsequence of the stage points
  have : TopologicalSpace.MetrizableSpace St.Q := Manifold.metrizableSpace (𝓡 St.dim) St.Q
  have hKc : IsCompact (closure (riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩
      (5 * ρ' / 16))) := (St.ball _ (by rw [hr₁]; linarith)).1
  obtain ⟨y, -, ν, hν, hlimq⟩ := hKc.tendsto_subseq (x := fun j => q (κ (j + N)))
    fun j => subset_closure (hN (j + N) (by omega)).1.1
  have hμ' : StrictMono fun i => ν i + N := fun i j hij => Nat.add_lt_add_right (hν hij) N
  have hlimq' : Tendsto (fun i => q (κ (ν i + N))) atTop (𝓝 y) := hlimq
  -- `y ∈ B_{g′_0}(x′, r₁)`
  have hyball : y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r₁ := by
    obtain ⟨i, hi⟩ := (hlimq'.eventually (eventually_riemannianEDistOf_lt (St.limit 0) y
      (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < ρ' / 16)))).exists
    have hqi := (hN (ν i + N) (by omega)).1.1
    change riemannianEDistOf _ _ _ < _
    calc _ ≤ _ := riemannianEDistOf_triangle (St.limit 0) ⟨St.center, St.center_mem⟩
          (q (κ (ν i + N))) y
      _ < ENNReal.ofReal (5 * ρ' / 16) + ENNReal.ofReal (ρ' / 16) := by
          rw [riemannianEDistOf_comm (St.limit 0) (q (κ (ν i + N))) y]
          exact ENNReal.add_lt_add hqi hi
      _ = ENNReal.ofReal r₁ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), hr₁]
          congr 1
          ring
  -- Claim 9.24.1(b) at `(σ₀, y)` moved to the stage points of the row points
  have hσI : σ₀ ∈ Icc (-T₁) b₁ := ⟨by linarith, hσb.le⟩
  have hp : ((σ₀, y) : ℝ × St.domain) ∈ Ioo (-T₁) b₁ ×ˢ
      riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r₁ :=
    ⟨⟨by linarith, hσb⟩, hyball⟩
  have hc2 := lrsrc_stage_pointConvergesWithin St hσI (κ := id ∘ κ) hμ' (X (σ₀, y)) y
    (fun i => q (κ (ν i + N))) (hb9 (σ₀, y) hp)
    (hE St hσI (hκ.comp hμ') (fun i => q (κ (ν i + N))) y hlimq')
  let ns : ℕ → ℕ := (St.sub ∘ id ∘ κ) ∘ fun i => ν i + N
  have hns : StrictMono ns := ((St.strictMono_sub.comp strictMono_id).comp hκ).comp hμ'
  let yw : ∀ i, (lrwcP Z φ R σ M a₀ (some (ns i))).flow.SpaceTime := fun i =>
    (St.chart (κ (ν i + N))).toSpaceTime (St.toCarrier (κ (ν i + N)) (q (κ (ν i + N))),
      ⟨_, St.times_mem (κ (ν i + N)) σ₀ hσI⟩)
  have hnsT : Tendsto ns atTop atTop := hns.tendsto_atTop
  -- the limit point `w = χ(σ₀, y)`, at the time `t₀ + σ₀`
  set w := X (σ₀, y) with hwdef
  have hzT : Tendsto (fun k => ((zs k).time : ℝ)) atTop (𝓝 t₀) := hzt ▸ hconv.1
  have hwt : (w.time : ℝ) = t₀ + σ₀ := by
    have h1 : Tendsto (fun i => ((zs (ns i)).time : ℝ) + σ₀) atTop (𝓝 (t₀ + σ₀)) :=
      (hzT.comp hnsT).add_const σ₀
    exact tendsto_nhds_unique hc2.1 h1
  have hwN : w ∈ Subtype.val '' (lrwcRS hS hIn).openParabolicNbhd ⟨z, h⟩ r₁ T₁ b₁ :=
    himage.subset (mem_image_of_mem X hp)
  have hwS := hsub (hinc hwN)
  -- the stage charts are static: `yw i` is the worldline point of `xs (ns i + M)`
  have hpt : ∀ i, ((yw i).point.val : (Z (φ (σ (ns i + M)))).M) =
      ((xs (ns i + M)).point.val : (Z (φ (σ (ns i + M)))).M) := by
    intro i
    obtain ⟨⟨-, hh, heq⟩, ⟨-, hpt⟩⟩ := hN (ν i + N) (by omega)
    set k := κ (ν i + N) with hk
    have hO : Ioo (((zs (St.sub k)).time : ℝ) + -T₁) (((zs (St.sub k)).time : ℝ) + b₁) ⊆
        (St.chart k).times := fun t ht => by
      have h' := St.times_mem k (t - ((zs (St.sub k)).time : ℝ))
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rwa [add_sub_cancel] at h'
    have hst := LimitRow.windowRegularChart_slice_eq_of_mem (Z (φ (σ (ns i + M)))) a₀
      (hlt (ns i)) (St.chart k) (hS.hConcentrated (some (ns i))) isOpen_Ioo ordConnected_Ioo hO
      (St.toCarrier k (q k)) (t₁ := ((zs (St.sub k)).time : ℝ) + σ₀)
      (t₂ := ((zs (St.sub k)).time : ℝ)) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    exact hst.trans ((lrsdu_point_congr heq).trans hpt)
  have hyt : ∀ i, ((yw i).time : ℝ) = ((zs (ns i)).time : ℝ) + σ₀ := fun i => rfl
  -- the row kernel bound at `yw i`
  have hgap' : 0 < -a - (t₀ + σ₀) := by linarith
  have hsev : ∀ᶠ n in atTop, 0 < s n ∧ -s n ≤ t₀ + (ρ' / 2) ^ 2 ∧
      -a - (-a - (t₀ + σ₀)) / 2 < -s n := by
    have hs' : Tendsto (fun n => -s n) atTop (𝓝 (-a)) := hs.neg
    filter_upwards [hs (lt_mem_nhds ha),
      hs'.eventually (ge_mem_nhds (show -a < t₀ + (ρ' / 2) ^ 2 by linarith)),
      hs'.eventually (lt_mem_nhds (show -a - (-a - (t₀ + σ₀)) / 2 < -a by linarith))]
      with n h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hzev : ∀ᶠ k in atTop, |((zs k).time : ℝ) - t₀| < min η (min σ₀ ((-a - (t₀ + σ₀)) / 2)) :=
    (Metric.tendsto_nhds.1 hzT) _ (lt_min hη (lt_min hσ₀pos (by linarith)))
  have hsM : Tendsto (fun i => ns i + M) atTop atTop := (tendsto_add_atTop_nat M).comp hnsT
  have hKev : ∀ᶠ i in atTop, c ≤ (Z ((φ ∘ σ) (ns i + M))).K (Z ((φ ∘ σ) (ns i + M))).p
      (Z ((φ ∘ σ) (ns i + M))).T
      (show (Z ((φ ∘ σ) (ns i + M))).M from (yw i).point.val)
      ((Z ((φ ∘ σ) (ns i + M))).T + ((yw i).time : ℝ)) := by
    filter_upwards [hsM.eventually hsev, hnsT.eventually hzev, hnsT.eventually hrad,
      hnsT.eventually hprox] with i hsi hzi hri hpi
    obtain ⟨hs0, hs1, hs2⟩ := hsi
    have hz1 : |((zs (ns i)).time : ℝ) - t₀| < η := hzi.trans_le (min_le_left _ _)
    have hz2 := hzi.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hz3 := hzi.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hz2a, -⟩ := abs_lt.1 hz2
    obtain ⟨-, hz3b⟩ := abs_lt.1 hz3
    have hzm : ((zs (ns i)).time : ℝ) ∈ Icc (Z (φ (σ (ns i + M)))).shiftStart 0 ∩ Ioo a₀ 0 :=
      (zs (ns i)).time.2.1
    have hl : (Z (φ (σ (ns i + M)))).shiftStart < a₀ := hlt (ns i)
    have hk := hKl Y (Z (φ (σ (ns i + M)))) (xs (ns i + M)).point.val (zs (ns i)).point.val
      (s (ns i + M)) t₀ ((zs (ns i)).time : ℝ) (((zs (ns i)).time : ℝ) + σ₀)
      (hxf (ns i + M)) hri
      (hpi.trans_le (ENNReal.ofReal_le_ofReal (by linarith))) hz1.le
      (by linarith) hzm.1.1 hzm.1.2 (by linarith) hs0 (by linarith) hs1
      (by linarith)
    have hk' : c ≤ (Z (φ (σ (ns i + M)))).K (Z (φ (σ (ns i + M)))).p (Z (φ (σ (ns i + M)))).T
        ((yw i).point.val : (Z (φ (σ (ns i + M)))).M)
        ((Z (φ (σ (ns i + M)))).T + ((yw i).time : ℝ)) := by
      rw [hpt i]
      exact hk
    exact hk'
  -- `DU-V`
  have hdens := hV Y Z hlim (φ ∘ σ) R (thm1528SubseqCorrespondence Z φ R C σ) hZ' a₀ M hlt hS
    hIn ns hns w yw hc2 hwS c hKev
  -- the worldline of a point of `B(z, r₁)` through `w`
  obtain ⟨zz, hzz, hzzw⟩ := hwN
  obtain ⟨y', hy', t', -, hsv⟩ := (RicciFlowSpacetime.mem_parabolicNbhd _).1 hzz.1
  have ht' : t' = t₀ + σ₀ := by
    rw [← hsv.time_eq]
    change ((zz.1.time : ℝ)) = _
    rw [hzzw]
    exact hwt
  refine ⟨t', ⟨?_, ?_⟩, y', ?_, zz, hsv, ?_⟩
  · rw [ht', hzt]; linarith
  · rw [ht', hzt]; linarith
  · rw [hr₁] at hy'
    exact hy'
  · rw [hzzw]
    exact hdens

end RicciFlow.Bamler.Structure

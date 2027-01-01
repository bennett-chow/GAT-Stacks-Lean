/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowGlueChartProof
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowStageCapture
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentificationGeneric
import RicciFlow.Bamler.MetricFlow.RegularSliceDistance

/-! # The stage capture `L4a′-S⁺` of the row worldlines over three children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_conv_parab_nbhd` (l.6202, `thm924`), proof
of Claim 9.24.1 (l.6232–6275).

`limitRowRegularScaleWindowStageRowCaptureNbhd'_of_children` proves the child `L4a′-S⁺`
(`LimitRowRegularScaleWindowStageRowCaptureNbhdStatement'`) over four children:

* `LimitRowWindowRowsThm924Statement'` (rows): the row hypotheses of Theorem 9.24 at `zs k` at
  scale `ρ'/2` (the statement of `selbr_window_rows_thm924`, verbatim);
* `LimitRowWindowStageRowBallStatement'` (time shift of the row distance): the static worldline
  point of `xs (k + M)` at the time `t(zs k)` lies in `B(zs k, ρ'/4)`;
* `ParabolicStageBallCaptureStatement` (stage capture with control): points of `B(x_k, ρ'')` at
  the base time are stage points `ψ_k(q_k)` with `q_k ∈ B_{g′_0}(x′, r')`, `ρ'' < r' < r`;
* `ParabolicStageChartEDistStatement` (stage continuity): `q_i → y` in the stage domain gives
  `d(ψ_{θ i}(q_i, σ), ψ_{θ i}(y, σ)) → 0`; proved here (`parabolicStageChartEDist`), so
  `limitRowRegularScaleWindowStageRowCaptureNbhd'_of_three` rests on the first three only.

*Proof.* A stage on `(a₁, b₁)` with capture radius `r₁ = 3ρ'/8` from the rows
(`exists_parabolicStage`), and Claim 9.24.1 (a), (b) on it at `D₁ = r₁`, `T₁⁻ = -a₁`, `T₁⁺ = b₁`
(`ParabolicStage.claim9241_ab`, with `ns = id`). The row points are stage points `ψ_k(q_k)` with
`q_k ∈ B_{g′_0}(x′, 5ρ'/16)`; along a subsequence `q_k → y ∈ B_{g′_0}(x′, 3ρ'/8)`. Claim
9.24.1(b) at `(σ₀, y)`, `σ₀ = -a - t₀`, and the stage continuity give `ψ_k(q_k, σ₀) → w := χ(σ₀, y)`
(`PointConvergesWithin.of_tendsto_edist`); the stage charts are static, so `ψ_k(q_k, σ₀)` is the
row point; `w ∈ χ((-T₁⁻, T₁⁺) × B(x′, D₁)) = P°(z; D₁, -T₁⁻, T₁⁺) ⊆ P°(z; ρ'/2, -(ρ'/2)², T*)`.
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

/-- **Child (stage capture with control).** Let `St` be a parabolic stage with window
`a ≤ 0 ≤ b` and capture radius `r`, and `0 < ρ'' < r' < r`. If eventually `v k` lies in the
regular slice ball `B(x_{sub k}, ρ'')`, then there are stage points `q k` with eventually
`q k ∈ B_{g′_0}(x′, r')` and `ψ_k(q k)` (at the base time) equal to `v k`. True: `St.capture`
gives `q k` (as `ρ'' < r`); a path of the regular slice from `x_{sub k}` to `v k` of length
`< ρ''` stays in `ψ_k(B_{g′_0}(x′, r'))` (by continuity, as the pulled back metrics at `σ = 0`
converge uniformly on the compact closure of `B_{g′_0}(x′, r'')`, `r' < r'' < r`), so its
`g′_0`-length is `< ρ'' (1 + o(1)) < r'`. -/
def ParabolicStageBallCaptureStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
    {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
    {D Tm Tp a b r : ℝ} (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r),
    a ≤ 0 → 0 ≤ b → ∀ {ρ'' r' : ℝ}, 0 < ρ'' → ρ'' < r' → r' < r →
    ∀ v : ∀ k, (P (some (St.sub k))).flow.SpaceTime,
      (∀ᶠ k in atTop, v k ∈ regularSliceBall hI hIn hcompat (some (St.sub k)) (xs (St.sub k))
        ρ'') →
      ∃ q : ℕ → St.domain, ∀ᶠ k in atTop,
        q k ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r' ∧
        ∃ h : ((xs (St.sub k)).time : ℝ) ∈ (St.chart k).times,
          (St.chart k).toSpaceTime (St.toCarrier k (q k), ⟨_, h⟩) = v k

/-- **Child (stage continuity).** For a parabolic stage, `σ ∈ [a, b]`, a strictly increasing
`θ` and stage points `q i → y`, the slice distance of `ψ_{θ i}(q i)` and `ψ_{θ i}(y)` at the
time `t_{θ i} + σ` tends to `0`. True: eventually the pulled back metrics at `σ` are
`≤ 4 g′_σ` on a compact `g′_σ`-ball about `y` (`St.metric_tendsto`), so the distance is at most
`2 d_{g′_σ}(q i, y) → 0` (`RegularChart.edist_slice_le_riemannianEDistOf` and
`edistOf_map_le_of_metric_upper_on_ball`, as in `ConvergenceChartLocalIdentification.lean`). -/
def ParabolicStageChartEDistStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
    {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
    {D Tm Tp a b r : ℝ} (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    {σ : ℝ} (hσ : σ ∈ Icc a b) {θ : ℕ → ℕ}, StrictMono θ →
    ∀ (q : ℕ → St.domain) (y : St.domain), Tendsto q atTop (𝓝 y) →
      Tendsto (fun i => edist
        ((St.chart (θ i)).slice ⟨_, St.times_mem (θ i) σ hσ⟩ (St.toCarrier (θ i) (q i)))
        ((St.chart (θ i)).slice ⟨_, St.times_mem (θ i) σ hσ⟩ (St.toCarrier (θ i) y)))
        atTop (𝓝 0)

section Generic

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- **Claim 9.24.1(b) moved to nearby stage points.** If the stage points `ψ_{κ k}(y)` at the
relative time `σ₀` converge to `w` within `C` (Claim 9.24.1(b)), and along a further subsequence
`μ` the stage points `ψ_{κ (μ i)}(q i)` are slice-close to `ψ_{κ (μ i)}(y)`, then they converge to
`w` along `κ ∘ μ` (`pointConvergesWithin_reindex_comp`,
`PointConvergesWithin.of_tendsto_edist`). -/
theorem lrsrc_stage_pointConvergesWithin
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {σ₀ : ℝ} (hσ : σ₀ ∈ Icc a b)
    {κ μ : ℕ → ℕ} (hμ : StrictMono μ) (w : (P none).flow.SpaceTime) (y : St.domain)
    (q : ℕ → St.domain)
    (hb : ∀ ys : ∀ k, (P (some (St.sub (κ k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (κ k))).time : ℝ) + σ₀ ∈ (St.chart (κ k)).times),
        ys k = (St.chart (κ k)).toSpaceTime (St.toCarrier (κ k) y, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ κ))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ κ))) w ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ κ))) w ys o).point) J)
    (hd : Tendsto (fun i => edist
      ((St.chart (κ (μ i))).slice ⟨_, St.times_mem (κ (μ i)) σ₀ hσ⟩
        (St.toCarrier (κ (μ i)) (q i)))
      ((St.chart (κ (μ i))).slice ⟨_, St.times_mem (κ (μ i)) σ₀ hσ⟩
        (St.toCarrier (κ (μ i)) y))) atTop (𝓝 0)) :
    (C.reindex (Option.map ((St.sub ∘ κ) ∘ μ))).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map ((St.sub ∘ κ) ∘ μ))) w (fun i =>
        (St.chart (κ (μ i))).toSpaceTime (St.toCarrier (κ (μ i)) (q i),
          ⟨_, St.times_mem (κ (μ i)) σ₀ hσ⟩)) o).time)
      (fun o => (extend (P := fun o => P (o.map ((St.sub ∘ κ) ∘ μ))) w (fun i =>
        (St.chart (κ (μ i))).toSpaceTime (St.toCarrier (κ (μ i)) (q i),
          ⟨_, St.times_mem (κ (μ i)) σ₀ hσ⟩)) o).point) J := by
  have hc := pointConvergesWithin_reindex_comp (P := P) (C := C) hμ
    (hb (fun k => (St.chart (κ k)).toSpaceTime (St.toCarrier (κ k) y,
      ⟨_, St.times_mem (κ k) σ₀ hσ⟩)) fun _ _ => rfl)
  let x' : ∀ o : Option ℕ, (P (o.map ((St.sub ∘ κ) ∘ μ))).flow.Slice
      ((extend (P := fun o => P (o.map ((St.sub ∘ κ) ∘ μ))) w (fun i =>
        (St.chart (κ (μ i))).toSpaceTime (St.toCarrier (κ (μ i)) y,
          ⟨_, St.times_mem (κ (μ i)) σ₀ hσ⟩)) o).time) := fun o =>
    match o with
    | none => w.point
    | some i => (St.chart (κ (μ i))).slice ⟨_, St.times_mem (κ (μ i)) σ₀ hσ⟩
        (St.toCarrier (κ (μ i)) (q i))
  exact (pointConvergesWithin_congr (F := fun o => (P (o.map ((St.sub ∘ κ) ∘ μ))).flow)
    (X := fun o => ⟨_, x' o⟩) (funext fun o => by cases o <;> rfl) J).mp
    (hc.of_tendsto_edist (x' := x') rfl hd)

open DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions in
/-- **The stage continuity child holds** (the estimate of `ConvergenceChartLocalIdentification`,
S-924B step 1): eventually the pulled back metrics at `σ` are `≤ 4 g′_σ` on a compact
`g′_σ`-ball about `y`, so `d(ψ(q i), ψ(y)) ≤ 2 d_{g′_σ}(y, q i) → 0`. -/
theorem parabolicStageChartEDist : ParabolicStageChartEDistStatement.{u} := by
  intro I P hI hIn hcompat xs D Tm Tp a b r St σ hσ θ hθ q y hq
  obtain ⟨R, hR, hL₀, -⟩ :=
    exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds (St.limit σ) y univ_mem
  have : Nonempty St.domain := ⟨y⟩
  have hup : ∀ᶠ k in atTop, ∀ z ∈ riemannianClosedBallOf (St.limit σ) y R,
      ∀ v : TangentSpace (𝓡 St.dim) z, ((St.chart k).metric (((xs (St.sub k)).time : ℝ) + σ)).inner
        (St.toCarrier k z) (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (St.toCarrier k) z v)
        (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (St.toCarrier k) z v) ≤
          2 ^ 2 * (St.limit σ).inner z v v := by
    filter_upwards [St.metric_tendsto _ hL₀ 0 (1 - 4⁻¹) (by norm_num)] with k hk z hz v
    have h := (inner_comparison_of_metricDerivNormSupOn_lt hL₀ (by norm_num : (1 : ℝ) < 4)
      (hk σ hσ) hz v).2
    rw [localPullMetric_inner] at h
    calc _ ≤ 4 * (St.limit σ).inner z v v := h
      _ = 2 ^ 2 * (St.limit σ).inner z v v := by norm_num
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hc : 0 < min (ENNReal.ofReal R) (ε / 2) :=
    lt_min (ENNReal.ofReal_pos.2 hR) (ENNReal.half_pos hε.ne')
  filter_upwards [hθ.tendsto_atTop.eventually hup,
    hq.eventually (eventually_riemannianEDistOf_lt (St.limit σ) y hc)] with i hi hqi
  let Φ := partialDiffeomorphOfInjOnOpen (St.toCarrier (θ i)) isOpen_univ
    ((St.isLocalDiffeomorph (θ i)).isLocalDiffeomorphOn _) (St.injective (θ i)).injOn
  have hd := edistOf_map_le_of_metric_upper_on_ball _ _ Φ y (q i) hR zero_lt_two
    (fun _ _ => mem_univ _) hi (hqi.trans_le (min_le_left _ _))
  refine (RegularChart.edist_slice_le_riemannianEDistOf _ _ _ _).trans ?_
  rw [riemannianEDistOf_comm]
  refine hd.trans ?_
  calc ENNReal.ofReal 2 * riemannianEDistOf (St.limit σ) y (q i)
      ≤ ENNReal.ofReal 2 * (ε / 2) := by gcongr; exact (hqi.trans_le (min_le_right _ _)).le
    _ = ε := by
      rw [ENNReal.ofReal_ofNat, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (rows).** The statement of `selbr_window_rows_thm924`, verbatim: the row hypotheses
of Theorem 9.24 at a scale `ρ/2` fixed in advance. True: it is `selbr_window_rows_thm924`. -/
def LimitRowWindowRowsThm924Statement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y}, Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}, IsLimitRowSlabLimit Z φ R C → ∀ {a : ℝ} {M : ℕ}
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (W : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime),
    (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
      (fun o => (W o).time) (fun o => (W o).point) (∅ ∩ Ioo a 0) →
    ∀ {ρ e : ℝ}, 0 < ρ → ρ ^ 2 ≤ 1 → (Module.finrank ℝ E : ℝ) * ρ ≤ e →
    a + ρ ^ 2 < ((W none).time : ℝ) → ((W none).time : ℝ) < -ρ ^ 2 →
    (∀ᶠ k in atTop, ENNReal.ofReal e <
      selbrRowRadius Z (φ (k + M)) (W (some k)).point.val ((W (some k)).time : ℝ)) →
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ k in atTop,
      ∃ h : W (some k) ∈ (limitRowWindow Z φ R M a (some k)).flow.regularPart,
      (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
        ).IsOpenUnscathed ⟨W (some k), h⟩ (ρ / 2) ((ρ / 2) ^ 2) ((ρ / 2) ^ 2) ∧
      (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
        ).RmBoundedOn ((regularSpacetime hS.ordConnected_times hIn
          hS.regularPartsCompatible' (some k)).openParabolicNbhd ⟨W (some k), h⟩ (ρ / 2)
            ((ρ / 2) ^ 2) ((ρ / 2) ^ 2)) ((ρ / 2) ^ 2)⁻¹ ∧
      ENNReal.ofReal α ≤ regularBallVolume hS.ordConnected_times hIn
        hS.regularPartsCompatible' (some k) (W (some k)) (ρ / 2)

variable (E) in
/-- **Child (time shift of the row distance).** On a window, let `zs k → z` with `t(z) = t₀`,
`r_Rm(zs k) > e ≥ n ρ'` and `d_{g(T + t₀)}(zs k, xs (k + M)) < ρ'/8` eventually. Then there are
window points `v k` with eventually `v k ∈ B(zs k, ρ'/4)` (the regular slice ball at the time
`t(zs k)`) at the manifold point of `xs (k + M)`. True: the rows are smooth, so `B(zs k, ρ'/4)`
is the `g(T + t(zs k))`-ball; `|Rm| ≤ e⁻²` on the two-sided parabolic ball of radius `e ≥ ρ'`
about `zs k` and `t(zs k) → t₀` give `d_{g(T + t(zs k))} ≤ (1 + o(1)) d_{g(T + t₀)}` on
`B_{g(T + t₀)}(zs k, ρ'/8)`. -/
def LimitRowWindowStageRowBallStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (σ : ℕ → ℕ) (xs : ∀ n, (Z (φ (σ n))).slabPair.flow.SpaceTime)
    (a₀ : ℝ) (M : ℕ), (∀ k, (Z ((φ ∘ σ) (k + M))).shiftStart < a₀) →
    ∀ (hS : Setting (lrwcP Z φ R σ M a₀) (lrwcC Z φ R C σ M a₀) (∅ ∩ Ioo a₀ 0)
        (bamlerHn (Module.finrank ℝ E)))
      (hIn : ∀ o, (lrwcP Z φ R σ M a₀ o).times.Nontrivial)
      (ρ' e t₀ : ℝ), 0 < ρ' → (Module.finrank ℝ E : ℝ) * ρ' ≤ e →
        a₀ + ρ' ^ 2 < t₀ → t₀ < -ρ' ^ 2 →
      ∀ (z : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime)
        (zs : ∀ k, (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime),
        (z.time : ℝ) = t₀ →
        (lrwcC Z φ R C σ M a₀).PointConvergesWithin (fun o => (extend z zs o).time)
          (fun o => (extend z zs o).point) (∅ ∩ Ioo a₀ 0) →
        (∀ᶠ k in atTop, ENNReal.ofReal e <
          selbrRowRadius Z ((φ ∘ σ) (k + M)) (zs k).point.val ((zs k).time : ℝ)) →
        (∀ᶠ k in atTop, riemannianEDistOf
          ((Z (φ (σ (k + M)))).S.base.metric ((Z (φ (σ (k + M)))).T + t₀))
          (show (Z (φ (σ (k + M)))).M from (zs k).point.val)
          (show (Z (φ (σ (k + M)))).M from (xs (k + M)).point.val) <
            ENNReal.ofReal (ρ' / 8)) →
        ∃ v : ∀ k, (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime, ∀ᶠ k in atTop,
          v k ∈ regularSliceBall hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
            (zs k) (ρ' / 4) ∧
          (show (Z (φ (σ (k + M)))).M from (v k).point.val) =
            (show (Z (φ (σ (k + M)))).M from (xs (k + M)).point.val)

/-- Equal window points have equal manifold points. -/
private theorem lrsrc_point_congr [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {σ : ℕ → ℕ} {M : ℕ} {a₀ : ℝ} {k : ℕ} {w₁ w₂ : (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime}
    (h : w₁ = w₂) :
    (show (Z (φ (σ (k + M)))).M from w₁.point.val) =
      (show (Z (φ (σ (k + M)))).M from w₂.point.val) := by
  subst h
  rfl

/-- **`L4a′-S⁺` over its four children** (see the module docstring). -/
theorem limitRowRegularScaleWindowStageRowCaptureNbhd'_of_children
    (hR : LimitRowWindowRowsThm924Statement'.{u} E)
    (hT : LimitRowWindowStageRowBallStatement'.{u} E)
    (hG : ParabolicStageBallCaptureStatement.{u})
    (hE : ParabolicStageChartEDistStatement.{u}) :
    LimitRowRegularScaleWindowStageRowCaptureNbhdStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ a₀ ha₀ M hlt hS hIn
    ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv hrad hprox h Tstar hTs hsub hU hRm hsurv
  -- the rows hypotheses at `zs k`, scale `ρ'/2`
  obtain ⟨α, hα, hP⟩ := hR hlim (isLimitRowSlabLimit_subseq hZ hσ) hS hIn (extend z zs) hconv
    hρ' hρ1 hne (by change a₀ + ρ' ^ 2 < (z.time : ℝ); rw [hzt]; exact hlo)
    (by change (z.time : ℝ) < -ρ' ^ 2; rw [hzt]; exact hhi) hrad
  -- the constants: `σ₀ = -a - t₀ < b₁ < T*`, the stage window `(-T₁, b₁)`, radius `r₁ = 3ρ'/8`
  have hρsq : 0 < ρ' ^ 2 := by positivity
  have h4 : (ρ' / 2) ^ 2 = ρ' ^ 2 / 4 := by ring
  have hTpos : 0 < Tstar := hTs.1
  have hTle : Tstar ≤ ρ' ^ 2 / 4 := h4 ▸ hTs.2
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : ℝ, σ₀ = -a - t₀ := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, b₁ = (σ₀ + Tstar) / 2 := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℝ, T₁ = ρ' ^ 2 / 8 := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = 3 * ρ' / 8 := ⟨_, rfl⟩
  have hσ₀pos : 0 < σ₀ := by rw [hσ₀]; linarith
  have hσ₀T : σ₀ < Tstar := by rw [hσ₀]; exact hsurv
  have hσb : σ₀ < b₁ := by rw [hb₁]; linarith
  have hbT : b₁ < Tstar := by rw [hb₁]; linarith
  have hT₁0 : 0 < T₁ := by rw [hT₁]; positivity
  have hr₁0 : 0 < r₁ := by rw [hr₁]; positivity
  have hr₁D : r₁ < ρ' / 2 := by rw [hr₁]; linarith
  -- the stage of the rows on `(-T₁, b₁)` with capture radius `r₁`
  obtain ⟨St⟩ := exists_parabolicStage (a := -T₁) (b := b₁) (r := r₁) hS hS.ordConnected_times
    hIn hS.regularPartsCompatible' z zs hconv (half_pos hρ') hα hP (by linarith) (by linarith)
    (by linarith) (by linarith)
    ⟨a₀ + ρ' ^ 2 / 2, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hzt]; linarith⟩
    ⟨t₀ + Tstar, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hzt]; linarith⟩
    hr₁0 hr₁D
  -- Claim 9.24.1 (a), (b) on the stage at `D₁ = r₁`, `T₁⁻ = T₁`, `T₁⁺ = b₁`
  have hinc : Subtype.val '' (lrwcRS hS hIn).openParabolicNbhd ⟨z, h⟩ r₁ T₁ b₁ ⊆
      Subtype.val '' (lrwcRS hS hIn).openParabolicNbhd ⟨z, h⟩ (ρ' / 2) ((ρ' / 2) ^ 2) Tstar :=
    image_mono ((RicciFlowSpacetime.openParabolicNbhd_mono_right _ _ hbT.le).trans
      (RicciFlowSpacetime.openParabolicNbhd_mono hr₁D.le (by linarith)))
  have hU₁ : (lrwcRS hS hIn).IsOpenUnscathed ⟨z, h⟩ r₁ T₁ b₁ :=
    (hU.mono_right hbT.le).mono hr₁D.le (by linarith)
  obtain ⟨κ, hκ, X, -, -, himage, -, hb9, -⟩ := ParabolicStage.claim9241_ab hS hconv St
    strictMono_id h hr₁0 hT₁0 (by linarith) le_rfl le_rfl le_rfl
    ⟨a₀ + ρ' ^ 2 / 2, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hzt]; linarith⟩
    ⟨t₀ + Tstar, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hzt]; linarith⟩
    hU₁ (hinc.trans hsub)
  -- the row points at the base times, and their stage points
  obtain ⟨v, hv⟩ := hT Y Z φ R C σ xs a₀ M hlt hS hIn ρ' e t₀ hρ' hne hlo hhi z zs hzt hconv
    hrad hprox
  have hsubT : Tendsto St.sub atTop atTop := St.strictMono_sub.tendsto_atTop
  obtain ⟨q, hq⟩ := hG St (by linarith) (by linarith) (ρ'' := ρ' / 4) (r' := 5 * ρ' / 16)
    (by positivity) (by linarith) (by rw [hr₁]; linarith) (fun k => v (St.sub k))
    ((hsubT.eventually hv).mono fun k hk => hk.1)
  -- the row times lie in the window eventually
  have hsev : ∀ᶠ n in atTop, s (n + M) ∈ Ioo 0 (-a₀) :=
    (tendsto_add_atTop_nat M).eventually (hs (Ioo_mem_nhds ha (by linarith)))
  have hιT : Tendsto (fun j => St.sub (κ j)) atTop atTop :=
    hsubT.comp hκ.tendsto_atTop
  have hall := (hκ.tendsto_atTop.eventually hq).and (hιT.eventually (hv.and hsev))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  -- a convergent subsequence of the stage points
  have : TopologicalSpace.MetrizableSpace St.Q := Manifold.metrizableSpace (𝓡 St.dim) St.Q
  have hK : IsCompact (closure (riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩
      (5 * ρ' / 16))) := (St.ball _ (by rw [hr₁]; linarith)).1
  obtain ⟨y, -, ν, hν, hlimq⟩ := hK.tendsto_subseq (x := fun j => q (κ (j + N)))
    fun j => subset_closure (hN (j + N) (by omega)).1.1
  have hμ : StrictMono fun i => ν i + N := fun i j hij => Nat.add_lt_add_right (hν hij) N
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
  have hc2 := lrsrc_stage_pointConvergesWithin St hσI (κ := id ∘ κ) hμ (X (σ₀, y)) y
    (fun i => q (κ (ν i + N))) (hb9 (σ₀, y) hp)
    (hE St hσI (hκ.comp hμ) (fun i => q (κ (ν i + N))) y hlimq')
  let ns : ℕ → ℕ := (St.sub ∘ id ∘ κ) ∘ fun i => ν i + N
  let yw : ∀ i, (lrwcP Z φ R σ M a₀ (some (ns i))).flow.SpaceTime := fun i =>
    (St.chart (κ (ν i + N))).toSpaceTime (St.toCarrier (κ (ν i + N)) (q (κ (ν i + N))),
      ⟨_, St.times_mem (κ (ν i + N)) σ₀ hσI⟩)
  have hnsT : Tendsto ns atTop atTop :=
    (((St.strictMono_sub.comp strictMono_id).comp hκ).comp hμ).tendsto_atTop
  refine ⟨ns, ((St.strictMono_sub.comp strictMono_id).comp hκ).comp hμ, X (σ₀, y), yw, ?_,
    fun i => ?_, fun i => ?_, hc2,
    hinc (himage.subset (mem_image_of_mem X hp))⟩
  · -- the time of the limit point: `t(zs (ns i)) + σ₀ → t₀ + σ₀ = -a`
    have h1 : Tendsto (fun i => ((zs (ns i)).time : ℝ) + σ₀) atTop (𝓝 (t₀ + σ₀)) := by
      have h0 : Tendsto (fun k => ((zs k).time : ℝ)) atTop (𝓝 t₀) := hzt ▸ hconv.1
      exact (h0.comp hnsT).add_const σ₀
    have h2 := hc2.1
    exact (tendsto_nhds_unique h2 h1).trans (by rw [hσ₀]; ring)
  · -- the stage charts are static
    obtain ⟨⟨-, hh, heq⟩, ⟨-, hpt⟩, -⟩ := hN (ν i + N) (by omega)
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
    exact hst.trans ((lrsrc_point_congr heq).trans hpt)
  · -- the row times lie in the window
    have hsi : s (ns i + M) ∈ Ioo 0 (-a₀) := (hN (ν i + N) (by omega)).2.2
    have hti := (xs (ns i + M)).time.2
    rw [hxt] at hti
    exact ⟨⟨⟨by linarith [hlt (ns i), hsi.2], by linarith [hsi.1]⟩, by linarith [hsi.2],
      by linarith [hsi.1]⟩, hti⟩

/-- **`L4a′-S⁺` over three children** (rows, time shift of the row distance, stage capture with
control); the stage continuity child is `parabolicStageChartEDist`. -/
theorem limitRowRegularScaleWindowStageRowCaptureNbhd'_of_three
    (hR : LimitRowWindowRowsThm924Statement'.{u} E)
    (hT : LimitRowWindowStageRowBallStatement'.{u} E)
    (hG : ParabolicStageBallCaptureStatement.{u}) :
    LimitRowRegularScaleWindowStageRowCaptureNbhdStatement'.{u} E :=
  limitRowRegularScaleWindowStageRowCaptureNbhd'_of_children hR hT hG parabolicStageChartEDist

end RicciFlow.Bamler.Structure

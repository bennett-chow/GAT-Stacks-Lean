/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWindowSameTimeStageCaptureProof
import RicciFlow.Bamler.Regularity.CurvatureRadiusTime
import RicciFlow.Bamler.Regularity.CurvatureRadiusSpatial

/-! # (17-b) the backward shift, over a subconvergence child and a radius-floor child

Bamler II, arXiv:2008.09298v2, Claim 9.24.1(b) (l.6232–6275) and Theorem 9.31(c); Bamler III,
arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131. Target:
`LimitRowLinkBackwardShiftStatement E` (`CentredLimitWindowLinkStepCaptureGenProof.lean`, J109).

The conclusion of (17-b) has two parts: a subsequence of the shifted targets `(bₖ, vₖ)` converges
within `C`, and the limit is regular. As for (17-a) (`limitRowLinkSameTimeCapture_of_subconverge`),
the second part is proved here from a row-radius floor at the shifted targets:

* (17-b-i) `LimitRowLinkBackwardShiftSubconvergeStatement` (open): the binders of (17-b); a
  subsequence of `(bₖ, vₖ)` converges within `C` to some point of the limit.
* (17-b-ii) `LimitRowBackwardShiftRadiusFloorStatement` (proved here,
  `limitRowBackwardShiftRadiusFloor`): a single-row estimate. There is `c = c(n) > 0` with:
  `r_Rm(a, T + u) ≥ ρ`, `d_{T+u}(a, b) < ρ/32` and `v ∈ [u - (ρ/32)², u]` give
  `r_Rm(b, T + v) ≥ c ρ`; `c = e^{-n²/64}/8` by the multiplicative metric comparison
  `metric_inner_exp_bounds_of_curvature_bound` (a row copy of the private `time_transfer`).
* the existing `limitRowRadiusFloorLimitRegular` (`RowSliceGoodLimitRegularGenBridge.lean`,
  proved): a within-`C` limit, at a negative time, of row points with a row-radius floor is
  regular (Bamler II Definition 9.30, Theorems 9.31(a) and 9.24).

`limitRowLinkBackwardShift_of_children` proves (17-b) over (17-b-i), (17-b-ii), and
`limitRowLinkBackwardShift_of_subconverge` over (17-b-i) alone; with (17-a)
(`limitRowLinkSameTimeCapture`, J157) this gives (17-L)
`limitRowLinkStepCapture_of_shiftSubconverge` and the leaf-17 corollaries (every `n`, and
`n = 4`), all over (17-b-i) alone.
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

/-! ## The children -/

variable (E) in
/-- **Child (17-b-i): backward-shift subconvergence** (Bamler II, arXiv:2008.09298v2, Claim
9.24.1(b) l.6232–6275 and Theorem 9.31(c); Bamler III l.7127–7131). The binders of (17-b)
(`LimitRowLinkBackwardShiftStatement`). Then a subsequence of the shifted targets `(bₖ, vₖ)`
converges within `C` to some point of the limit (no regularity claimed).

*Why true.* It is (17-b) with the conclusion `yinf' ∈ ℛ` dropped. Route (the docstring of
(17-b)): the window transfer `limitRowSameTimeWindowTransfer` at the anchors `(bₖ, uₖ) → y'`
(row radius `≥ ρ/2` there, `LimitRow.curvatureRadius_half_of_edist_lt`); `thm924` and the stage
of `exists_parabolicStage` about `y'`, whose charts are static in the rows, so
`(bₖ, vₖ) = ψₖ(qₖ, vₖ - uₖ)`; Claim 9.24.1(b) at `(σ₀, q)` (`ParabolicStage.claim9241_ab`) and
`parabolicStageChartEDist`, `lrsrc_stage_pointConvergesWithin`; varying offsets by
`limitRowGlueLocalTendsto`. For large `n` the stage window `≈ ρ²/(128 n²)` is shorter than
`(ρ/32)²`, so the offset is covered in `O(n²)` steps, each anchored at the previous limit. -/
def LimitRowLinkBackwardShiftSubconvergeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (a : ∀ k, (Z (φ (σ k))).M) (uq : ℕ → ℝ)
      (yinf : R.flow.SpaceTime), (∀ k, uq k ∈ Icc (-7 / 8 : ℝ) (-1 / 2)) →
      CentredLimitPointsConverge C σ uq a yinf →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      (∀ᶠ k in atTop, ENNReal.ofReal ρ ≤ curvatureRadius (Z (φ (σ k))).S (a k)
        ((Z (φ (σ k))).T + uq k)) →
    ∀ (vq : ℕ → ℝ) (b : ∀ k, (Z (φ (σ k))).M),
      (∀ k, vq k ∈ Icc (uq k - (ρ / 32) ^ 2) (uq k)) →
      (∀ k, riemannianEDistOf ((Z (φ (σ k))).S.base.metric ((Z (φ (σ k))).T + uq k))
        (a k) (b k) < ENNReal.ofReal (ρ / 32)) →
    ∀ y' : R.flow.SpaceTime, y' ∈ R.flow.regularPart → CentredLimitPointsConverge C σ uq b y' →
    ∀ σ₀ : ℝ, Tendsto (fun k => vq k - uq k) atTop (𝓝 σ₀) →
      ∃ μ' : ℕ → ℕ, StrictMono μ' ∧ ∃ yinf' : R.flow.SpaceTime,
        CentredLimitPointsConverge C (σ ∘ μ') (fun k => vq (μ' k)) (fun k => b (μ' k)) yinf'

variable (E) in
/-- **Child (17-b-ii): the row radius at a backward-shifted nearby point.** There is
`c = c(n) > 0` such that on every limit row: if `u ∈ [-7/8, -1/2]`, `0 < ρ ≤ 1`,
`r_Rm(a, T + u) ≥ ρ`, `d_{T+u}(a, b) < ρ/32` and `v ∈ [u - (ρ/32)², u]`, then
`r_Rm(b, T + v) ≥ c ρ`.

*Why true.* The times `T + v ≥ T - 7/8 - 1/1024 > T - 1` lie in the row's window
`[T - tolerance⁻¹, T] ⊆ D`, inside its interior, where the flow is a smooth Ricci flow. As
`r_Rm(a, T + u) ≥ ρ`, `|Rm| ≤ ρ⁻²` on `B_{T+u}(a, ρ) × (T+u - ρ², T+u + ρ²)`, so there
`|∂ₜ g| ≤ C(n) ρ⁻² g`. Take `r' = c ρ`, `c = e^{-C(n)/1024}/4`: a `g(T+v)`-path of length
`< r'` from `b` has `g(T+u)`-length `< ρ/4` before it can leave `B_{T+u}(a, ρ/2)` (first exit;
the time gap is `≤ ρ²/1024`), so `B_{T+v}(b, r') ⊆ B_{T+u}(a, ρ/2)`, and
`[T+v - r'², T+v + r'²] ⊆ (T+u - ρ², T+u + ρ²)`. Hence `|Rm| ≤ ρ⁻² ≤ r'⁻²` on the parabolic
ball of `(b, T + v)` of radius `r'`. For `n ≤ 21` it already follows from
`curvatureRadius_spacetime_comparison` (`31/32 > √(2(n²+1))/32`); its square-root time modulus
is too weak for large `n`. -/
def LimitRowBackwardShiftRadiusFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∃ c : ℝ, 0 < c ∧ ∀ (Y : ℝ) (Zi : LimitRow.{u} E Y)
    (a b : Zi.M) (u v ρ : ℝ), u ∈ Icc (-7 / 8 : ℝ) (-1 / 2) → 0 < ρ → ρ ≤ 1 →
    v ∈ Icc (u - (ρ / 32) ^ 2) u →
    ENNReal.ofReal ρ ≤ curvatureRadius Zi.S a (Zi.T + u) →
    riemannianEDistOf (Zi.S.base.metric (Zi.T + u)) a b < ENNReal.ofReal (ρ / 32) →
    ENNReal.ofReal (c * ρ) ≤ curvatureRadius Zi.S b (Zi.T + v)

/-! ## Child (17-b-ii), proved -/

/-- Ball capture under a metric comparison `g ≤ L² h` on a compact `g`-ball (the private
`closed_ball_capture` of `CurvatureRadiusTime.lean`, on a limit row). -/
private theorem lrbs_closed_ball_capture {Y : ℝ} {Zi : LimitRow.{u} E Y}
    (g h : SmoothRiemannianMetric 𝓘(ℝ, E) Zi.M) (x : Zi.M) {R L r : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hr : r < R / L)
    (hcompact : IsCompact (riemannianClosedBallOf g x R))
    (hmetric : ∀ y ∈ riemannianClosedBallOf g x R, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      g.inner y v v ≤ L ^ 2 * h.inner y v v) :
    riemannianClosedBallOf h x r ⊆ riemannianClosedBallOf g x R := by
  let Φ := (Diffeomorph.refl 𝓘(ℝ, E) Zi.M ∞).toPartialDiffeomorph
  have hh := Perelman.CanonicalNeighborhood.closedBall_subset_image_of_metric_lower
    g h Φ x hR hL hr hcompact (subset_univ _) (by
      intro y hy v
      change g.inner y v v ≤ L ^ 2 *
        h.inner y ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (id : Zi.M → Zi.M) y) v)
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (id : Zi.M → Zi.M) y) v)
      simpa only [mfderiv_id, ContinuousLinearMap.id_apply] using hmetric y hy v)
  change riemannianClosedBallOf h x r ⊆ id '' riemannianClosedBallOf g x R at hh
  simpa only [image_id] using hh

/-- **Multiplicative time transfer of a curvature radius at a fixed point** (the private
`time_transfer` of `CurvatureRadiusTime.lean`, on a limit row): `|Rm| ≤ r⁻²` on the parabolic
ball of `(x, t)` gives `g(t) ≤ e^{2n² r⁻² |s - t|} g(s)` on `B_t(x, R)`, so the `g(s)`-ball of
radius `ρ` lies in `B_t(x, r)`. -/
private theorem lrbs_time_transfer {Y : ℝ} (Zi : LimitRow.{u} E Y)
    {x : Zi.M} {s t r ρ : ℝ} (hs : s ∈ Zi.D.carrier) (ht : t ∈ Zi.D.carrier)
    (hr : IsCurvatureRadius Zi.S x t r) (hρ : 0 < ρ)
    (htime : ρ ^ 2 + |s - t| ≤ r ^ 2)
    (hspace : ρ * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * r⁻¹ ^ 2 * |s - t|) < r) :
    IsCurvatureRadius Zi.S x s ρ := by
  let L := Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * r⁻¹ ^ 2 * |s - t|)
  have hL : 0 < L := Real.exp_pos _
  have hL1 : 1 ≤ L := Real.one_le_exp_iff.mpr (by positivity)
  have hρr : ρ ≤ r := (le_mul_of_one_le_right hρ.le hL1).trans hspace.le
  obtain ⟨R, hρR, hRr⟩ := exists_between hspace
  have hR : 0 < R := (mul_pos hρ hL).trans hρR
  have hcar : Icc (min s t) (max s t) ⊆ Zi.D.carrier := Zi.interval.uIcc_subset hs ht
  have hregular : Ioo (min s t) (max s t) ⊆ Zi.D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hcar)).trans Zi.regular
  have hst : |s - t| ≤ r ^ 2 := (le_add_of_nonneg_left (sq_nonneg ρ)).trans htime
  have hu (z : ℝ) (hz : z ∈ Icc (min s t) (max s t)) : |z - t| ≤ r ^ 2 := by
    apply le_trans _ hst
    rcases le_total s t with h | h
    · simp only [min_eq_left h, max_eq_right h, mem_Icc] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hz.1]
    · simp only [min_eq_right h, max_eq_left h, mem_Icc] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [hz.2]
  have hmet (y : Zi.M) (hy : y ∈ riemannianClosedBallOf (Zi.S.base.metric t) x R)
      (v : TangentSpace 𝓘(ℝ, E) y) :
      (Zi.S.base.metric t).inner y v v ≤ L ^ 2 * (Zi.S.base.metric s).inner y v v := by
    have hball : riemannianEDistOf (Zi.S.base.metric t) x y < ENNReal.ofReal r :=
      hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr.1).mpr hRr)
    have hb (z : ℝ) (hz : z ∈ Icc (min s t) (max s t)) :
        Tensor0SBundle.normSq0S (Zi.S.base.metric z) y 4 (Zi.S.base.rm04 z y) ≤
          (r⁻¹ ^ 2) ^ 2 := by
      have h := hr.2 z (hcar hz) (hu z hz) y hball
      have he := Real.sq_sqrt
        (Tensor0SBundle.normSq0S_nonneg (Zi.S.base.metric z) y 4 (Zi.S.base.rm04 z y))
      nlinarith only [h, he, Real.sqrt_nonneg
        (Tensor0SBundle.normSq0S (Zi.S.base.metric z) y 4 (Zi.S.base.rm04 z y)),
        sq_nonneg (r⁻¹)]
    have hm := (metric_inner_exp_bounds_of_curvature_bound Zi.S Zi.isSolutionOn hcar hregular
      y hb ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩ v).2
    rw [Real.sqrt_sq (sq_nonneg (r⁻¹)), abs_sub_comm t s] at hm
    have he : Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * (r⁻¹) ^ 2 * |s - t|) = L ^ 2 := by
      dsimp only [L]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rwa [he] at hm
  have hballs := lrbs_closed_ball_capture (Zi.S.base.metric t) (Zi.S.base.metric s) x
    hR hL ((lt_div_iff₀ hL).mpr hρR)
    (Geometry.Metric.isClosed_riemannianClosedBallOf (Zi.S.base.metric t) x R).isCompact hmet
  refine ⟨hρ, ?_⟩
  intro z hz hzs y hy
  have hyt := hballs (show y ∈ riemannianClosedBallOf (Zi.S.base.metric s) x ρ from hy.le)
  have hyt' : riemannianEDistOf (Zi.S.base.metric t) x y < ENNReal.ofReal r :=
    hyt.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr.1).mpr hRr)
  have hzt : |z - t| ≤ r ^ 2 := (abs_sub_le z s t).trans
    ((add_le_add hzs le_rfl).trans htime)
  exact (hr.2 z hz hzt y hyt').trans
    ((sq_le_sq₀ (inv_nonneg.mpr hr.1.le) (inv_nonneg.mpr hρ.le)).mpr (inv_anti₀ hρ hρr))

/-- **Child (17-b-ii), proved**, with `c = e^{-n²/64}/8`: `r_Rm(b, T + u) ≥ ρ/2`
(`LimitRow.curvatureRadius_half_of_edist_lt`), so `ρ/4` is a curvature radius at `(b, T + u)`,
and `lrbs_time_transfer` over the gap `u - v ≤ (ρ/32)² = (ρ/4)²/64`. -/
theorem limitRowBackwardShiftRadiusFloor : LimitRowBackwardShiftRadiusFloorStatement.{u} E := by
  intro _
  refine ⟨Real.exp (-((Module.finrank ℝ E : ℝ) ^ 2 / 64)) / 8, by positivity, ?_⟩
  intro Y Zi a b u v ρ hu hρ hρ1 hv ha hab
  set n2 : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 with hn2
  have hn2 : 0 ≤ n2 := sq_nonneg _
  have hbhalf := Zi.curvatureRadius_half_of_edist_lt hρ ha
    (hab.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  have hr4 : IsCurvatureRadius Zi.S b (Zi.T + u) (ρ / 4) :=
    isCurvatureRadius_of_lt Zi.S (by positivity)
      (((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)).trans_le hbhalf)
  -- the times lie in the row window
  have htol := Zi.tolerance_mem
  have hinv : 1 ≤ Zi.tolerance⁻¹ := (one_le_inv₀ htol.1).2 htol.2.le
  have hsq : (ρ / 32) ^ 2 ≤ 1 / 1024 := by nlinarith
  have hmem : ∀ w : ℝ, w ∈ Icc (-(1 : ℝ)) 0 → Zi.T + w ∈ Zi.D.carrier := fun w hw =>
    Zi.window ⟨by rw [splittingStart]; nlinarith [hw.1], by linarith [hw.2]⟩
  have hvu : |Zi.T + v - (Zi.T + u)| = u - v := by
    rw [show Zi.T + v - (Zi.T + u) = -(u - v) by ring, abs_neg,
      abs_of_nonneg (by linarith [hv.2])]
  have hgap : u - v ≤ (ρ / 32) ^ 2 := by linarith [hv.1]
  have hexp : n2 * (ρ / 4)⁻¹ ^ 2 * (u - v) ≤ n2 / 64 := by
    have h1 : (ρ / 4)⁻¹ ^ 2 * (u - v) ≤ 1 / 64 := by
      rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
      nlinarith
    calc n2 * (ρ / 4)⁻¹ ^ 2 * (u - v) = n2 * ((ρ / 4)⁻¹ ^ 2 * (u - v)) := by ring
      _ ≤ n2 * (1 / 64) := mul_le_mul_of_nonneg_left h1 hn2
      _ = n2 / 64 := by ring
  have hc8 : Real.exp (-(n2 / 64)) / 8 ≤ 1 / 8 := by
    have := Real.exp_le_one_iff.2 (show -(n2 / 64) ≤ 0 by linarith)
    linarith
  have hcpos : 0 < Real.exp (-(n2 / 64)) / 8 := by positivity
  refine (lrbs_time_transfer Zi (hmem v ⟨by linarith [hv.1, hu.1], by linarith [hv.2, hu.2]⟩)
    (hmem u ⟨by linarith [hu.1], by linarith [hu.2]⟩) hr4 (by positivity) ?_ ?_).le_radius
  · rw [hvu]
    have : (Real.exp (-(n2 / 64)) / 8 * ρ) ^ 2 ≤ (ρ / 8) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    nlinarith
  · rw [hvu]
    calc Real.exp (-(n2 / 64)) / 8 * ρ * Real.exp (n2 * (ρ / 4)⁻¹ ^ 2 * (u - v))
        ≤ Real.exp (-(n2 / 64)) / 8 * ρ * Real.exp (n2 / 64) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (by positivity)
      _ = ρ / 8 := by
          rw [mul_comm (Real.exp (-(n2 / 64)) / 8) ρ, mul_assoc, div_mul_eq_mul_div,
            ← Real.exp_add, neg_add_cancel, Real.exp_zero]
          ring
      _ < ρ / 4 := by linarith

/-! ## (17-b) over the children -/

/-- **(17-b) over (17-b-i) and (17-b-ii)** (see the module docstring). -/
theorem limitRowLinkBackwardShift_of_children
    (hi : LimitRowLinkBackwardShiftSubconvergeStatement.{u} E)
    (hii : LimitRowBackwardShiftRadiusFloorStatement.{u} E) :
    LimitRowLinkBackwardShiftStatement.{u} E := by
  intro _ Y Z htol φ R C hlim σ hσ a uq yinf hu hconv ρ hρ hρ1 hfl vq b hv hd y' hy' hc'
    σ₀ hσ₀
  obtain ⟨c, hc0, hfloor⟩ := hii
  obtain ⟨μ', hμ', yinf', hcv⟩ :=
    hi Y Z htol φ R C hlim σ hσ a uq yinf hu hconv ρ hρ hρ1 hfl vq b hv hd y' hy' hc' σ₀ hσ₀
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hμ'.tendsto_atTop.eventually hfl)
  have hshift : StrictMono fun k : ℕ => k + N := fun _ _ h => Nat.add_lt_add_right h N
  set ν : ℕ → ℕ := fun k => μ' (k + N) with hν
  have hνm : StrictMono ν := hμ'.comp hshift
  have hc : CentredLimitPointsConverge C (σ ∘ ν) (fun k => vq (ν k)) (fun k => b (ν k))
      yinf' :=
    hcv.comp hshift
  have htime : (yinf'.time : ℝ) ≤ -1 / 2 := by
    obtain ⟨xs, hxs, hpc⟩ := hc
    have ht : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (yinf'.time : ℝ)) := hpc.1
    refine le_of_tendsto' ht fun n => ?_
    rw [(hxs n).1]
    exact (hv (ν n)).2.trans (hu (ν n)).2
  refine ⟨ν, hνm, yinf', limitRowRadiusFloorLimitRegular Y Z htol φ R C hlim (c * ρ)
    (by positivity) (σ ∘ ν) (hσ.comp hνm) (fun k => vq (ν k)) (fun k => b (ν k))
    (fun k => ?_) yinf' (by linarith) hc, hc⟩
  exact hfloor Y (Z (φ (σ (ν k)))) (a (ν k)) (b (ν k)) (uq (ν k)) (vq (ν k)) ρ (hu (ν k)) hρ
    hρ1 (hv (ν k)) (hN (k + N) (Nat.le_add_left N k)) (hd (ν k))

/-! ## (17-L) and leaf 17 over the children -/

/-- **(17-L) over (17-b-i) and (17-b-ii)**: (17-a) is `limitRowLinkSameTimeCapture` (J157). -/
theorem limitRowLinkStepCapture_of_shiftChildren
    (hi : LimitRowLinkBackwardShiftSubconvergeStatement.{u} E)
    (hii : LimitRowBackwardShiftRadiusFloorStatement.{u} E) :
    LimitRowLinkStepCaptureStatement.{u} E :=
  limitRowLinkStepCapture_of_children limitRowLinkSameTimeCapture
    (limitRowLinkBackwardShift_of_children hi hii)

/-- **(17-Gen) over (17-b-i) and (17-b-ii)**, every `n`. -/
theorem centredLimitWindowLinkStepCaptureGen_of_shiftChildren
    (hi : LimitRowLinkBackwardShiftSubconvergeStatement.{u} E)
    (hii : LimitRowBackwardShiftRadiusFloorStatement.{u} E) (n : ℕ) :
    CentredLimitWindowLinkStepCaptureStatementGen.{u} E n :=
  centredLimitWindowLinkStepCaptureGen_of_limitRow
    (limitRowLinkStepCapture_of_shiftChildren hi hii) n

/-- **S1 leaf 17 (`n = 4`) over (17-b-i) and (17-b-ii).** -/
theorem centredLimitWindowLinkStepCapture_of_shiftChildren
    (hi : LimitRowLinkBackwardShiftSubconvergeStatement.{u} E)
    (hii : LimitRowBackwardShiftRadiusFloorStatement.{u} E) :
    CentredLimitWindowLinkStepCaptureStatement.{u} E :=
  centredLimitWindowLinkStepCapture_of_limitRow (limitRowLinkStepCapture_of_shiftChildren hi hii)

/-! ## Over (17-b-i) alone -/

/-- **(17-b) over (17-b-i) alone**: (17-b-ii) is `limitRowBackwardShiftRadiusFloor`. -/
theorem limitRowLinkBackwardShift_of_subconverge
    (hi : LimitRowLinkBackwardShiftSubconvergeStatement.{u} E) :
    LimitRowLinkBackwardShiftStatement.{u} E :=
  limitRowLinkBackwardShift_of_children hi limitRowBackwardShiftRadiusFloor

/-- **(17-L) over (17-b-i) alone.** -/
theorem limitRowLinkStepCapture_of_shiftSubconverge
    (hi : LimitRowLinkBackwardShiftSubconvergeStatement.{u} E) :
    LimitRowLinkStepCaptureStatement.{u} E :=
  limitRowLinkStepCapture_of_shiftChildren hi limitRowBackwardShiftRadiusFloor

/-- **(17-Gen) over (17-b-i) alone**, every `n`. -/
theorem centredLimitWindowLinkStepCaptureGen_of_shiftSubconverge
    (hi : LimitRowLinkBackwardShiftSubconvergeStatement.{u} E) (n : ℕ) :
    CentredLimitWindowLinkStepCaptureStatementGen.{u} E n :=
  centredLimitWindowLinkStepCaptureGen_of_shiftChildren hi limitRowBackwardShiftRadiusFloor n

/-- **S1 leaf 17 (`n = 4`) over (17-b-i) alone.** -/
theorem centredLimitWindowLinkStepCapture_of_shiftSubconverge
    (hi : LimitRowLinkBackwardShiftSubconvergeStatement.{u} E) :
    CentredLimitWindowLinkStepCaptureStatement.{u} E :=
  centredLimitWindowLinkStepCapture_of_shiftChildren hi limitRowBackwardShiftRadiusFloor

end RicciFlow.Bamler.Structure

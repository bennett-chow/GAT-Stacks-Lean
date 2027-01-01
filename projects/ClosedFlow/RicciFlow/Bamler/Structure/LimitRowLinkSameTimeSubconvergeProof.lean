/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowLinkSameTimeCaptureProof
import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
import DifferentialGeometry.Geometry.Metric.Path.Variation

/-! # (17-a-i) same-time subconvergence, over one capture step

Bamler II, arXiv:2008.09298v2, Theorem 9.24 (`Thm_conv_parab_nbhd`, l.6202; Claim 9.24.1,
l.6232–6275); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131. Target:
`LimitRowLinkSameTimeSubconvergeStatement E` (`LimitRowLinkSameTimeCaptureProof.lean`, J118).

The stage of Theorem 9.24 at an anchor with `r_Rm ≥ ρ` reaches targets only within a distance
`≈ ρ/(8n)` (`selbr_window_rows_thm924` needs `n ρ' ≤ e < ρ`), below `ρ/32` once `n ≥ 4`. The
targets within `ρ/32` are therefore reached by a midpoint chain:

* (17-a-i-S) `LimitRowLinkSameTimeStepStatement` (open child): the binders of (17-a-i) with the
  targets within `ρ/(64n)` of the anchors (one stage capture);
* `LimitRow.exists_half_point` (proved): approximate midpoints of `g(t)` on a limit row (no
  connectedness: the extended length metric `inducedEMetricSpace`, a path of variation `< R`
  and the intermediate value theorem for `t ↦ (d(x, c t), d(y, c t))`);
* `limitRowLinkSameTimeSubconverge_of_step` (proved): `r_Rm ≥ ρ/2` on `B(aₖ, ρ/32)`
  (`LimitRow.curvatureRadius_half_of_edist_lt`); induction on `m`: targets within
  `R ≤ 2ᵐ ρ/(128 n)` of anchors with `r_Rm ≥ ρ/2` on `B(aₖ, R)` subconverge (split at a
  midpoint; the first half from the anchors, the second from the midpoints' limit); `m = n + 2`
  as `n ≤ 2ⁿ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Manifold.Coarea
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

variable (E) in
/-- **Child (17-a-i-S): one same-time capture step** (Bamler II, arXiv:2008.09298v2, Theorem 9.24
l.6202 and the stage capture in the proof of Claim 9.24.1, l.6232–6275). The binders of (17-a-i)
(`LimitRowLinkSameTimeSubconvergeStatement`), with the targets within `ρ/(64n)` of the anchors,
`n = dim E`. Then a subsequence of the targets `(bₖ, uₖ)` converges within `C`.

*Why true.* It is (17-a-i) at a smaller distance (`ρ/(64n) ≤ ρ/32`). Route: Theorem 9.24 at the
anchors (`selbr_window_rows_thm924` at `ρ' = ρ/(2n)`, `e = ρ/2`; `thm924`) gives a stage on
`P°(yinf; ρ'/2, …)` with capture radius `3ρ'/8`; the stage capture (`parabolicStageBallCapture`
at `ρ'' = ρ'/4 = ρ/(8n) > ρ/(64n)`) writes the targets as stage points `ψₖ(qₖ)` in a compact
ball; along a subsequence `qₖ → q` and `(bₖ, uₖ) → χ(0, q)` (Claim 9.24.1(b),
`parabolicStageChartEDist`, `lrsrc_stage_pointConvergesWithin`), as in
`limitRowRegularScaleWindowStageRowCaptureNbhd'_of_children` with no time shift. -/
def LimitRowLinkSameTimeStepStatement : Prop :=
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
    ∀ b : ∀ k, (Z (φ (σ k))).M,
      (∀ k, riemannianEDistOf ((Z (φ (σ k))).S.base.metric ((Z (φ (σ k))).T + uq k))
        (a k) (b k) < ENNReal.ofReal (ρ / (64 * (Module.finrank ℝ E : ℝ)))) →
      ∃ μ' : ℕ → ℕ, StrictMono μ' ∧ ∃ y' : R.flow.SpaceTime,
        CentredLimitPointsConverge C (σ ∘ μ') (fun k => uq (μ' k)) (fun k => b (μ' k)) y'

/-! ## Approximate midpoints on a limit row -/

/-- The two distances to a point of a curve add up to at most its variation. -/
private theorem lrst_edist_add_edist_le_eVariationOn {X : Type*} [PseudoEMetricSpace X]
    (c : unitInterval → X) (t : unitInterval) :
    edist (c 0) (c t) + edist (c t) (c 1) ≤ eVariationOn c univ := by
  have hleft := eVariationOn.edist_le c (s := Icc (0 : unitInterval) t)
    (show (0 : unitInterval) ∈ Icc 0 t from ⟨le_rfl, unitInterval.nonneg'⟩)
    (show t ∈ Icc 0 t from ⟨unitInterval.nonneg', le_rfl⟩)
  have hright := eVariationOn.edist_le c (s := Icc t (1 : unitInterval))
    (show t ∈ Icc t 1 from ⟨le_rfl, unitInterval.le_one'⟩)
    (show (1 : unitInterval) ∈ Icc t 1 from ⟨unitInterval.le_one', le_rfl⟩)
  have hsum := eVariationOn.Icc_add_Icc c (s := univ) (unitInterval.nonneg')
    (unitInterval.le_one') (mem_univ t)
  have hall : Icc (0 : unitInterval) 1 = univ := by
    ext s
    simp only [mem_Icc, mem_univ, iff_true]
    exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩
  simp only [univ_inter, hall] at hsum
  exact (add_le_add hleft hright).trans_eq hsum

open Bundle in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Approximate midpoints on a limit row.** If `d_t(x, y) < R`, some point is within `R/2` of
both. No connectedness is needed: with the extended length metric of `g(t)`, a path from `x` to
`y` of variation `< R` (`exists_path_eVariationOn_lt_of_riemannianEDist_lt`) has a point `m`
equidistant from `x` and `y` (intermediate value theorem), and `2 d(x, m) < R`. -/
theorem LimitRow.exists_half_point {Y : ℝ} (Zi : LimitRow.{u} E Y) (t : ℝ) (x y : Zi.M)
    {Rr : ℝ} (hxy : riemannianEDistOf (Zi.S.base.metric t) x y < ENNReal.ofReal Rr) :
    ∃ m : Zi.M, riemannianEDistOf (Zi.S.base.metric t) x m < ENNReal.ofReal (Rr / 2) ∧
      riemannianEDistOf (Zi.S.base.metric t) m y < ENNReal.ofReal (Rr / 2) := by
  have hRr : 0 < Rr := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hxy)
  set g := Zi.S.base.metric t with hg
  let _ := inducedEMetricSpace g
  let _ : RiemannianBundle (fun q : Zi.M => TangentSpace 𝓘(ℝ, E) q) :=
    ⟨g.toRiemannianMetric⟩
  have : IsRiemannianManifold 𝓘(ℝ, E) Zi.M := inducedEMetricSpace_isRiemannianManifold g
  have hed : ∀ p q : Zi.M, riemannianEDistOf g p q = edist p q := fun _ _ => rfl
  have hR : riemannianEDist 𝓘(ℝ, E) x y < ENNReal.ofReal Rr := by
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E)) x y, ← hed]
    exact hxy
  obtain ⟨c, hc⟩ := Manifold.exists_path_eVariationOn_lt_of_riemannianEDist_lt hR
  obtain ⟨s, hs⟩ := intermediate_value_univ₂ (a := (0 : unitInterval)) (b := (1 : unitInterval))
    (f := fun s => edist x (c s)) (g := fun s => edist y (c s))
    (continuous_const.edist c.continuous) (continuous_const.edist c.continuous)
    (by simp) (by simp)
  have hsum := (lrst_edist_add_edist_le_eVariationOn (⇑c) s).trans_lt hc
  rw [c.source, c.target] at hsum
  have hs' : edist (c s) y = edist x (c s) := by rw [edist_comm]; exact hs.symm
  rw [hs'] at hsum
  have hhalf : edist x (c s) < ENNReal.ofReal (Rr / 2) := by
    by_contra hcon
    have h2 := add_le_add (not_lt.1 hcon) (not_lt.1 hcon)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at h2
    exact absurd hsum (not_lt.2 h2)
  refine ⟨c s, ?_, ?_⟩
  · rw [hed]
    exact hhalf
  · rw [hed, hs']
    exact hhalf

/-! ## (17-a-i) over the step -/

/-- **(17-a-i) over (17-a-i-S)** (see the module docstring). -/
theorem limitRowLinkSameTimeSubconverge_of_step
    (hstep : LimitRowLinkSameTimeStepStatement.{u} E) :
    LimitRowLinkSameTimeSubconvergeStatement.{u} E := by
  intro _ Y Z htol φ R C hlim σ hσ a uq yinf hu hconv ρ hρ hρ1 hfl b hd
  obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁ : ℝ, ρ₁ = ρ / 2 := ⟨_, rfl⟩
  have hρ₁0 : 0 < ρ₁ := by rw [hρ₁]; positivity
  have hρ₁1 : ρ₁ ≤ 1 := by rw [hρ₁]; linarith
  have hn : (0 : ℝ) < (Module.finrank ℝ E : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ρ₁ / (64 * (Module.finrank ℝ E : ℝ)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hstep' := hstep Y Z htol φ R C hlim
  -- the spatial chain: targets within `R ≤ 2ᵐ c` of the anchor, by midpoints
  have hsp : ∀ m : ℕ, ∀ σ' : ℕ → ℕ, StrictMono σ' → ∀ (a : ∀ k, (Z (φ (σ' k))).M)
      (uq : ℕ → ℝ) (y0 : R.flow.SpaceTime), (∀ k, uq k ∈ Icc (-7 / 8 : ℝ) (-1 / 2)) →
      CentredLimitPointsConverge C σ' uq a y0 → ∀ Rr : ℝ, Rr ≤ 2 ^ m * c →
      (∀ᶠ k in atTop, ∀ w' ∈ riemannianBallOf ((Z (φ (σ' k))).S.base.metric
          ((Z (φ (σ' k))).T + uq k)) (a k) Rr,
        ENNReal.ofReal ρ₁ ≤ curvatureRadius (Z (φ (σ' k))).S w' ((Z (φ (σ' k))).T + uq k)) →
      ∀ b : ∀ k, (Z (φ (σ' k))).M,
      (∀ k, riemannianEDistOf ((Z (φ (σ' k))).S.base.metric ((Z (φ (σ' k))).T + uq k))
        (a k) (b k) < ENNReal.ofReal Rr) →
      ∃ μ' : ℕ → ℕ, StrictMono μ' ∧ ∃ y' : R.flow.SpaceTime,
        CentredLimitPointsConverge C (σ' ∘ μ') (fun k => uq (μ' k)) (fun k => b (μ' k)) y' := by
    intro m
    induction m with
    | zero =>
      intro σ' hσ' a uq y0 hu hc' Rr hRr hfl' b hb
      have hRr0 : 0 < Rr := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le (hb 0))
      have hRr' : Rr ≤ ρ₁ / (64 * (Module.finrank ℝ E : ℝ)) := by
        rw [pow_zero, one_mul, hc] at hRr
        exact hRr
      refine hstep' σ' hσ' a uq y0 hu hc' ρ₁ hρ₁0 hρ₁1 ?_ b
        fun k => (hb k).trans_le (ENNReal.ofReal_le_ofReal hRr')
      filter_upwards [hfl'] with k hk
      refine hk (a k) ?_
      change riemannianEDistOf _ (a k) (a k) < _
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.2 hRr0
    | succ m ih =>
      intro σ' hσ' a uq y0 hu hc' Rr hRr hfl' b hb
      choose mid hmid1 hmid2 using fun k => LimitRow.exists_half_point (Z (φ (σ' k)))
        ((Z (φ (σ' k))).T + uq k) (a k) (b k) (hb k)
      have hR2 : Rr / 2 ≤ 2 ^ m * c := by
        rw [pow_succ] at hRr
        linarith
      have hfl₀ : ∀ᶠ k in atTop, ∀ w' ∈ riemannianBallOf ((Z (φ (σ' k))).S.base.metric
          ((Z (φ (σ' k))).T + uq k)) (a k) (Rr / 2),
          ENNReal.ofReal ρ₁ ≤ curvatureRadius (Z (φ (σ' k))).S w'
            ((Z (φ (σ' k))).T + uq k) := by
        filter_upwards [hfl'] with k hk w' hw'
        have hRr0 : 0 < Rr := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le (hb 0))
        exact hk w' (riemannianBallOf_mono (r := Rr / 2) _ _ (by linarith) hw')
      obtain ⟨μ₁, hμ₁, y₁, hc₁⟩ := ih σ' hσ' a uq y0 hu hc' (Rr / 2) hR2 hfl₀ mid hmid1
      have hfl₁ : ∀ᶠ k in atTop, ∀ w' ∈ riemannianBallOf ((Z (φ (σ' (μ₁ k)))).S.base.metric
          ((Z (φ (σ' (μ₁ k)))).T + uq (μ₁ k))) (mid (μ₁ k)) (Rr / 2),
          ENNReal.ofReal ρ₁ ≤ curvatureRadius (Z (φ (σ' (μ₁ k)))).S w'
            ((Z (φ (σ' (μ₁ k)))).T + uq (μ₁ k)) := by
        filter_upwards [hμ₁.tendsto_atTop.eventually hfl'] with k hk w' hw'
        have hRr0 : 0 < Rr := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le (hb 0))
        refine hk w' ?_
        change riemannianEDistOf _ _ _ < _
        calc _ ≤ _ := riemannianEDistOf_triangle _ _ (mid (μ₁ k)) _
          _ < ENNReal.ofReal (Rr / 2) + ENNReal.ofReal (Rr / 2) :=
              ENNReal.add_lt_add (hmid1 _) hw'
          _ = ENNReal.ofReal Rr := by
              rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
              ring_nf
      obtain ⟨μ₂, hμ₂, y₂, hc₂⟩ := ih (σ' ∘ μ₁) (hσ'.comp hμ₁) (fun k => mid (μ₁ k))
        (fun k => uq (μ₁ k)) y₁ (fun k => hu (μ₁ k)) hc₁ (Rr / 2) hR2 hfl₁ (fun k => b (μ₁ k))
        fun k => hmid2 (μ₁ k)
      exact ⟨μ₁ ∘ μ₂, hμ₁.comp hμ₂, y₂, hc₂⟩
  -- the floor `ρ/2` on `B(aₖ, ρ/32)`, and `ρ/32 ≤ 2ⁿ⁺² c` as `n ≤ 2ⁿ`
  have hfl' : ∀ᶠ k in atTop, ∀ w' ∈ riemannianBallOf ((Z (φ (σ k))).S.base.metric
      ((Z (φ (σ k))).T + uq k)) (a k) (ρ / 32),
      ENNReal.ofReal ρ₁ ≤ curvatureRadius (Z (φ (σ k))).S w' ((Z (φ (σ k))).T + uq k) := by
    filter_upwards [hfl] with k hk w' hw'
    have hw'' : riemannianEDistOf ((Z (φ (σ k))).S.base.metric ((Z (φ (σ k))).T + uq k))
        (a k) w' < ENNReal.ofReal (ρ / 32) := hw'
    rw [hρ₁]
    exact (Z (φ (σ k))).curvatureRadius_half_of_edist_lt hρ hk
      (hw''.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  have h2n : (Module.finrank ℝ E : ℝ) ≤ 2 ^ Module.finrank ℝ E := by
    exact_mod_cast (Module.finrank ℝ E).lt_two_pow_self.le
  have hle : ρ / 32 ≤ 2 ^ (Module.finrank ℝ E + 2) * c := by
    have heq : 2 ^ (Module.finrank ℝ E + 2) * c =
        ρ / 32 * (2 ^ Module.finrank ℝ E / (Module.finrank ℝ E : ℝ)) := by
      rw [hc, hρ₁]
      field_simp
      ring
    rw [heq]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div hn).2 h2n)
  exact hsp _ σ hσ a uq yinf hu hconv (ρ / 32) hle hfl' b hd

/-- **(17-a) over (17-a-i-S)**: `limitRowLinkSameTimeCapture_of_subconverge` and
`limitRowLinkSameTimeSubconverge_of_step`. -/
theorem limitRowLinkSameTimeCapture_of_step
    (hstep : LimitRowLinkSameTimeStepStatement.{u} E) :
    LimitRowLinkSameTimeCaptureStatement.{u} E :=
  limitRowLinkSameTimeCapture_of_subconverge (limitRowLinkSameTimeSubconverge_of_step hstep)

end RicciFlow.Bamler.Structure

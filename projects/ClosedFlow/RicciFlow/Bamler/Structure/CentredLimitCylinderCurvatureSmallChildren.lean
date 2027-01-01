/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitBallCaptureChildren
import RicciFlow.Bamler.Structure.LimitRowWorldlineTransportChildren

/-! # Child 9a of the past flat-limit core, split at the glued maps

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7143–7146; Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
journal 9.21: (a) `C^∞` convergence on `ℛ`, (b) `ψ_k^* ∂_t → ∂_t`, (c) convergence within `C` of
regular points).

`centredLimitCylinderCurvatureSmall_of_children` proves the frozen
`CentredLimitCylinderCurvatureSmallStatement` (child 9a, `CentredLimitBallCaptureChildren.lean`)
from two generic children about **one** family of glued maps `ψ_k` along the whole sequence
(`LimitRowSpacetimeMapsAlong''`, obtained once in the assembly and passed to both children):

* `LimitRowCylinderImageCaptureStatement` (9a-1: centre, ball capture, nearly static image
  worldlines): the static row cylinder `B_{g(T + t₀)}(xₙ, R) × [t₁, t₂]` is eventually covered by
  `ψ` of one compact set `L` of chart points of `c` at times in `[t₁, t₂]`;
* `LimitRowFlatImageCurvatureSmallStatement` (9a-2): if `c` is flat at the times `[t₁, t₂]`, then
  `|Rm|` of the rows at `ψ_k` of a compact set of such chart points in `ℛ*` tends to `0`.

The assembly reuses, from Lane A's `limitRowWorldlineTransport_of_children`
(`LimitRowWorldlineTransportChildren.lean`), the window `Setting`
(`IsLimitRowSlabLimit.exists_setting_restrict`), the glued maps along the whole sequence
(`limitRowSpacetimeWholeSequence'` over `limitRowSpacetimeGlueAlongTendsto_of_core`) and
`ℛ → ℛ*` on chart points at interior times (`mem_limitRowStar_of_regularStar` with
`limitRowRegularStar`).

No `CentredPastRadiusFloor`, `WindowCurvatureBound`, `Enlarged*`, `CurvatureDecay`, `hCharts`,
`Unif`, Nash-transfer or `ℛ = ℛ*` input is a binder of any statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child 9a-1: the static row cylinder is covered by the glued maps** (Bamler II Theorem
9.31 (a)–(c)). In the window setting, for glued maps `ψ = D.map` along the whole sequence tied to
`C`, a regular chart `c`, times `t₀ ∈ [t₁, t₂]` with `[t₁, t₂]` interior to the chart times and the
chart points at those times in `ℛ*`, closed `g_c(t₀)`-balls compact, and row points `xₙ` of
`Z (φ (κ n))` converging within `C` at time `t₀` to `c(q, t₀)`: for every `R` there is a compact
set `L` of chart points of `c` at times in `[t₁, t₂]` such that eventually every point `y` of the
`g(T + t₀)`-ball `B(xₙ, R)` is, at every time `s ∈ [t₁, t₂]`, `ψ_{κ n}` of a point of `L` at time
`s` (the rows are static: `y` is the same point of `M` at every time).

*Why true (route).* Let `K₀ = B̄_{g_c(t₀)}(q, R + 1)` (compact by the completeness binder); by
continuity of `g_c` on the compact `[t₁, t₂] × K₀`, a uniform `g_c(s)`-neighbourhood of `K₀` lies in
`K = B̄_{g_c(t₀)}(q, R + 2)`; put `L = c(K × [t₁, t₂])`, compact, inside `ℛ*` by the binder.
(i) *Centre:* `xₙ` is eventually arbitrarily close to `ψ_{κ n}(c(q, t₀))` in `g(T + t₀)`
(`limitRowConvergeImageClose`, proved by Lane A). (ii) *Capture at `t₀`:* by `slice_metric` at
order `0`, `g_c(t₀) ≤ 2 ψ^* g(T + t₀)` on `K`, so `B(ψ(c(q, t₀)), R + 1/2) ⊆ ψ(c(K₀, t₀))`
(`ball_subset_image_of_metric_lower_on_opens`, as in `LimitRow.windowRegularChart_ball_capture`).
(iii) *Nearly static image worldlines:* by `time_vector` and `joint_metric` on `L`,
`sup_{q' ∈ K₀, s ∈ [t₁, t₂]} d_{g(T + s)}(ψ(c(q', s)), ψ(c(q', t₀))) → 0` (the static point
`ψ(c(q', t₀))` against the image worldline; the distortion estimate of Lane A's
`LimitRowImageWorldlineCloseStatement`, uniform in `q' ∈ K₀`, here forward and backward from
`t₀`). (iv) *Capture at `s`:* as in (ii) at time `s`, a small `g(T + s)`-ball about
`ψ(c(q', s))` lies in `ψ(c(K, s))`. Size: 300–400; if over, split at the same binders into
(i)+(ii) and (iii)+(iv).

*Refute verdict (adversarial).* Not vacuous (static flat rows, `ψ` the identity coordinates).
Quantifiers: `L` depends on `R` only, before `n`; one `D` for all `s`. Junk values: `D.map` is
total, but `L ⊆ U_k` eventually (`exhausts`), so only genuine images are read; the binder
`shiftStart ≤ t₁` makes every row time `T + s` lie in the row slab; `[t₁, t₂]` is interior, so no
closed-end survival is claimed. No staticity of the limit is assumed: the image worldline is
compared with the static row point, and the limit metric may vary in time. -/
def LimitRowCylinderImageCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMapsAlong'' Z φ R C M a hI hIn hcompat id)
        (c : R.flow.RegularChart) (t₀ t₁ t₂ : ℝ) (ht₀ : t₀ ∈ c.times),
        t₀ ∈ Icc t₁ t₂ → Icc t₁ t₂ ⊆ interior c.times →
        (∀ (q' : c.Carrier) (s : ℝ) (hs : s ∈ c.times), s ∈ Icc t₁ t₂ →
          c.toSpaceTime (q', ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat) →
        (∀ (q' : c.Carrier) (r : ℝ),
          IsCompact (closure (riemannianBallOf (c.metric t₀) q' r))) →
        ∀ (q : c.Carrier) (κ : ℕ → ℕ), StrictMono κ → ∀ x : ∀ n, (Z (φ (κ n))).M,
        (∀ n, (Z (φ (κ n))).shiftStart ≤ t₁) →
        CentredLimitPointsConverge C κ (fun _ => t₀) x (c.toSpaceTime (q, ⟨t₀, ht₀⟩)) →
        ∀ Rb : ℝ, ∃ L : Set R.flow.SpaceTime, IsCompact L ∧
          (∀ y ∈ L, ∃ (q' : c.Carrier) (s : ℝ) (hs : s ∈ c.times), s ∈ Icc t₁ t₂ ∧
            y = c.toSpaceTime (q', ⟨s, hs⟩)) ∧
          ∀ᶠ n in atTop, ∀ y : (Z (φ (κ n))).M,
            riemannianEDistOf ((Z (φ (κ n))).S.base.metric ((Z (φ (κ n))).T + t₀)) (x n) y <
              ENNReal.ofReal Rb →
            ∀ s ∈ Icc t₁ t₂, ∃ y' ∈ L, (y'.time : ℝ) = s ∧ D.map (κ n) y' = y

variable (E) in
/-- **Child 9a-2: `|Rm ∘ ψ| → 0` on compacta of a flat part of `ℛ*`** (Bamler II Theorem 9.31(a)
at order `2`). In the window setting, for glued maps `ψ = D.map` along the whole sequence, a
regular chart `c` flat at the times `[t₁, t₂]` (interior to its times), and a compact `L ⊆ ℛ*` of
chart points of `c` at those times: for every `η > 0`, eventually
`|Rm_{g_k(T_k + t(y))}|(ψ_k y) ≤ η` for all `y ∈ L`.

*Why true (route).* As `LimitRowGlueMapsCore.exists_eventually_normSq_rm04_le_chart`
(`LimitRowGlueFloorsCurvature.lean`), with the bound replaced by smallness: cover `L` by finitely
many chart-coordinate compacta (`exists_nhds_chartCoords`); there the row two-jets of the Gram
matrices converge to the limit two-jets (`joint_metric`), the limit two-jets are nondegenerate
with `rmNormJet = |Rm_{g_c}|² = 0` (flatness binder, `normSq_rm04_eq_rmNormJet_of_det`), so by
uniform continuity of `rmNormJet` near the compact set of limit jets (`exists_rmNormJet_close`)
eventually `rmNormJet ≤ η²` for the row jets, which is `|Rm_{g_k}|²(ψ_k ·)`. `dim c = dim E` by
`limitRowStarDim`. Size: 200–350.

*Refute verdict (adversarial).* Not vacuous (flat rows). Junk values: `L ⊆ ℛ*` lies in the
window `(a, 0)`, so `T_k + t(y)` is in the row slab and `L ⊆ U_k` eventually; only `|Rm|` of the
genuine row metric at genuine images is read. Flatness is assumed only in the chart `c` and only
at the times of `L`; curvature is chart-independent, so no chart change is needed. Quantifiers:
`η` before `k`; no subsequence. -/
def LimitRowFlatImageCurvatureSmallStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)
        (c : R.flow.RegularChart) (t₁ t₂ : ℝ), Icc t₁ t₂ ⊆ interior c.times →
        (∀ s ∈ Icc t₁ t₂, ∀ q', metricRm04At (c.metric s) q' = 0) →
        ∀ L : Set R.flow.SpaceTime, IsCompact L →
        L ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
        (∀ y ∈ L, ∃ (q' : c.Carrier) (s : ℝ) (hs : s ∈ c.times), s ∈ Icc t₁ t₂ ∧
          y = c.toSpaceTime (q', ⟨s, hs⟩)) →
        ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ y ∈ L,
          Real.sqrt (normSq0S ((Z (φ k)).S.base.metric ((Z (φ k)).T + (y.time : ℝ)))
            (D.map k y) 4
            ((Z (φ k)).S.base.rm04 ((Z (φ k)).T + (y.time : ℝ)) (D.map k y))) ≤ η

/-! ## The assembly -/

/-- **Child 9a over children 9a-1 and 9a-2.** Window `(-1, 0)`; one family of glued maps along the
whole sequence; 9a-1 at `t₀ = -5/8`, `[t₁, t₂] = [-45/64, -33/64]` gives `L`; 9a-2 on `L` gives the
smallness; the shifted time `σ` is the row time `zᵢ + 1/2 + σ`. -/
theorem centredLimitCylinderCurvatureSmall_of_children
    (hcap : LimitRowCylinderImageCaptureStatement.{u} E)
    (hsm : LimitRowFlatImageCurvatureSmallStatement.{u} E) :
    CentredLimitCylinderCurvatureSmallStatement.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c q hq _ hct _ hcpl
    hflat hconv Rb η hη
  have htol := h.limitRow_tolerance_tendsto Y hent
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim (-1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.limitRow Y hent) htol φ R C hlim
    (-1) N hlt hS hI hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y (h.limitRow Y hent) htol φ R C hlim (-1) N hlt hS
        hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
        hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  -- the window `[-45/64, -33/64]` inside the open flat window
  have hint : Icc (-45 / 64 : ℝ) (-33 / 64) ⊆ interior c.times := by
    refine fun s hs => interior_mono hct ?_
    rw [isOpen_Ioo.interior_eq]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hstar : ∀ (q' : c.Carrier) (s : ℝ) (hs : s ∈ c.times), s ∈ Icc (-45 / 64 : ℝ) (-33 / 64) →
      c.toSpaceTime (q', ⟨s, hs⟩) ∈ limitRowStar (h.limitRow Y hent) φ R C N (-1) hI hIn
        hcompat :=
    fun q' s hs hsI =>
      mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
        (c.isRegularPoint (q', ⟨s, hs⟩)
          (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint hsI))))
        (show s ∈ Ioo (-1 : ℝ) 0 from ⟨by linarith [hsI.1], by linarith [hsI.2]⟩)
  have hstart : ∀ n, (h.limitRow Y hent (φ (κ n))).shiftStart ≤ -45 / 64 := by
    intro n
    rw [h.limitRow_shiftStart]
    have := h.inv_ge (φ (κ n))
    linarith
  obtain ⟨Lc, hLc, hLchart, hev⟩ := hcap Y (h.limitRow Y hent) htol φ R C hlim (-1) N hlt hS hI
    hIn hcompat Dg c (-5 / 8) (-45 / 64) (-33 / 64) hq ⟨by norm_num, by norm_num⟩ hint hstar
    (hcpl (-5 / 8) ⟨by norm_num, by norm_num⟩) q κ hκ (fun n => p (φ (κ n))) hstart hconv Rb
  have hLstar : Lc ⊆ limitRowStar (h.limitRow Y hent) φ R C N (-1) hI hIn hcompat := by
    intro y' hy'
    obtain ⟨q', s, hs, hsI, rfl⟩ := hLchart y' hy'
    exact hstar q' s hs hsI
  have hsm' := hsm Y (h.limitRow Y hent) htol φ R C hlim (-1) N hlt hS hI hIn hcompat
    Dg.toLimitRowSpacetimeMapsAlong' c (-45 / 64) (-33 / 64) hint
    (fun s hs q' => hflat s ⟨by linarith [hs.1], by linarith [hs.2]⟩ q') Lc hLc hLstar hLchart
    η hη
  filter_upwards [hev, hκ.tendsto_atTop.eventually hsm'] with n hn hn2
  intro x hx s hs
  have e1 : (h.limitRow Y hent (φ (κ n))).T + (-5 / 8) = (z (φ (κ n))).time - 1 / 8 := by
    change (z (φ (κ n))).time + 1 / 2 + (-5 / 8) = _
    ring
  have hx' : riemannianEDistOf ((h.limitRow Y hent (φ (κ n))).S.base.metric
      ((h.limitRow Y hent (φ (κ n))).T + (-5 / 8))) (p (φ (κ n))) x < ENNReal.ofReal Rb := by
    rw [e1]
    exact hx
  obtain ⟨y', hy'L, hy't, hy'map⟩ := hn x hx' (s - (z (φ (κ n))).time - 1 / 2)
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have e2 : (h.limitRow Y hent (φ (κ n))).T + (y'.time : ℝ) = s := by
    rw [hy't]
    change (z (φ (κ n))).time + 1 / 2 + _ = _
    ring
  have hb := hn2 y' hy'L
  rw [e2] at hb
  change Real.sqrt (normSq0S ((X (φ (κ n))).data.S.base.metric s)
    (Dg.map (κ n) y') 4 ((X (φ (κ n))).data.S.base.rm04 s (Dg.map (κ n) y'))) ≤ η at hb
  rw [hy'map] at hb
  exact hb

end RicciFlow.Bamler.Structure

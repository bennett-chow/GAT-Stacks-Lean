/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowCylinderCaptureChildren
import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
import DifferentialGeometry.Geometry.Metric.Path.Variation
import DifferentialGeometry.Topology.MetricSpace.CurveMidpoint

/-! # (κ1b-2-i-b-1-2-a) cylinder-floor capture over one link

Bamler II, arXiv:2008.09298v2, Theorem 9.24 (`Thm_conv_parab_nbhd`, l.6202; `thm924`) and
Theorem 9.31(c). The frozen child `CentredLimitWindowCylinderFloorCaptureStatement`
(`CentredLimitWindowCylinderCaptureChildren.lean`) is closed here over one child, the single
link of the chain:

* `CentredLimitWindowLinkStepCaptureStatement`: an anchor `(aₖ, T + uₖ)` converging within `C`
  with `r_Rm(aₖ, T + uₖ) ≥ ρ`, `ρ ≤ 1`, and targets `(bₖ, T + vₖ)` with
  `d_{T+uₖ}(aₖ, bₖ) < ρ/32`, `vₖ ∈ [uₖ - (ρ/32)², uₖ]`: a subsequence of the targets converges
  within `C` to a point of `ℛ`.

The assembly (proved here) runs the chain at the scale `ρ₁ = min ρ 1`:

* `closedSource_exists_half_point`: approximate midpoints of `g(t)` on a closed source (the
  induced metric is a length metric; `Metric.exists_approximate_midpoint_of_curve`);
* spatially, by induction on `m`, targets within `R ≤ 2ᵐ ρ₁/32` of the anchor, with the floor on
  the ball `B_{T+u}(a, R)`: split at a midpoint, `B(mid, R/2) ⊆ B(a, R)`;
* backward along the static worldline of `wₖ`, by induction on `j`, times in
  `[uₖ - j (ρ₁/32)², uₖ]`, each step one link of length `≤ (ρ₁/32)²` from `min(u, v + (ρ₁/32)²)`.

Every anchor of the chain is a point of the cylinder, so the floor of each link comes only from
this statement's own floor binder. All times lie in `[-7/8, -1/2]`; only backward links are used.

## The child: why true

`selbr_window_rows_thm924` at the scale `ρ/8` with `e = ρ/2 ≥ 4 · ρ/8` (its `hrad` is the anchor
floor: `selbrRowRadius` is `curvatureRadius` of the row at `T + u`, which dominates the source
radius, `curvatureRadius_le_limitRow_shift`), `thm924` at `D = ρ/16`, the parabolic stage of
`limitRowRegularScaleWindowStageRowCaptureNbhd'_of_children` with capture radius `3ρ/64` and
backward window `T₁ = ρ²/512 > (ρ/32)²`, its stage capture of `B(aₖ, ρ/32)` and Claim 9.24.1(b)
at the limit offset `σ₀ ∈ [-(ρ/32)², 0]` of a subsequence; the varying offsets are handled by the
static stage charts and Theorem 9.31(c) (`limitRowGlueLocalTendsto`: row distance at the limit
time `→ 0`). The limit lies in `P°(y; ρ/16, ...) ⊆ ℛ* ⊆ ℛ`. Neither forward survival, an endpoint
radius floor nor a pole-kernel floor is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open Bundle in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Approximate midpoints on a closed source.** If `d_t(x, y) < R`, some point is within `R/2`
of both: the induced metric of `g(t)` is a length metric (`exists_path_eVariationOn_lt_of_
riemannianEDist_lt`), and a path of variation `< d + 2h` has an `h`-approximate midpoint
(`Metric.exists_approximate_midpoint_of_curve`). -/
theorem closedSource_exists_half_point (X : ClosedUnitRicciSource.{u} E) (t : ℝ)
    (x y : X.data.M) {Rr : ℝ}
    (hxy : riemannianEDistOf (X.data.S.base.metric t) x y < ENNReal.ofReal Rr) :
    ∃ m : X.data.M, riemannianEDistOf (X.data.S.base.metric t) x m < ENNReal.ofReal (Rr / 2) ∧
      riemannianEDistOf (X.data.S.base.metric t) m y < ENNReal.ofReal (Rr / 2) := by
  set g := X.data.S.base.metric t with hg
  have hRr : 0 < Rr := ENNReal.ofReal_pos.1 (lt_of_le_of_lt (by positivity) hxy)
  let _ := inducedMetricSpace g
  let _ : RiemannianBundle (fun q : X.data.M => TangentSpace 𝓘(ℝ, E) q) :=
    ⟨g.toRiemannianMetric⟩
  have : IsRiemannianManifold 𝓘(ℝ, E) X.data.M := inducedMetricSpace_isRiemannianManifold g
  have hmetric : ∀ a b : X.data.M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b) :=
    inducedMetricSpace_hmetric g
  have hlt : dist x y < Rr := by
    rw [hmetric] at hxy
    exact (ENNReal.ofReal_lt_ofReal_iff hRr).1 hxy
  set hh : ℝ := (Rr - dist x y) / 4 with hhh
  have hh0 : 0 < hh := by rw [hhh]; linarith
  have hR : riemannianEDist 𝓘(ℝ, E) x y < ENNReal.ofReal (dist x y + 2 * hh) := by
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E)) x y, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  obtain ⟨c, hc⟩ := Manifold.exists_path_eVariationOn_lt_of_riemannianEDist_lt hR
  obtain ⟨m, h1, h2⟩ := Metric.exists_approximate_midpoint_of_curve hh0 c c.continuous
    c.source c.target hc
  refine ⟨m, ?_, ?_⟩
  · rw [hmetric]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  · rw [hmetric, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

attribute [local instance] neZero_finrank_euclidean_four

/-- **Child (κ1b-2-i-b-1-2-a-1): one link of the chain** (Bamler II Theorems 9.24 and 9.31(c)).
Row points `aₖ` at shifted times `uₖ ∈ [-7/8, -1/2]` converging within `C` along `σ`, with
`r_Rm(aₖ, T + uₖ) ≥ ρ` eventually, `0 < ρ ≤ 1`; row points `bₖ` with `d_{T+uₖ}(aₖ, bₖ) < ρ/32`
at shifted times `vₖ ∈ [uₖ - (ρ/32)², uₖ]`. Then a subsequence of `(bₖ, vₖ)` converges within
`C` to a point of `ℛ`.

*Refute verdict.* True; see the module docstring. Not vacuous (static flat rows, identity
charts). Only the floor at the anchor is assumed; the anchor's limit need not be given in `ℛ`
(`thm924` returns it in `ℛ*`). The offsets `vₖ - uₖ` may vary with `k`; they are backward and
within `(ρ/32)² < ρ²/512`, inside the stage window of `thm924` at scale `ρ/16`. -/
def CentredLimitWindowLinkStepCaptureStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (a : ∀ k, (X (φ (σ k))).data.M) (uq : ℕ → ℝ)
      (yinf : R.flow.SpaceTime), (∀ k, uq k ∈ Icc (-7 / 8 : ℝ) (-1 / 2)) →
      CentredLimitPointsConverge C σ uq a yinf →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      (∀ᶠ k in atTop, ENNReal.ofReal ρ ≤ curvatureRadius (X (φ (σ k))).data.S (a k)
        ((h.limitRow Y hent (φ (σ k))).T + uq k)) →
    ∀ (vq : ℕ → ℝ) (b : ∀ k, (X (φ (σ k))).data.M),
      (∀ k, vq k ∈ Icc (uq k - (ρ / 32) ^ 2) (uq k)) →
      (∀ k, riemannianEDistOf ((X (φ (σ k))).data.S.base.metric
        ((h.limitRow Y hent (φ (σ k))).T + uq k)) (a k) (b k) < ENNReal.ofReal (ρ / 32)) →
      ∃ μ' : ℕ → ℕ, StrictMono μ' ∧ ∃ yinf' : R.flow.SpaceTime, yinf' ∈ R.flow.regularPart ∧
        CentredLimitPointsConverge C (σ ∘ μ') (fun k => vq (μ' k)) (fun k => b (μ' k)) yinf'

/-- **(κ1b-2-i-b-1-2-a) over one link** (see the module docstring). -/
theorem centredLimitWindowCylinderFloorCapture_of_link
    (hL : CentredLimitWindowLinkStepCaptureStatement.{u} E) :
    CentredLimitWindowCylinderFloorCaptureStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ xr sq xinf _hxinf hsq hconv r
    hr0 hr1 ρ hρ hfl s'q wq hs'q hwq
  set ρ₁ : ℝ := min ρ 1 with hρ₁
  have hρ₁0 : 0 < ρ₁ := lt_min hρ one_pos
  have hρ₁1 : ρ₁ ≤ 1 := min_le_right _ _
  have hρ₁ρ : ENNReal.ofReal ρ₁ ≤ ENNReal.ofReal ρ := ENNReal.ofReal_le_ofReal (min_le_left _ _)
  set c : ℝ := ρ₁ / 32 with hc
  have hc0 : 0 < c := by positivity
  have hc2 : (ρ₁ / 32) ^ 2 = c ^ 2 := by rw [hc]
  have hstep := hL hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
  -- the spatial chain: targets within `R ≤ 2ᵐ c` of the anchor, by midpoints
  have hsp : ∀ m : ℕ, ∀ σ' : ℕ → ℕ, StrictMono σ' → ∀ (a : ∀ k, (X (φ (σ' k))).data.M)
      (uq : ℕ → ℝ) (y0 : R.flow.SpaceTime), (∀ k, uq k ∈ Icc (-7 / 8 : ℝ) (-1 / 2)) →
      CentredLimitPointsConverge C σ' uq a y0 → ∀ Rr : ℝ, Rr ≤ 2 ^ m * c →
      (∀ᶠ k in atTop, ∀ w' ∈ riemannianBallOf ((X (φ (σ' k))).data.S.base.metric
          ((h.limitRow Y hent (φ (σ' k))).T + uq k)) (a k) Rr,
        ENNReal.ofReal ρ₁ ≤ curvatureRadius (X (φ (σ' k))).data.S w'
          ((h.limitRow Y hent (φ (σ' k))).T + uq k)) →
      ∀ b : ∀ k, (X (φ (σ' k))).data.M,
      (∀ k, riemannianEDistOf ((X (φ (σ' k))).data.S.base.metric
        ((h.limitRow Y hent (φ (σ' k))).T + uq k)) (a k) (b k) < ENNReal.ofReal Rr) →
      ∃ μ' : ℕ → ℕ, StrictMono μ' ∧ ∃ y' : R.flow.SpaceTime, y' ∈ R.flow.regularPart ∧
        CentredLimitPointsConverge C (σ' ∘ μ') (fun k => uq (μ' k)) (fun k => b (μ' k)) y' := by
    intro m
    induction m with
    | zero =>
      intro σ' hσ' a uq y0 hu hc' Rr hRr hfl' b hb
      have hRr0 : 0 < Rr := ENNReal.ofReal_pos.1 (lt_of_le_of_lt (by positivity) (hb 0))
      have hRr' : Rr ≤ ρ₁ / 32 := by simpa using hRr
      refine hstep σ' hσ' a uq y0 hu hc' ρ₁ hρ₁0 hρ₁1 ?_ uq b
        (fun k => ⟨sub_le_self _ (sq_nonneg _), le_rfl⟩)
        fun k => (hb k).trans_le (ENNReal.ofReal_le_ofReal hRr')
      filter_upwards [hfl'] with k hk
      refine hk (a k) ?_
      change riemannianEDistOf _ (a k) (a k) < _
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.2 hRr0
    | succ m ih =>
      intro σ' hσ' a uq y0 hu hc' Rr hRr hfl' b hb
      have hRr0 : 0 < Rr := ENNReal.ofReal_pos.1 (lt_of_le_of_lt (by positivity) (hb 0))
      choose mid hmid1 hmid2 using fun k => closedSource_exists_half_point (X (φ (σ' k)))
        ((h.limitRow Y hent (φ (σ' k))).T + uq k) (a k) (b k) (hb k)
      have hR2 : Rr / 2 ≤ 2 ^ m * c := by
        rw [pow_succ] at hRr
        linarith
      have hfl₀ : ∀ᶠ k in atTop, ∀ w' ∈ riemannianBallOf ((X (φ (σ' k))).data.S.base.metric
          ((h.limitRow Y hent (φ (σ' k))).T + uq k)) (a k) (Rr / 2),
          ENNReal.ofReal ρ₁ ≤ curvatureRadius (X (φ (σ' k))).data.S w'
            ((h.limitRow Y hent (φ (σ' k))).T + uq k) := by
        filter_upwards [hfl'] with k hk w' hw'
        exact hk w' (riemannianBallOf_mono (r := Rr / 2) _ _ (by linarith) hw')
      obtain ⟨μ₁, hμ₁, y₁, -, hc₁⟩ := ih σ' hσ' a uq y0 hu hc' (Rr / 2) hR2 hfl₀ mid hmid1
      have hfl₁ : ∀ᶠ k in atTop, ∀ w' ∈ riemannianBallOf ((X (φ (σ' (μ₁ k)))).data.S.base.metric
          ((h.limitRow Y hent (φ (σ' (μ₁ k)))).T + uq (μ₁ k))) (mid (μ₁ k)) (Rr / 2),
          ENNReal.ofReal ρ₁ ≤ curvatureRadius (X (φ (σ' (μ₁ k)))).data.S w'
            ((h.limitRow Y hent (φ (σ' (μ₁ k)))).T + uq (μ₁ k)) := by
        filter_upwards [hμ₁.tendsto_atTop.eventually hfl'] with k hk w' hw'
        refine hk w' ?_
        change riemannianEDistOf _ _ _ < _
        calc _ ≤ _ := riemannianEDistOf_triangle _ _ (mid (μ₁ k)) _
          _ < ENNReal.ofReal (Rr / 2) + ENNReal.ofReal (Rr / 2) :=
              ENNReal.add_lt_add (hmid1 _) hw'
          _ = ENNReal.ofReal Rr := by
              rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
              ring_nf
      obtain ⟨μ₂, hμ₂, y₂, hy₂, hc₂⟩ := ih (σ' ∘ μ₁) (hσ'.comp hμ₁) (fun k => mid (μ₁ k))
        (fun k => uq (μ₁ k)) y₁ (fun k => hu (μ₁ k)) hc₁ (Rr / 2) hR2 hfl₁ (fun k => b (μ₁ k))
        fun k => hmid2 (μ₁ k)
      exact ⟨μ₁ ∘ μ₂, hμ₁.comp hμ₂, y₂, hy₂, hc₂⟩
  -- the backward chain along a static worldline: times in `[u - j c², u]`
  have hbk : ∀ j : ℕ, ∀ σ' : ℕ → ℕ, StrictMono σ' → ∀ (a : ∀ k, (X (φ (σ' k))).data.M)
      (uq : ℕ → ℝ) (y0 : R.flow.SpaceTime), (∀ k, uq k ∈ Icc (-7 / 8 : ℝ) (-1 / 2)) →
      CentredLimitPointsConverge C σ' uq a y0 → ∀ vq : ℕ → ℝ,
      (∀ k, vq k ∈ Icc (uq k - j * c ^ 2) (uq k)) → (∀ k, -7 / 8 ≤ vq k) →
      (∀ᶠ k in atTop, ∀ s' ∈ Icc ((h.limitRow Y hent (φ (σ' k))).T + vq k)
          ((h.limitRow Y hent (φ (σ' k))).T + uq k),
        ENNReal.ofReal ρ₁ ≤ curvatureRadius (X (φ (σ' k))).data.S (a k) s') →
      ∃ μ' : ℕ → ℕ, StrictMono μ' ∧ ∃ y' : R.flow.SpaceTime, y' ∈ R.flow.regularPart ∧
        CentredLimitPointsConverge C (σ' ∘ μ') (fun k => vq (μ' k)) (fun k => a (μ' k)) y' := by
    intro j
    induction j with
    | zero =>
      intro σ' hσ' a uq y0 hu hc' vq hv _ hfl'
      have hvu : vq = uq := funext fun k => le_antisymm (hv k).2 (by simpa using (hv k).1)
      rw [hvu] at hfl' ⊢
      refine hstep σ' hσ' a uq y0 hu hc' ρ₁ hρ₁0 hρ₁1 ?_ uq a
        (fun k => ⟨sub_le_self _ (sq_nonneg _), le_rfl⟩) fun k => ?_
      · filter_upwards [hfl'] with k hk
        exact hk _ ⟨le_rfl, le_rfl⟩
      · rw [riemannianEDistOf_self]
        exact ENNReal.ofReal_pos.2 (by positivity)
    | succ j ih =>
      intro σ' hσ' a uq y0 hu hc' vq hv hv7 hfl'
      set wt : ℕ → ℝ := fun k => min (uq k) (vq k + c ^ 2) with hwt
      have hj : ∀ k, uq k - j * c ^ 2 ≤ vq k + c ^ 2 := fun k => by
        have h1 := (hv k).1
        have h2 : ((j + 1 : ℕ) : ℝ) * c ^ 2 = j * c ^ 2 + c ^ 2 := by push_cast; ring
        rw [h2] at h1
        linarith
      have hjc : 0 ≤ (j : ℝ) * c ^ 2 := by positivity
      have hw : ∀ k, wt k ∈ Icc (uq k - j * c ^ 2) (uq k) := fun k =>
        ⟨le_min (by linarith) (hj k), min_le_left _ _⟩
      have hw7 : ∀ k, -7 / 8 ≤ wt k := fun k =>
        le_min (hu k).1 (by nlinarith [hv7 k])
      have hvw : ∀ k, vq k ≤ wt k := fun k => le_min (hv k).2 (by nlinarith)
      have hwv : ∀ k, wt k ≤ vq k + c ^ 2 := fun k => min_le_right _ _
      have hwu : ∀ k, wt k ≤ uq k := fun k => min_le_left _ _
      obtain ⟨μ₁, hμ₁, y₁, -, hc₁⟩ := ih σ' hσ' a uq y0 hu hc' wt hw hw7
        (hfl'.mono fun k hk s' hs' => hk s' ⟨by linarith [hs'.1, hvw k], hs'.2⟩)
      have hfl₁ : ∀ᶠ k in atTop, ENNReal.ofReal ρ₁ ≤ curvatureRadius
          (X (φ (σ' (μ₁ k)))).data.S (a (μ₁ k))
          ((h.limitRow Y hent (φ (σ' (μ₁ k)))).T + wt (μ₁ k)) := by
        filter_upwards [hμ₁.tendsto_atTop.eventually hfl'] with k hk
        exact hk _ ⟨by linarith [hvw (μ₁ k)], by linarith [hwu (μ₁ k)]⟩
      obtain ⟨μ₂, hμ₂, y₂, hy₂, hc₂⟩ := hstep (σ' ∘ μ₁) (hσ'.comp hμ₁) (fun k => a (μ₁ k))
        (fun k => wt (μ₁ k)) y₁ (fun k => ⟨hw7 _, (hwu _).trans (hu _).2⟩) hc₁ ρ₁ hρ₁0 hρ₁1
        hfl₁ (fun k => vq (μ₁ k)) (fun k => a (μ₁ k))
        (fun k => ⟨by linarith [hwv (μ₁ k), hc2], hvw _⟩)
        fun k => by
          rw [riemannianEDistOf_self]
          exact ENNReal.ofReal_pos.2 (by positivity)
      exact ⟨μ₁ ∘ μ₂, hμ₁.comp hμ₂, y₂, hy₂, hc₂⟩
  -- the assembly: spatially from `xₖ` to `wₖ`, then backward to `s'ₖ`
  have hr2 : (r / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (r / 2 / c) (by norm_num : (1 : ℝ) < 2)
  have hRm : r / 2 ≤ 2 ^ m * c := ((div_lt_iff₀ hc0).1 hm).le
  have hsq' : ∀ k, sq k ∈ Icc (-7 / 8 : ℝ) (-1 / 2) := fun k =>
    ⟨by linarith [(hsq k).1], (hsq k).2⟩
  obtain ⟨μ₁, hμ₁, y₁, -, hc₁⟩ := hsp m σ hσ xr sq xinf hsq' hconv (r / 2) hRm
    (hfl.mono fun k hk w' hw' => hρ₁ρ.trans (hk w' hw' _ ⟨sub_le_self _ (sq_nonneg _), le_rfl⟩))
    wq hwq
  obtain ⟨J, hJ⟩ := exists_nat_ge ((r / 2) ^ 2 / c ^ 2)
  have hJc : (r / 2) ^ 2 ≤ J * c ^ 2 := (div_le_iff₀ (by positivity)).1 hJ
  have hflb : ∀ᶠ k in atTop, ∀ s' ∈ Icc ((h.limitRow Y hent (φ (σ (μ₁ k)))).T +
      (s'q (μ₁ k) - (h.limitRow Y hent (φ (σ (μ₁ k)))).T))
      ((h.limitRow Y hent (φ (σ (μ₁ k)))).T + sq (μ₁ k)),
      ENNReal.ofReal ρ₁ ≤ curvatureRadius (X (φ (σ (μ₁ k)))).data.S (wq (μ₁ k)) s' := by
    filter_upwards [hμ₁.tendsto_atTop.eventually hfl] with k hk s' hs'
    exact hρ₁ρ.trans (hk _ (hwq _) s'
      ⟨by linarith [hs'.1, (hs'q (μ₁ k)).1], hs'.2⟩)
  have hvb : ∀ k, s'q (μ₁ k) - (h.limitRow Y hent (φ (σ (μ₁ k)))).T ∈
      Icc (sq (μ₁ k) - J * c ^ 2) (sq (μ₁ k)) := fun k => by
    have h1 := hs'q (μ₁ k)
    rw [mem_Icc] at h1 ⊢
    exact ⟨(sub_le_sub_left hJc _).trans (by linarith [h1.1]), by linarith [h1.2]⟩
  have hv7 : ∀ k, -7 / 8 ≤ s'q (μ₁ k) - (h.limitRow Y hent (φ (σ (μ₁ k)))).T := fun k => by
    have h1 := hs'q (μ₁ k)
    have h2 := hsq (μ₁ k)
    rw [mem_Icc] at h1 h2
    linarith [h1.1, h2.1, hr2]
  obtain ⟨μ₂, hμ₂, y₂, hy₂, hc₂⟩ := hbk J (σ ∘ μ₁) (hσ.comp hμ₁) (fun k => wq (μ₁ k))
    (fun k => sq (μ₁ k)) y₁ (fun k => hsq' _) hc₁
    (fun k => s'q (μ₁ k) - (h.limitRow Y hent (φ (σ (μ₁ k)))).T)
    hvb hv7 hflb
  exact ⟨μ₁ ∘ μ₂, hμ₁.comp hμ₂, y₂, hy₂, hc₂⟩

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxSliceLiftSplit

/-! # (ii-b) limit slice depth over one child: lifting slice balls along an unscathed flow

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a), l.4802–4804
("bounded distortion of distances"). The child (ii-b) `RegularParabolicBallSliceDepthStatement`
(`RegularStarBoxSliceLiftSplit.lean`) of `regularStarBoxSliceLift_of_children` is reduced to one
statement about an abstract Ricci flow spacetime:

* (d1) `SpacetimeSliceFlowLiftStatement`: if `P(z; s')` is unscathed with `|Rm| ≤ s'⁻²` on it,
  then for `ρ < s'` and `κ > 1` there is `τ > 0` such that at every time `t ∈ I` with
  `|t - t(z)| ≤ τ`, every point `x` of a slice ball `B(y(t), R)` with `y ∈ B(z, ρ₀)` and
  `ρ₀ + κ R ≤ ρ` is `v(t)` for some `v ∈ B(z, ρ)`.

The glue `regularParabolicBallSliceDepth_of_lift` ((d2), proved) chooses `κ` and `ε` with
`ε + κ (s'' + ε) ≤ (s'' + s₁)/2`, `ε² ≤ τ` and `ε ≤ (s'' + s₁)/2`, and reads the regular
parabolic and slice balls of `R^∞` through the abstract ones.

Main results:
* `regularParabolicBallSliceDepth_of_lift` : (ii-b) ⇐ (d1);
* `nashRowLimitCurvatureRadiusFloor'_of_sliceLift_children` : B1-iii ⇐ (ii-a) + (d1) + (B-iii).

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal Manifold

universe u uE
namespace RicciFlow.Bamler.Structure

/-- **(d1) Slice balls near an unscathed centre lift along the flow, with distortion `κ`.** Let
`𝓢` be a Ricci flow spacetime, `z ∈ 𝓜`, `s' > 0`, with `P(z; s')` unscathed and
`sup_{P(z; s')} |Rm| ≤ s'⁻²`. For `ρ < s'` and `κ > 1` there is `τ > 0` such that for every time
`t ∈ I` with `|t - t(z)| ≤ τ`, every `y ∈ B(z, ρ₀)` and `R > 0` with `ρ₀ + κ R ≤ ρ`, every point
`x ∈ B(y(t), R)` (slice `𝓜_t`) is `v(t)` for some `v ∈ B(z, ρ)` surviving until `t`.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4802–4804 ("bounded distortion of distances");
journal Definitions 9.2, 9.3, 9.6 (`sliceEDist`, `survivalPoint`, `IsUnscathed`).

*Why true.* Take `τ ≤ s'²` with `λ = exp(2 c(n) τ / s'²) < κ`, `n` the dimension of the charts
through `z` (`|Ric| ≤ c(n) |Rm|`). On `B(z, s')` the flow map `Φ_t : v ↦ v(t)` is defined
(unscathed) and an open embedding (flow boxes, `exists_flowBoxRep_chart`); the worldlines of
`B(z, s')` over the times between `t(z)` and `t` lie in `P(z; s')`, so in flow-box charts
`∂_s g' = -2 Ric` and `|Rm| ≤ s'⁻²` give `λ⁻¹ g'_{t(z)} ≤ g'_t ≤ λ g'_{t(z)}`. A chain from
`y(t)` to `x` of length `< R` is a path of `g_t`-length `< R`; while it stays in
`Φ_t(B(z, ρ'))` (`ρ < ρ' < s'`) it pulls back to a path from `y` of `g_{t(z)}`-length `< λ R`,
hence into `B(z, ρ₀ + λ R) ⊆ B(z, ρ)`. As `cl B(z, ρ) ⊆ B(z, s')` is compact (unscathed) and the
flow map is jointly continuous (`continuousOn_survivalPoint_prod`), the set of path parameters
with this property is open and closed, so the whole path pulls back; its endpoint is `v` with
`v(t) = x` and `d_{t(z)}(z, v) < ρ₀ + λ R ≤ ρ`.

*Size.* 300–450 lines (chart-wise metric distortion under `|Rm| ≤ K` along `∂_s g' = -2 Ric`;
path pull-back through flow boxes with a Lebesgue subdivision; the open-closed argument). -/
def SpacetimeSliceFlowLiftStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜) (z : 𝓜)
    (s' : ℝ), 0 < s' → 𝓢.IsUnscathed z s' (s' ^ 2) (s' ^ 2) →
    𝓢.RmBoundedOn (𝓢.parabolicBall z s') (s' ^ 2)⁻¹ →
    ∀ ρ : ℝ, ρ < s' → ∀ κ : ℝ, 1 < κ → ∃ τ : ℝ, 0 < τ ∧
      ∀ t ∈ I, |t - 𝓢.time z| ≤ τ → ∀ ρ₀ R : ℝ, 0 < R → ρ₀ + κ * R ≤ ρ →
      ∀ y ∈ 𝓢.sliceBall z ρ₀, ∀ x ∈ 𝓢.sliceBall (𝓢.survivalPoint y t) R,
        ∃ v ∈ 𝓢.sliceBall z ρ, t ∈ 𝓢.survivalTimes v ∧ 𝓢.survivalPoint v t = x

/-- **(ii-b) ⇐ (d1).** With `r = (s'' + s₁)/2` and `d = r - s'' > 0`, take
`κ = 1 + d / (4 s'')` and `τ` from (d1) at `ρ = r`, then `ε = min (min 1 τ) (d / (4 (1 + κ)))`.
A point `x₀ ∈ P(z; ε)` is `y(t)` with `y ∈ B(z, ε)`, `|t - t(z)| ≤ ε² ≤ τ`, and
`ε + κ (s'' + ε) ≤ s'' + d/2 ≤ r`; (d1) writes `x ∈ B(x₀, s'' + ε)` as `v(t)`, `v ∈ B(z, r)`,
and `ε ≤ r` puts `t` in the window of `P(z; r)`. -/
theorem regularParabolicBallSliceDepth_of_lift (hD : SpacetimeSliceFlowLiftStatement.{u}) :
    RegularParabolicBallSliceDepthStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv s'' s₁ hs'' hs''₁ hs₁
  obtain ⟨hz, hU⟩ := hun
  obtain ⟨hz', hRm⟩ := hcurv
  set 𝓢 := regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' none
  set r : ℝ := (s'' + s₁) / 2 with hr
  set d : ℝ := r - s'' with hd
  have hd0 : 0 < d := by rw [hd, hr]; linarith
  set κ : ℝ := 1 + d / (4 * s'') with hκ
  have hκ1 : 1 < κ := by
    rw [hκ]
    have : 0 < d / (4 * s'') := by positivity
    linarith
  have hκs : κ * s'' = s'' + d / 4 := by
    rw [hκ]
    field_simp
  obtain ⟨τ, hτ, hlift⟩ := hD 𝓢 ⟨z, hz⟩ s' hs' hU hRm r (by rw [hr]; linarith) κ hκ1
  set ε : ℝ := min (min 1 τ) (d / (4 * (1 + κ))) with hε
  have hε0 : 0 < ε := by
    rw [hε]
    have : 0 < d / (4 * (1 + κ)) := by positivity
    exact lt_min (lt_min one_pos hτ) this
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hετ : ε ≤ τ := (min_le_left _ _).trans (min_le_right _ _)
  have hεd : ε ≤ d / (4 * (1 + κ)) := min_le_right _ _
  have hεd' : (1 + κ) * ε ≤ d / 4 := by
    have h1 : 0 < 1 + κ := by linarith
    rw [le_div_iff₀ (by positivity)] at hεd
    nlinarith
  have hε2 : ε ^ 2 ≤ τ := by nlinarith
  have hεr : ε ≤ r := by
    have : (1 + κ) * ε ≥ ε := by nlinarith
    rw [hd] at hεd'
    linarith
  have hε2r : ε ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hε0.le hεr 2
  refine ⟨ε, hε0, ?_⟩
  intro x₀ hx₀ x hx
  rw [regularParabolicBall, dite_eq_left hz] at hx₀
  obtain ⟨w, hw, rfl⟩ := hx₀
  rw [RicciFlowSpacetime.parabolicBall, RicciFlowSpacetime.mem_parabolicNbhd] at hw
  obtain ⟨y, hy, t, ht, hyt⟩ := hw
  rw [regularSliceBall, dite_eq_left w.2] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  have hu' : u ∈ 𝓢.sliceBall (𝓢.survivalPoint y t) (s'' + ε) := by
    rw [hyt.survivalPoint_eq]
    exact hu
  have htz : |t - 𝓢.time ⟨z, hz⟩| ≤ τ := by
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  have hR : ε + κ * (s'' + ε) ≤ r := by
    have : κ * (s'' + ε) = s'' + d / 4 + κ * ε := by rw [mul_add, hκs]
    rw [this, hd]
    nlinarith
  obtain ⟨v, hv, hvt, hvu⟩ :=
    hlift t hyt.mem_interval htz ε (s'' + ε) (by linarith) hR y hy u hu'
  rw [regularParabolicBall, dite_eq_left hz]
  refine ⟨u, ?_, rfl⟩
  rw [RicciFlowSpacetime.parabolicBall, RicciFlowSpacetime.mem_parabolicNbhd]
  refine ⟨v, hv, t, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    RicciFlowSpacetime.survivesTo_iff.2 ⟨hvt, hvu⟩⟩

/-- **(B) over (ii-a), (d1), (B-iii)**: `regularStarBoxLifting_of_sliceChildren_chain` with (ii-b)
from `regularParabolicBallSliceDepth_of_lift`. -/
theorem regularStarBoxLifting_of_sliceLift_children
    (hA : RegularStarBoxSliceLiftNearStatement.{u}) (hD : SpacetimeSliceFlowLiftStatement.{u})
    (hBiii : RegularStarBoxChainStatement.{u}) : RegularStarBoxLiftingStatement.{u} :=
  regularStarBoxLifting_of_sliceChildren_chain hA (regularParabolicBallSliceDepth_of_lift hD) hBiii

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (ii-a), (d1), (B-iii)**:
`nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_chain` with (ii-b) from
`regularParabolicBallSliceDepth_of_lift`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_sliceLift_children
    (hA : RegularStarBoxSliceLiftNearStatement.{u}) (hD : SpacetimeSliceFlowLiftStatement.{u})
    (hBiii : RegularStarBoxChainStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_chain hA
    (regularParabolicBallSliceDepth_of_lift hD) hBiii

end RicciFlow.Bamler.Structure

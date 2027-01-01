/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxSliceLiftStepPrimeSplit

/-! # (S-2) one-box exit step, over one chartwise exit child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4800–4804), citing
Bamler II (arXiv:2008.09298v2), Theorem 9.21(a), metric line (`metric_tendsto`).

(S-2) `RegularStarBoxSliceStepExitStatement` (J430) is reduced to one statement about a single
atlas member `K` (a `ConvergenceChart`), with no box family, no parabolic ball and no `Setting`:

* (X) `ConvergenceChartSliceExitStatement`: for a compact `Q ⊆ K.lim.Carrier`, a compact time
  window `[α, β] ⊆ K.lim.openTimes`, a room `r₀ > 0` and `c > 1` there is `δ > 0` such that for
  large `k`: a stage step of `d_τ`-length `< d ≤ δ` in the stage regular part, starting at
  `ψ_k(p, τ)` with `B_{g^∞_τ}(p, r₀) ⊆ Q`, ends at `ψ_k(p₁, τ)` with `d_{g^∞_τ}(p, p₁) < c d`.

The glue is proved here: one `δ` for the finitely many boxes (minimum over `Fin m`, also
`≤ r₀ / c`), the room gives `p₁ ∈ Q_j`, and a chart-distance bound places
`K_j.lim(p₁, τ)` in the slice ball `B(K_j.lim(p, τ), c d)` of the limit regular part
(`mem_regularSliceBall_of_riemannianEDistOf_lt`, proved).

Main results:
* `mem_regularSliceBall_of_riemannianEDistOf_lt`: a regular chart at a relatively interior time
  maps `d_{g'_τ}`-balls into slice balls of the regular part (proved);
* `regularStarBoxSliceStepExit_of_child`: (S-2) ⇐ (X);
* `nashRowLimitCurvatureRadiusFloor'_of_rebase_exitChild`: B1-iii ⇐ (S-1) + (X) + (ii-b).

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal ENNReal Manifold

universe u
namespace RicciFlow.Bamler.Structure

section Ball

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P}

/-- **Chart balls lie in regular slice balls**: for a regular chart `φ` of `X^o` and a relatively
interior chart time `τ ∈ φ.openTimes`, `d_{g'_τ}(p, p₁) < r` gives
`φ(p₁, τ) ∈ B(φ(p, τ), r)` in the slice of the regular part (`sliceEDist_le` for the restricted
chart `φ.toRegularPartChart`, a member of the atlas of `regularSpacetime`). -/
theorem mem_regularSliceBall_of_riemannianEDistOf_lt {o : Option ℕ}
    (φ : (P o).flow.RegularChart) {τ : ℝ} (hτ : τ ∈ φ.openTimes) (p p₁ : φ.Carrier) {r : ℝ}
    (h : riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric τ) p p₁ < ENNReal.ofReal r) :
    φ.toSpaceTime (p₁, ⟨τ, hτ.1⟩) ∈
      regularSliceBall hI hIn hcompat o (φ.toSpaceTime (p, ⟨τ, hτ.1⟩)) r := by
  have hx : φ.toSpaceTime (p, ⟨τ, hτ.1⟩) ∈ (P o).flow.regularPart :=
    φ.toSpacetimeChart_mem_regularPart (p, ⟨τ, hτ⟩)
  have hy : φ.toSpaceTime (p₁, ⟨τ, hτ.1⟩) ∈ (P o).flow.regularPart :=
    φ.toSpacetimeChart_mem_regularPart (p₁, ⟨τ, hτ⟩)
  rw [regularSliceBall, dite_eq_left hx]
  refine ⟨⟨_, hy⟩, ⟨rfl, ?_⟩, rfl⟩
  have hle := (regularSpacetime hI hIn hcompat o).sliceEDist_le
    (φ := φ.toRegularPartChart) ⟨φ, rfl⟩ p p₁ ⟨τ, hτ⟩ rfl
  exact hle.trans_lt h

end Ball

/-- **(X) Chartwise exit step for one atlas member.** Let `K` be a `ConvergenceChart` of a
sequence of metric flow pairs `P` (regular parts compatible), `Q ⊆ K.lim.Carrier` compact and
`[α, β] ⊆ K.lim.openTimes`. For every room `r₀ > 0` and every `c > 1` there is `δ > 0` such that
for large `k`, every `τ ∈ [α, β]` that is a relatively interior time of `K.chart k`, and every
`p ∈ Q` with `B_{g^∞_τ}(p, r₀) ⊆ Q`: if `u = (K.chart k)(ψ_k(p), τ)` (`ψ_k = K.toCarrier k`) and
`d_τ(u, v) < d ≤ δ` in the slice of the stage regular part, then
`v = (K.chart k)(ψ_k(p₁), τ)` with `d_{g^∞_τ}(p, p₁) < c d`.

*Source.* Bamler II Theorem 9.21(a), metric line (`MetricTendsto`: `ψ_k^* g^k_τ → g^∞_τ` in
`C⁰(Q)` uniformly for `τ ∈ [α, β]`); Bamler III `Cl_rrm_conv_pt` (a), l.4800–4804 ("for large
`i` the maps `ψ_i` are almost isometries on the box").

*Why true.* Take `δ = r₀ / (2c)`. For large `k`, `ψ_k` is an injective local diffeomorphism
(`eventually_embedding`), hence a diffeomorphism onto the open set `ψ_k(B(p, r₀))`, and `ψ_k^* g^k_τ
≥ c^{-2} g^∞_τ` on `Q` for all `τ ∈ [α, β]` (`metric_tendsto` at order `0` with a small `ε`,
comparing the norms of tangent vectors; `metricDerivNorm 0` is the `g^∞_τ`-norm of `ψ_k^* g^k_τ -
g^∞_τ`, continuous on the compact `Q`, so the supremum bounds it pointwise). Write `d_τ(u, v) < d`
as a chain `u = z₀, …, z_N = v` with one-chart distances summing to `< d`, and each link as a `C¹`
path in the carrier of an admissible stage chart `φ` of `g'_τ`-length close to the link distance.
The concatenated stage path `γ` (in the stage slice `R^k_τ`) has length `< d`. Let `s*` be the
supremum of the parameters up to which `γ` stays in `ψ_k(B(p, r₀))`. Before `s*` the pull-back
`ψ_k^{-1} ∘ γ` is piecewise `C¹` (slice transitions of regular charts are smooth isometries,
`RegularChart.exists_sliceTransition_isometry`) of `g^∞_τ`-length `< c d ≤ r₀ / 2`, so it lies in
the closed ball `B̄_{g^∞_τ}(p, c d) ⊆ B(p, r₀) ⊆ Q`, a compact set. Its `ψ_k`-image is compact,
hence closed in the Hausdorff stage spacetime, so `γ(s*)` lies in it, and by openness of `ψ_k(B(p,
r₀))` the path stays inside a bit longer unless `s*` is the end. Hence `v = ψ_k(p₁)` with
`d_{g^∞_τ}(p, p₁) ≤ c · length(γ) < c d`. (Model: J420's continuous induction
`riemannianLocalLipschitz_continuation_of_lt` and `edist_le_riemannianEDistOf_of_locally_le`.)

*Size.* 200–300 lines: the `C⁰` comparison from `metricDerivNormSupOn` at order `0` (40–60), the
first-exit argument along a chain of chart paths (120–180), the length bookkeeping (40–60). -/
def ConvergenceChartSliceExitStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (K : ConvergenceChart P C W)
    (Q : Set K.lim.Carrier) (α β : ℝ), IsCompact Q → Icc α β ⊆ K.lim.openTimes →
    ∀ r₀ : ℝ, 0 < r₀ → ∀ c : ℝ, 1 < c → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ k in atTop, ∀ τ : ℝ, τ ∈ Icc α β → ∀ hs : τ ∈ (K.chart k).openTimes,
        ∀ p ∈ Q, (∀ q : K.lim.Carrier,
          riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric τ) p q <
            ENNReal.ofReal r₀ → q ∈ Q) →
        ∀ (u v : (P (some k)).flow.regularPart) (d : ℝ), 0 < d → d ≤ δ →
          (u : (P (some k)).flow.SpaceTime) =
            (K.chart k).toSpaceTime (K.toCarrier k p, ⟨τ, hs.1⟩) →
          (regularSpacetime hI hIn hcompat (some k)).sliceEDist τ u v < ENNReal.ofReal d →
          ∃ p₁ : K.lim.Carrier,
            riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric τ) p p₁ <
              ENNReal.ofReal (c * d) ∧
            (v : (P (some k)).flow.SpaceTime) =
              (K.chart k).toSpaceTime (K.toCarrier k p₁, ⟨τ, hs.1⟩)

/-- **(S-2) ⇐ (X).** Apply (X) to each box `K_j` (reindexed along `ms`), take `δ` at most every
`δ_j` and at most `r₀ / c` (finitely many `j`), and intersect the eventualities
(`Filter.eventually_all`). For a step, (X) gives `p₁` with `d_{g^∞_τ}(p, p₁) < c d ≤ r₀`, so
`p₁ ∈ Q_j` by the room, and `mem_regularSliceBall_of_riemannianEDistOf_lt` (at
`τ ∈ [α_j, β_j] ⊆ K_j.lim.openTimes`) places `K_j.lim(p₁, τ)` in `B(K_j.lim(p, τ), c d)`. -/
theorem regularStarBoxSliceStepExit_of_child (hX : ConvergenceChartSliceExitStatement.{u}) :
    RegularStarBoxSliceStepExitStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub s'' s₁ hs'' hs''₁ hs₁ ms hms
    m K Q α β hQ hαβ himg hcov r₀ hr₀ c hc
  have hj := fun j => hX (fun o => P (o.map ms)) (C.reindex (Option.map ms)) W
    (fun o => hS.ordConnected_times (o.map ms)) (fun o => hIn (o.map ms))
    (fun o => hS.regularPartsCompatible' (o.map ms)) (K j) (Q j) (α j) (β j) (hQ j) (hαβ j)
    r₀ hr₀ c hc
  choose δ hδ hev using hj
  obtain ⟨μ, hμ, hμδ⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ j, μ ≤ δ j := by
    rcases isEmpty_or_nonempty (Fin m) with hm | hm
    · exact ⟨1, one_pos, fun j => (IsEmpty.false j).elim⟩
    · obtain ⟨j₀, -, hj₀⟩ := Finset.univ.exists_min_image δ Finset.univ_nonempty
      exact ⟨δ j₀, hδ j₀, fun j => hj₀ j (Finset.mem_univ j)⟩
  have hc0 : 0 < c := zero_lt_one.trans hc
  refine ⟨min (r₀ / c) μ, lt_min (div_pos hr₀ hc0) hμ, ?_⟩
  filter_upwards [Filter.eventually_all.2 hev] with k hk
  intro j τ hτ hs hl p hp hroom u v d hd hdδ hu huv
  obtain ⟨p₁, hdist, hv⟩ := hk j τ hτ hs p hp hroom u v d hd
    (hdδ.trans ((min_le_right _ _).trans (hμδ j))) hu huv
  have hcd : c * d ≤ r₀ := by
    have h1 : d ≤ r₀ / c := hdδ.trans (min_le_left _ _)
    rw [le_div_iff₀ hc0] at h1
    linarith
  refine ⟨p₁, hroom p₁ (hdist.trans_le (ENNReal.ofReal_le_ofReal hcd)), ?_, hv⟩
  exact mem_regularSliceBall_of_riemannianEDistOf_lt (K j).lim (hαβ j hτ) p p₁ hdist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (S-1), (X), (ii-b)**: `nashRowLimitCurvatureRadiusFloor'_of_sliceStepChildren`
(J430) with (S-2) from `regularStarBoxSliceStepExit_of_child`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_rebase_exitChild
    (hreb : RegularStarBoxSliceStepRebaseStatement.{u})
    (hX : ConvergenceChartSliceExitStatement.{u})
    (hB : RegularParabolicBallSliceDepthStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceStepChildren hreb
    (regularStarBoxSliceStepExit_of_child hX) hB

end RicciFlow.Bamler.Structure

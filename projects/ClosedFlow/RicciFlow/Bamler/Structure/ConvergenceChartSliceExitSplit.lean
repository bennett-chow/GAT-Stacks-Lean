/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxSliceStepExitProof
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentificationGeneric

/-! # (X) chartwise exit step: split into a uniform metric comparison and a one-stage exit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4800–4804), citing
Bamler II (arXiv:2008.09298v2), Theorem 9.21(a), metric line (`metric_tendsto`).

(X) `ConvergenceChartSliceExitStatement` (J441, `RegularStarBoxSliceStepExitProof.lean`) is
split into:

* (X-1) `convergenceChart_eventually_inner_le_sq_mul_pull` (**proved** here): for a compact
  `Q ⊆ K.lim.Carrier`, a window `[α, β] ⊆ K.lim.times` and `c > 1`, for large `k` the map
  `ψ_k = K.toCarrier k` is an injective local diffeomorphism and
  `g^∞_τ(w, w) ≤ c² g^k_τ(dψ_k w, dψ_k w)` on `Q` for all `τ ∈ [α, β]` (`metric_tendsto` at
  order `0` with `ε = 1 - c⁻²`, then `inner_comparison_of_metricDerivNormSupOn_lt`).
* (X-2) `ConvergenceChartSliceExitStageStatement` (**proved over (X-2L)** here): the
  deterministic exit step at **one** stage `k` and one time `τ ∈ (K.chart k).openTimes`: if
  `ψ_k` is an injective local diffeomorphism with `g^∞_τ ≤ c² ψ_k^* g^k_τ` on a compact `Q`,
  `B_{g^∞_τ}(p, r₀) ⊆ Q` and `c d ≤ r₀`, then a stage step `d_τ(u, v) < d` from
  `u = (K.chart k)(ψ_k p, τ)` ends at `v = (K.chart k)(ψ_k p₁, τ)` with `d_{g^∞_τ}(p, p₁) < c d`.
* (X-2L) `ConvergenceChartSliceExitLinkStatement` (child, the remaining gap): the same for one
  link of a chain, i.e. one atlas chart `φ` of the stage regular part and `d_{g^φ_τ}(a, b) < D`,
  starting at `φ(a, τ) = (K.chart k)(ψ_k q, τ)` with `d_{g^∞_τ}(p, q) ≤ ρ`, `ρ + c D ≤ r₀`
  (first-exit inside one chart, J420's `riemannianLocalLipschitz_continuation_of_lt`).

The glue `convergenceChartSliceExit_of_stage` takes `δ = r₀ / c`;
`convergenceChartSliceExitStage_of_link` is the induction along the chain of `d_τ`.

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal ENNReal Manifold ContDiff

universe u v
namespace RicciFlow.Bamler.Structure

section Comparison

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {W : Set ℝ}

/-- **(X-1) Uniform metric comparison on a compact set** (Bamler II Theorem 9.21(a), metric
line, at order `0`): for a compact `Q` of the limit chart, a window `[α, β] ⊆ K.lim.times` and
`c > 1`, for large `k` the map `ψ_k = K.toCarrier k` is an injective local diffeomorphism and
`g^∞_τ(w, w) ≤ c² · g^k_τ(dψ_k w, dψ_k w)` for all `τ ∈ [α, β]`, `q ∈ Q` and `w ∈ T_q`. -/
theorem convergenceChart_eventually_inner_le_sq_mul_pull (K : ConvergenceChart P C W)
    {Q : Set K.lim.Carrier} (hQ : IsCompact Q) {α β : ℝ} (hαβ : Icc α β ⊆ K.lim.times)
    {c : ℝ} (hc : 1 < c) :
    ∀ᶠ k in atTop, Function.Injective (K.toCarrier k) ∧
      IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) ∞ (K.toCarrier k) ∧
      ∀ τ ∈ Icc α β, ∀ q ∈ Q, ∀ w : TangentSpace (𝓡 K.lim.dim) q,
        (K.lim.metric τ).inner q w w ≤ c ^ 2 * ((K.chart k).metric τ).inner (K.toCarrier k q)
          (mfderiv (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) (K.toCarrier k) q w)
          (mfderiv (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) (K.toCarrier k) q w) := by
  have hcsq : 1 < c ^ 2 := by nlinarith
  filter_upwards [K.metric_tendsto Q hQ α β hαβ 0 (1 - (c ^ 2)⁻¹)
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ hcsq)), K.eventually_embedding] with k hclose hemb
  obtain ⟨hdiff, hclose⟩ := hclose
  refine ⟨hemb.2.1, hdiff, fun τ hτ q hq w => ?_⟩
  have h := (inner_comparison_of_metricDerivNormSupOn_lt hQ hcsq (hclose τ hτ) hq w).1
  rwa [localPullMetric_inner] at h

end Comparison

/-- **(X-2) One-stage first-exit step** (child). Fix a `ConvergenceChart` `K`, a stage `k` and a
relatively interior chart time `τ ∈ (K.chart k).openTimes`. Suppose `ψ = K.toCarrier k` is an
injective local diffeomorphism with `g^∞_τ(w, w) ≤ c² g^k_τ(dψ w, dψ w)` on a compact `Q`
(`c > 0`), `p ∈ Q` with `B_{g^∞_τ}(p, r₀) ⊆ Q`, and `0 < d`, `c d ≤ r₀`. If
`u = (K.chart k)(ψ p, τ)` and `d_τ(u, v) < d` in the slice of the stage regular part, then
`v = (K.chart k)(ψ p₁, τ)` with `d_{g^∞_τ}(p, p₁) < c d`.

*Why true* (J441's docstring of `ConvergenceChartSliceExitStatement`). Write `d_τ(u, v) < d` as a
chain `u = z₀, …, z_N = v` of one-chart links with chart distances summing to `< d`; realize each
link by a `C¹` path in the carrier of an atlas chart `φ` of the stage regular part, of
`g^φ_τ`-length close to the link distance. Slice transitions of regular charts into `K.chart k`
are smooth isometries at every common time (`RegularChart.exists_sliceTransition_isometry`), so
as long as the concatenated path stays in `(K.chart k)_τ(ψ(B(p, r₀)))` its pull-back by
`(K.chart k)_τ ∘ ψ` (an open embedding: `ψ` injective local diffeomorphism) is piecewise `C¹` of
`g^∞_τ`-length `≤ c · (stage length) < c d ≤ r₀`. Hence it stays in the closed ball
`B̄_{g^∞_τ}(p, c ℓ) ⊆ B(p, r₀) ⊆ Q` (`ℓ <` d the stage length), a compact set whose image is
closed in the Hausdorff stage slice; with openness of the image of `B(p, r₀)` a first-exit
(continuous induction) argument shows the path never leaves, and the endpoint `v = ψ(p₁)` has
`d_{g^∞_τ}(p, p₁) ≤ c ℓ < c d`. -/
def ConvergenceChartSliceExitStageStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (K : ConvergenceChart P C W) (k : ℕ)
    (Q : Set K.lim.Carrier), IsCompact Q → Function.Injective (K.toCarrier k) →
    IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) ∞ (K.toCarrier k) →
    ∀ (τ : ℝ) (hs : τ ∈ (K.chart k).openTimes) (c : ℝ), 0 < c →
    (∀ q ∈ Q, ∀ w : TangentSpace (𝓡 K.lim.dim) q,
        (K.lim.metric τ).inner q w w ≤ c ^ 2 * ((K.chart k).metric τ).inner (K.toCarrier k q)
          (mfderiv (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) (K.toCarrier k) q w)
          (mfderiv (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) (K.toCarrier k) q w)) →
    ∀ r₀ : ℝ, ∀ p ∈ Q, (∀ q : K.lim.Carrier,
        riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric τ) p q <
          ENNReal.ofReal r₀ → q ∈ Q) →
      ∀ (u v : (P (some k)).flow.regularPart) (d : ℝ), 0 < d → c * d ≤ r₀ →
        (u : (P (some k)).flow.SpaceTime) =
          (K.chart k).toSpaceTime (K.toCarrier k p, ⟨τ, hs.1⟩) →
        (regularSpacetime hI hIn hcompat (some k)).sliceEDist τ u v < ENNReal.ofReal d →
        ∃ p₁ : K.lim.Carrier,
          riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric τ) p p₁ <
            ENNReal.ofReal (c * d) ∧
          (v : (P (some k)).flow.SpaceTime) =
            (K.chart k).toSpaceTime (K.toCarrier k p₁, ⟨τ, hs.1⟩)

/-- **(X) ⇐ (X-2)**, with (X-1) proved: take `δ = r₀ / c`; for large `k`,
`convergenceChart_eventually_inner_le_sq_mul_pull` gives the injective local diffeomorphism and
the comparison `g^∞_τ ≤ c² ψ_k^* g^k_τ` on `Q` for `τ ∈ [α, β] ⊆ K.lim.openTimes`, and (X-2)
applies at each such `k` and `τ` with `c d ≤ c δ = r₀`. -/
theorem convergenceChartSliceExit_of_stage
    (hX2 : ConvergenceChartSliceExitStageStatement.{u}) :
    ConvergenceChartSliceExitStatement.{u} := by
  intro I P A C W hI hIn hcompat K Q α β hQ hαβ r₀ hr₀ c hc
  have hc0 : 0 < c := zero_lt_one.trans hc
  refine ⟨r₀ / c, div_pos hr₀ hc0, ?_⟩
  filter_upwards [convergenceChart_eventually_inner_le_sq_mul_pull K hQ
    (hαβ.trans fun _ h => h.1) hc] with k ⟨hinj, hdiff, hcmp⟩
  intro τ hτ hs p hp hroom u v d hd hdδ hu huv
  have hcd : c * d ≤ r₀ := by
    rw [le_div_iff₀ hc0] at hdδ
    linarith
  exact hX2 P C W hI hIn hcompat K k Q hQ hinj hdiff τ hs c hc0 (hcmp τ hτ) r₀ p hp hroom u v d
    hd hcd hu huv

/-- **(X-2L) One-link exit step** (child of (X-2)). Same data as (X-2): a stage `k`,
`τ ∈ (K.chart k).openTimes`, `ψ = K.toCarrier k` an injective local diffeomorphism with
`g^∞_τ ≤ c² ψ^* g^k_τ` on a compact `Q` (`c > 0`) and `B_{g^∞_τ}(p, r₀) ⊆ Q`. Let `φ` be an atlas
chart of the stage regular part, `s = τ` a time of `φ` and `a, b ∈ φ.Carrier`. If
`φ(a, s) = (K.chart k)(ψ q, τ)` with `d_{g^∞_τ}(p, q) ≤ ρ`, `d_{g^φ_τ}(a, b) < D` and
`ρ + c D ≤ r₀`, then `φ(b, s) = (K.chart k)(ψ q', τ)` with `d_{g^∞_τ}(p, q') < ρ + c D`.

*Why true.* Take a `C¹` path `γ` in `φ.Carrier` from `a` to `b` of `g^φ_τ`-length `ℓ < D`. On
`S = {a' | φ(a', s) ∈ (K.chart k)_τ(ψ(B(p, r₀)))}` the map `F = ((K.chart k)_τ ∘ ψ)⁻¹ ∘ φ_s` is
locally `c`-Lipschitz from `d_{g^φ_τ}` to `d_{g^∞_τ}`: near each point it is `ψ⁻¹ ∘ χ` for the
smooth isometric slice transition `χ` of `RegularChart.exists_sliceTransition_isometry` (the
atlas charts are restricted regular charts), and `g^∞_τ ≤ c² ψ^* g^k_τ` on the open
`B(p, r₀) ⊆ Q`. The closure of `{a' ∈ S | d_{g^∞_τ}(p, F a') < r}` for `r < r₀` lies in `S`:
`ψ(B̄_{g^∞_τ}(p, r))` is compact (closed in the compact `Q`), so its image is closed in the
Hausdorff spacetime. J420's `riemannianLocalLipschitz_continuation_of_lt` (with `D = d_{g^∞_τ}`,
`F` as above) then gives `b ∈ S` and `d_{g^∞_τ}(p, F b) ≤ ρ + c ℓ < ρ + c D`. -/
def ConvergenceChartSliceExitLinkStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (K : ConvergenceChart P C W) (k : ℕ)
    (Q : Set K.lim.Carrier), IsCompact Q → Function.Injective (K.toCarrier k) →
    IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) ∞ (K.toCarrier k) →
    ∀ (τ : ℝ) (hs : τ ∈ (K.chart k).openTimes) (c : ℝ), 0 < c →
    (∀ q ∈ Q, ∀ w : TangentSpace (𝓡 K.lim.dim) q,
        (K.lim.metric τ).inner q w w ≤ c ^ 2 * ((K.chart k).metric τ).inner (K.toCarrier k q)
          (mfderiv (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) (K.toCarrier k) q w)
          (mfderiv (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) (K.toCarrier k) q w)) →
    ∀ r₀ : ℝ, ∀ p ∈ Q, (∀ q : K.lim.Carrier,
        riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric τ) p q <
          ENNReal.ofReal r₀ → q ∈ Q) →
      ∀ φ ∈ (regularSpacetime hI hIn hcompat (some k)).atlas,
      ∀ (a b : φ.Carrier) (s : φ.times), (s : ℝ) = τ →
      ∀ (q : K.lim.Carrier) (ρ D : ℝ≥0∞),
        ((φ (a, s) : (P (some k)).flow.regularPart) : (P (some k)).flow.SpaceTime) =
          (K.chart k).toSpaceTime (K.toCarrier k q, ⟨τ, hs.1⟩) →
        riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric τ) p q ≤ ρ →
        riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric τ) a b < D →
        ρ + ENNReal.ofReal c * D ≤ ENNReal.ofReal r₀ →
        ∃ q' : K.lim.Carrier,
          riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric τ) p q' <
            ρ + ENNReal.ofReal c * D ∧
          ((φ (b, s) : (P (some k)).flow.regularPart) : (P (some k)).flow.SpaceTime) =
            (K.chart k).toSpaceTime (K.toCarrier k q', ⟨τ, hs.1⟩)

/-- **(X-2) ⇐ (X-2L)**: induction along a chain `u = z₀, …, z_N = v` of one-chart links with
`Σ d_{φ_i}(z_i, z_{i+1}) < d`, splitting the budget `D` of each step as `D₁ + (D - D₁)` with
`D₁` above the first link distance, and carrying `ρ_{i+1} = ρ_i + c D₁` (`ρ₀ = 0`). -/
theorem convergenceChartSliceExitStage_of_link
    (hL : ConvergenceChartSliceExitLinkStatement.{u}) :
    ConvergenceChartSliceExitStageStatement.{u} := by
  intro I P A C W hI hIn hcompat K k Q hQ hinj hdiff τ hs c hc0 hcmp r₀ p hp hroom u v d hd hcd
    hu huv
  have hlink := hL P C W hI hIn hcompat K k Q hQ hinj hdiff τ hs c hc0 hcmp r₀ p hp hroom
  -- one link, read off a one-chart distance
  have hext : ∀ (x y : (P (some k)).flow.regularPart) (q : K.lim.Carrier) (ρ D : ℝ≥0∞),
      (x : (P (some k)).flow.SpaceTime) =
        (K.chart k).toSpaceTime (K.toCarrier k q, ⟨τ, hs.1⟩) →
      riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric τ) p q ≤ ρ →
      (regularSpacetime hI hIn hcompat (some k)).chartSliceEDist τ x y < D →
      ρ + ENNReal.ofReal c * D ≤ ENNReal.ofReal r₀ →
      ∃ q' : K.lim.Carrier,
        riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric τ) p q' <
          ρ + ENNReal.ofReal c * D ∧
        (y : (P (some k)).flow.SpaceTime) =
          (K.chart k).toSpaceTime (K.toCarrier k q', ⟨τ, hs.1⟩) := by
    intro x y q ρ D hx hq h hr
    simp only [RicciFlowSpacetime.chartSliceEDist, iInf_lt_iff] at h
    obtain ⟨φ, hφ, a, b, s, hsτ, hax, hby, hab⟩ := h
    subst hax hby
    exact hlink φ hφ a b s hsτ q ρ D hx hq hab hr
  -- the chain induction
  have key : ∀ (l : List (P (some k)).flow.regularPart) (x : (P (some k)).flow.regularPart)
      (q : K.lim.Carrier) (ρ D : ℝ≥0∞),
      (x : (P (some k)).flow.SpaceTime) =
        (K.chart k).toSpaceTime (K.toCarrier k q, ⟨τ, hs.1⟩) →
      riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric τ) p q ≤ ρ →
      (regularSpacetime hI hIn hcompat (some k)).chainEDist τ x l v < D →
      ρ + ENNReal.ofReal c * D ≤ ENNReal.ofReal r₀ →
      ∃ p₁ : K.lim.Carrier,
        riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric τ) p p₁ <
          ρ + ENNReal.ofReal c * D ∧
        (v : (P (some k)).flow.SpaceTime) =
          (K.chart k).toSpaceTime (K.toCarrier k p₁, ⟨τ, hs.1⟩) := by
    intro l
    induction l with
    | nil => exact fun x q ρ D hx hq hch hr => hext x v q ρ D hx hq hch hr
    | cons z l ih =>
      intro x q ρ D hx hq hch hr
      simp only [RicciFlowSpacetime.chainEDist] at hch
      obtain ⟨D₁, h₁, h₁'⟩ := exists_between (lt_tsub_iff_right.2 hch)
      have h₂ : D₁ + (regularSpacetime hI hIn hcompat (some k)).chainEDist τ z l v < D :=
        lt_tsub_iff_right.1 h₁'
      have hD₁ : D₁ ≤ D := le_self_add.trans h₂.le
      have hsplit : ρ + ENNReal.ofReal c * D₁ + ENNReal.ofReal c * (D - D₁) =
          ρ + ENNReal.ofReal c * D := by
        rw [add_assoc, ← mul_add, add_tsub_cancel_of_le hD₁]
      obtain ⟨qz, hqz, hz⟩ := hext x z q ρ D₁ hx hq h₁
        (le_trans (by gcongr) hr)
      obtain ⟨p₁, hp₁, hv⟩ := ih z qz (ρ + ENNReal.ofReal c * D₁) (D - D₁) hz hqz.le
        (lt_tsub_iff_left.2 h₂) (hsplit.le.trans hr)
      exact ⟨p₁, hp₁.trans_eq hsplit, hv⟩
  obtain ⟨l, hl⟩ := iInf_lt_iff.1 huv
  obtain ⟨p₁, hp₁, hv⟩ := key l u p 0 (ENNReal.ofReal d) hu (riemannianEDistOf_self _ _).le hl
    (by rw [zero_add, ← ENNReal.ofReal_mul hc0.le]; exact ENNReal.ofReal_le_ofReal hcd)
  refine ⟨p₁, ?_, hv⟩
  rwa [zero_add, ← ENNReal.ofReal_mul hc0.le] at hp₁

/-- **(X) ⇐ (X-2L)**: `convergenceChartSliceExit_of_stage` over
`convergenceChartSliceExitStage_of_link`. -/
theorem convergenceChartSliceExit_of_link (hL : ConvergenceChartSliceExitLinkStatement.{u}) :
    ConvergenceChartSliceExitStatement.{u} :=
  convergenceChartSliceExit_of_stage (convergenceChartSliceExitStage_of_link hL)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (S-1), (X-2), (ii-b)**: `nashRowLimitCurvatureRadiusFloor'_of_rebase_exitChild`
(J441) with (X) from `convergenceChartSliceExit_of_stage`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_rebase_exitStage
    (hreb : RegularStarBoxSliceStepRebaseStatement.{u})
    (hX2 : ConvergenceChartSliceExitStageStatement.{u})
    (hB : RegularParabolicBallSliceDepthStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_rebase_exitChild hreb
    (convergenceChartSliceExit_of_stage hX2) hB

/-- **B1-iii over (S-1), (X-2L), (ii-b)**: `nashRowLimitCurvatureRadiusFloor'_of_rebase_exitStage`
with (X-2) from `convergenceChartSliceExitStage_of_link`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_rebase_exitLink
    (hreb : RegularStarBoxSliceStepRebaseStatement.{u})
    (hL : ConvergenceChartSliceExitLinkStatement.{u})
    (hB : RegularParabolicBallSliceDepthStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_rebase_exitStage hreb
    (convergenceChartSliceExitStage_of_link hL) hB

end RicciFlow.Bamler.Structure

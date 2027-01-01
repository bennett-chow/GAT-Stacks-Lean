/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsTimeShift

/-! # The worldline child of the glued-map floors over a chart worldline child

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21(a)), for the maps `ψ_k = G.map k` of a gluing core.

`limitRowGlueFloorsWorldline_of_chart` proves `LimitRowGlueFloorsWorldlineStatement E`
(`LimitRowGlueFloorsTimeShift.lean`) over one child,

* `LimitRowGlueFloorsWorldlineChartStatement E` (**chart worldlines**): for a regular chart `c`,
  a chart `c'` of its carrier and a coordinate ball `B(w, 2ε)` inside the chart region of `ℛ*`,
  there is `η > 0` such that, for large `k`, for `q ∈ B(w, ε / 2)` and `|σ| ≤ η` some
  `z'` with `(q.1 + σ, z') ∈ B̄(w, ε)` has `Ψ_k(q.1 + σ, z') = Ψ_k(q)`, where
  `Ψ_k = lrstRead ψ_k p_k c c'` is the space-time read of `ψ_k`.

*Why the maps of the core are not used chartwise.* The core `LimitRowGlueMapsCore` fixes only
the fields of the glued maps (smoothness, `C^∞` convergence of `ψ_k^* g_k` and `ψ_k^* ∂_t`,
injectivity on slices), not a chartwise formula `ψ_k = φ_k ∘ toCarrier_k`; so the worldline
is obtained from the fields, by an integral curve in the chart.

*Assembly.* Each `x₀ ∈ K` has a chart ball (`exists_nhds_chartBall`): a neighbourhood `U` of
`x₀` of chart points of `B(w, ε / 2)` with `B(w, 2ε)` inside the chart region of `ℛ*`. The chart
image `L` of `B̄(w, ε)` is a compact subset of `ℛ*`, and the chart child turns `x ∈ U` into
`x' ∈ L` at time `t(x) + σ` with `ψ_k x' = ψ_k x`. Finitely many `U` cover `K`.

*Why the chart child is true.* Since `c.dim = n` (`limitRowStarDim`) and `Ψ_k^* g_k → g^∞`
(`joint_metric`, order `0`) is uniformly coercive on `B̄(w, 3ε / 2)` for large `k`, the slices
`dΨ_k(σ, ·)` are invertible there and `X_k = (d_zΨ_k)^{-1} ∂_σΨ_k = G_k^{-1} b_k`, with
`G_k` the pulled back metric coefficients and `b_k = lrstTimeCoord …` the mixed coefficients.
By `joint_metric` and `time_vector` at order `1`, `X_k → 0` in `C¹` on `B̄(w, 3ε / 2)`. The
integral curve `γ` of `∂_σ - X_k` from `q` (Picard–Lindelöf) moves `z` by at most
`|σ| sup |X_k| < ε / 2` for `|σ| ≤ η := ε / 4`, so it stays in `B̄(w, ε)`, and
`d/dσ Ψ_k(γ(σ)) = ∂_σΨ_k - d_zΨ_k X_k = 0`, so `Ψ_k ∘ γ` is constant.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The chart worldline child -/

variable (E) in
/-- **Child (chart worldlines).** In the situation of the gluing core, for the maps `ψ_k` of
every core along every subsequence `κ`, every regular chart `c`, every chart `c'` of its carrier
and every coordinate ball `B(w, 2ε)` inside the chart region of `ℛ*`, there is `η > 0` such
that, for large `k`, for `q ∈ B(w, ε / 2)` and `|σ| ≤ η` some `z'` with
`(q.1 + σ, z') ∈ B̄(w, ε)` has `Ψ_k(q.1 + σ, z') = Ψ_k(q)`, `Ψ_k` the space-time read of
`ψ_k`. True by the integral curve of `∂_σ - X_k`, `X_k = (d_zΨ_k)^{-1} ∂_σΨ_k → 0` (see the
module docstring). Size: about 800–1200 lines (the `C¹` convergence of `X_k`, Picard–Lindelöf,
and the chain rule for `Ψ_k ∘ γ` through charts of `M_k`).

*Strength.* This is weaker than "nearly static worldlines": `η` depends on `ε`, and `z'` is
only required to lie in `B̄(w, ε)`, not near `q.2`, so worldlines drifting at bounded speed also
satisfy it. Consumers may use only the stated form. -/
def LimitRowGlueFloorsWorldlineChartStatement : Prop :=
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
      ∀ c : R.flow.RegularChart, ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
      ∀ (w : ℝ × EuclideanSpace ℝ (Fin c.dim)) (ε : ℝ), 0 < ε →
        Metric.ball w (2 * ε) ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) →
        ∃ η : ℝ, 0 < η ∧ ∀ᶠ k in atTop, ∀ q ∈ Metric.ball w (ε / 2), ∀ σ : ℝ, |σ| ≤ η →
          ∃ z' : EuclideanSpace ℝ (Fin c.dim), (q.1 + σ, z') ∈ Metric.closedBall w ε ∧
            lrstRead (G.map k) (Z (φ (κ k))).p c c' (q.1 + σ, z') =
              lrstRead (G.map k) (Z (φ (κ k))).p c c' q

/-! ## The worldline child over the chart child -/

/-- **The worldline child over the chart worldline child** (see the module docstring). -/
theorem limitRowGlueFloorsWorldline_of_chart
    (hW : LimitRowGlueFloorsWorldlineChartStatement.{u} E) :
    LimitRowGlueFloorsWorldlineStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G K hK hKs
  set Star := limitRowStar Z φ R C M a hI hIn hcompat with hStar
  have hloc : ∀ x₀ ∈ Star, ∃ U ∈ 𝓝 x₀, ∃ L : Set R.flow.SpaceTime, IsCompact L ∧ L ⊆ Star ∧
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ k in atTop, ∀ x ∈ U, ∀ σ : ℝ, |σ| ≤ η →
        ∃ x' ∈ L, (x'.time : ℝ) = x.time + σ ∧ G.map k x' = G.map k x := by
    intro x₀ hx₀
    obtain ⟨c, c', hc', w, ε, hε, hball, U, hU, hUq⟩ := exists_nhds_chartBall hZ.2.1 hS hx₀
    obtain ⟨η, hη, hev⟩ :=
      hW Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G c c' hc' w ε hε hball
    set Kb : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Metric.closedBall w ε with hKb
    have hKbs : Kb ⊆ lrstChartRegion₀ c c' Star :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hw : w ∈ lrstChartRegion₀ c c' Star := hball (Metric.mem_ball_self (by linarith))
    have hwt : w.1 ∈ c.times := interior_subset hw.1
    set d₀ := c.toSpaceTime (c'.symm w.2, ⟨w.1, hwt⟩) with hd₀
    set Lr := lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c' '' Kb with hLrdef
    have hrc : ContinuousOn (lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c') Kb :=
      (continuousOn_lrstRead_id c c' d₀).mono fun q hq =>
        ⟨interior_subset (hKbs hq).1, (hKbs hq).2.1⟩
    have hLrc : IsCompact Lr := (isCompact_closedBall w ε).image_of_continuousOn hrc
    have hLrs : Lr ⊆ Star := by
      rintro _ ⟨q, hq, rfl⟩
      exact ((mem_lrstChartRegion₀_iff c c' d₀ _ q).1 (hKbs hq)).2.2
    refine ⟨U, hU, Lr, hLrc, hLrs, η, hη, ?_⟩
    filter_upwards [hev] with k hk
    intro x hx σ hσ
    obtain ⟨q, hqb, hq1, rfl⟩ := hUq x hx
    obtain ⟨z', hz'K, hz'⟩ := hk q hqb σ hσ
    have ht' : q.1 + σ ∈ c.times := interior_subset (hKbs hz'K).1
    refine ⟨c.toSpaceTime (c'.symm z', ⟨q.1 + σ, ht'⟩), ⟨(q.1 + σ, z'), hz'K, ?_⟩, ?_, ?_⟩
    · simp only [lrstRead, ht', ↓reduceDIte, lrstSliceRead]
    · rw [RegularChart.toSpaceTime_time, RegularChart.toSpaceTime_time]
    · simpa only [lrstRead, ht', hq1, ↓reduceDIte, lrstSliceRead] using hz'
  have hloc' := fun x (hx : x ∈ K) => hloc x (hKs hx)
  choose! U hU L hL hLs η hη hev using hloc'
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover U hU
  have hsum : 0 ≤ ∑ x ∈ t, (η x)⁻¹ :=
    Finset.sum_nonneg fun x hx => (inv_pos.2 (hη x (htK x hx))).le
  have hle : ∀ x ∈ t, (∑ x ∈ t, (η x)⁻¹ + 1)⁻¹ ≤ η x := by
    intro x hx
    have hηx := hη x (htK x hx)
    have h1 : (η x)⁻¹ ≤ ∑ x ∈ t, (η x)⁻¹ + 1 := by
      have := Finset.single_le_sum (f := fun y => (η y)⁻¹)
        (fun y hy => (inv_pos.2 (hη y (htK y hy))).le) hx
      linarith
    simpa using inv_anti₀ (inv_pos.2 hηx) h1
  refine ⟨⋃ x ∈ t, L x, t.isCompact_biUnion fun x hx => hL x (htK x hx),
    iUnion₂_subset fun x hx => hLs x (htK x hx), (∑ x ∈ t, (η x)⁻¹ + 1)⁻¹,
    inv_pos.2 (by linarith), ?_⟩
  filter_upwards [(Filter.eventually_all_finset t).2 fun x hx => hev x (htK x hx)] with k hk
  intro x hx σ hσ
  obtain ⟨x₀, hx₀, hxU⟩ := mem_iUnion₂.1 (hcover hx)
  obtain ⟨x', hx', ht', hm⟩ := hk x₀ hx₀ x hxU σ (hσ.trans (hle x₀ hx₀))
  exact ⟨x', mem_iUnion₂.2 ⟨x₀, hx₀, hx'⟩, ht', hm⟩

end RicciFlow.Bamler.Structure

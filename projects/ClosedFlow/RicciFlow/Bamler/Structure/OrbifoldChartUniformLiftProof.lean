/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OrbifoldChartLiftApproxSplit

/-! # Child (L-2) of (L-3): a uniform lifting radius on annuli of an orbifold chart

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.46 (l.1144–1146), chart form
`IsOrbifoldChart4`.

`OrbifoldChartUniformLiftStatement` (`OrbifoldChartLiftApproxSplit.lean`, frozen) is proved here
(`orbifoldChartUniformLift`), with no further children.

*Pointwise step* (`orbifoldChart_exists_nhds_uniformLift`). At `z ≠ 0` in `B(0, r)` where `π` is
open, the local-isometry clause of `IsOrbifoldChart4` gives `U ∋ z` with
`d(π b, π c) = d_h(b, c)` on `U`. With `W = U° ∩ B(0, r)`, openness gives `ε > 0` with
`B(π z, ε) ⊆ π(W)`. For `z' ∈ W` with `d(π z', π z) < ε / 2` and `d(π z', y) < ε / 2`, `y` lies
in `B(π z, ε)`, so `y = π w` with `w ∈ W`, and `d_h(z', w) = d(π z', y)`.

*Compactness* (`orbifoldChartUniformLift`). The annulus `{ρ ≤ |z| ≤ r₅}`, `r₅ = min(r, r₄) / 2`,
is compact; `IsCompact.induction_on` turns the pointwise radii into one radius (the minimum over a
finite cover).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric DifferentialGeometry
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- `ℝ⁴` with its Euclidean structure. -/
local notation "𝔼⁴" => EuclideanSpace ℝ (Fin 4)

/-- **Pointwise lifting radius.** For an orbifold chart `(Γ, h, r, π)` and `z ≠ 0` in `B(0, r)`
at which `π` is open, some neighbourhood `t` of `z` and some `δ > 0` satisfy: for `z' ∈ t`, every
`y` with `d(π z', y) < δ` is `π w` for some `w ∈ B(0, r)` with `d_h(z', w) ≤ d(π z', y)`
(in fact `=`). -/
theorem orbifoldChart_exists_nhds_uniformLift {X : Type} [MetricSpace X] {p : X}
    {Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)} {h : SmoothRiemannianMetric (𝓡 4) 𝔼⁴} {r : ℝ}
    {π : 𝔼⁴ → X} (hch : IsOrbifoldChart4 p Γ h r π) {z : 𝔼⁴} (hz : z ∈ ball (0 : 𝔼⁴) r)
    (hz0 : z ≠ 0) (hop : ∀ U ∈ 𝓝 z, π '' U ∈ 𝓝 (π z)) :
    ∃ t ∈ 𝓝 z, ∃ δ : ℝ, 0 < δ ∧ ∀ z' ∈ t, ∀ y : X, dist (π z') y < δ →
      ∃ w ∈ ball (0 : 𝔼⁴) r, π w = y ∧ (riemannianEDistOf h z' w).toReal ≤ dist (π z') y := by
  obtain ⟨U, hU, hiso⟩ := hch.2.2.2.2.2.2 z hz hz0
  have hW : interior U ∩ ball (0 : 𝔼⁴) r ∈ 𝓝 z :=
    inter_mem (interior_mem_nhds.2 hU) (isOpen_ball.mem_nhds hz)
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 (hop _ hW)
  have hπz : ContinuousAt π z := hch.2.2.1.continuousAt (isOpen_ball.mem_nhds hz)
  refine ⟨interior U ∩ ball (0 : 𝔼⁴) r ∩ π ⁻¹' ball (π z) (ε / 2),
    inter_mem hW (hπz.preimage_mem_nhds (ball_mem_nhds _ (by positivity))), ε / 2,
    by positivity, ?_⟩
  rintro z' ⟨hz'W, hz'b⟩ y hy
  have hyb : y ∈ ball (π z) ε := by
    rw [mem_preimage, mem_ball] at hz'b
    rw [mem_ball]
    have htri := dist_triangle y (π z') (π z)
    rw [dist_comm y (π z')] at htri
    linarith
  obtain ⟨w, hwW, rfl⟩ := hεW hyb
  refine ⟨w, hwW.2, rfl, le_of_eq ?_⟩
  rw [dist_edist, hiso z' (interior_subset hz'W.1) w (interior_subset hwW.1)]

/-- **(L-2) `OrbifoldChartUniformLiftStatement`.** With `r₅ = min(r, r₄) / 2`, the annulus
`{ρ ≤ |z| ≤ r₅}` is compact and avoids `0`; the pointwise radii of
`orbifoldChart_exists_nhds_uniformLift` combine over a finite cover (`IsCompact.induction_on`)
into one radius `δ`. -/
theorem orbifoldChartUniformLift : OrbifoldChartUniformLiftStatement := by
  intro X _ p Γ h r π hch hopen
  obtain ⟨r₄, hr₄, hop⟩ := hopen
  have hr : 0 < r := hch.1
  refine ⟨min r r₄ / 2, by positivity, fun ρ hρ => ?_⟩
  have hKc : IsCompact (closedBall (0 : 𝔼⁴) (min r r₄ / 2) ∩ {z | ρ ≤ ‖z‖}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hmin : min r r₄ / 2 < min r r₄ := by
    have := lt_min hr hr₄
    linarith
  have hPK : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ closedBall (0 : 𝔼⁴) (min r r₄ / 2) ∩ {z | ρ ≤ ‖z‖},
      ∀ y : X, dist (π z) y < δ →
        ∃ w ∈ ball (0 : 𝔼⁴) r, π w = y ∧ (riemannianEDistOf h z w).toReal ≤ dist (π z) y := by
    refine hKc.induction_on (p := fun S => ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, ∀ y : X,
        dist (π z) y < δ →
          ∃ w ∈ ball (0 : 𝔼⁴) r, π w = y ∧ (riemannianEDistOf h z w).toReal ≤ dist (π z) y)
      ⟨1, one_pos, fun z hz => hz.elim⟩ ?_ ?_ ?_
    · rintro S T hST ⟨δ, hδ, hT⟩
      exact ⟨δ, hδ, fun z hz => hT z (hST hz)⟩
    · rintro S T ⟨δ, hδ, hS⟩ ⟨δ', hδ', hT⟩
      refine ⟨min δ δ', lt_min hδ hδ', fun z hz y hy => ?_⟩
      rcases hz with hz | hz
      · exact hS z hz y (hy.trans_le (min_le_left _ _))
      · exact hT z hz y (hy.trans_le (min_le_right _ _))
    · intro z hz
      have hzn : ‖z‖ ≤ min r r₄ / 2 := mem_closedBall_zero_iff.1 hz.1
      have hρz : ρ ≤ ‖z‖ := hz.2
      have hz0 : z ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hρz
        linarith
      have hzr : z ∈ ball (0 : 𝔼⁴) r :=
        mem_ball_zero_iff.2 (hzn.trans_lt (hmin.trans_le (min_le_left _ _)))
      have hz4 : z ∈ ball (0 : 𝔼⁴) r₄ :=
        mem_ball_zero_iff.2 (hzn.trans_lt (hmin.trans_le (min_le_right _ _)))
      obtain ⟨t, ht, δ, hδ, hlift⟩ :=
        orbifoldChart_exists_nhds_uniformLift hch hzr hz0 (hop z hz4 hz0)
      exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, δ, hδ, hlift⟩
  obtain ⟨δ, hδ, hlift⟩ := hPK
  exact ⟨δ, hδ, fun z hρz hz5 y hy => hlift z ⟨mem_closedBall_zero_iff.2 hz5, hρz⟩ y hy⟩

/-- **(L-3) `OrbifoldChartLiftApproxStatement` over (L-3') alone**, (L-2) being proved. -/
theorem orbifoldChartLiftApprox_of_shortChain (hL3 : OrbifoldChartShortChainStatement) :
    OrbifoldChartLiftApproxStatement :=
  orbifoldChartLiftApprox_of_children orbifoldChartUniformLift hL3

end RicciFlow.Bamler.Structure

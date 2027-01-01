/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560CutoffMassMoving
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusClauses
import RicciFlow.Bamler.MetricFlow.RegularChartTimeSlab
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeedBDimFree
import RicciFlow.Bamler.MetricFlow.SupportApproximation
import RicciFlow.Bamler.MetricFlow.PointRepresentationKernel
import RicciFlow.Bamler.Spacetime.FlowBoxBasic

/-! # A compact piece of a worldline lies in one `P*`-neighbourhood

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 15.65 (l.5555): the base
points `z(σ)`, `σ ∈ [σ₁, σ₂]`, of the moving cutoff argument lie in one `P*(x₀; A, -Tm)`.

* `thm1560_chart_kernel_speed_bound`: on a regular chart of an `H`-concentrated, almost always
  intrinsic flow, for chart times `a < b`, `d_{W₁}(δ_{φ_t(p)}, ν_{φ_b(p); t})` is bounded for
  `t ∈ [a, b]` (Bamler II, Proposition 9.16(a), with the slab hypotheses of
  `RegularChart.kernelSpeed_hyps_of_curvDerivNorm_le`).
* `thm1560_exists_pStar_chart`: the points `φ_σ(p)`, `σ ≤ b`, at which this transport distance is
  at most `M` lie in one `P*(x₀; A, -Tm)`: by the triangle inequality through `ν_{φ_b(p); -Tm}`
  and monotonicity under the backward kernels (`wassersteinOnePrimal_kernel_le_dirac`), with
  `d_{W₁}(ν_{x₀;-Tm}, ν_{φ_b(p);-Tm})` finite by `H`-concentration.
* `thm1560WorldlinePStar`: `Thm1560WorldlinePStarStatement`. Near each `σ₀ ∈ [σ₁, σ₂]` the
  worldline is a chart line `σ ↦ φ_σ(p)`, so the two lemmas give one `A` on a neighbourhood;
  compactness of `[σ₁, σ₂]` (`IsCompact.induction_on`) and monotonicity of `P*` in `A` give one
  `A` for the whole piece.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Manifold DifferentialGeometry
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **The kernel speed along a chart line is bounded on a chart slab** (Bamler II, Proposition
9.16(a)). For a regular chart `φ` of an `H`-concentrated, almost always intrinsic flow over a
left-open interval, a chart point `p` and chart times `a < b`, there is `M` with
`d_{W₁}(δ_{φ_t(p)}, ν_{φ_b(p); t}) ≤ M` for every chart time `t ∈ [a, b]`. -/
theorem thm1560_chart_kernel_speed_bound {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {H : ℝ≥0}
    (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic) (φ : F.RegularChart)
    (p : φ.Carrier) {a b : ℝ} (ha : a ∈ φ.times) (hb : b ∈ φ.times) (hab : a < b) :
    ∃ M : ℝ, ∀ (t : ℝ) (ht : t ∈ φ.times), a ≤ t → ∀ htb : t ≤ b,
      wassersteinOnePrimal (Measure.dirac (φ.slice ⟨t, ht⟩ p)).toProbabilityMeasure
        (F.kernelProbability ⟨t, φ.times_subset ht⟩ ⟨b, φ.times_subset hb⟩
          (Subtype.mk_le_mk.2 htb) (φ.slice ⟨b, hb⟩ p)) ≤ ENNReal.ofReal M := by
  obtain ⟨R₀, hR₀, hK₀, -⟩ :=
    Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      (φ.metric b) p (univ_mem : (univ : Set φ.Carrier) ∈ 𝓝 p)
  obtain ⟨C₀, hC₀, hcurv⟩ := φ.exists_curvDerivNorm_le_of_isCompact ha hb hab hK₀
  set Λ := slabDistortion φ.dim C₀ a b with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_slabDistortion hC₀ hab.le
  have hsΛ : 0 < Real.sqrt Λ := Real.sqrt_pos.2 (by linarith)
  set r : ℝ := min (R₀ / Real.sqrt Λ) (1 / Real.sqrt (C₀ + 1)) with hrdef
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrR : r * Real.sqrt Λ ≤ R₀ := (le_div_iff₀ hsΛ).1 (min_le_left _ _)
  have hrC : C₀ ≤ (r ^ 2)⁻¹ := by
    have hr2 : r ^ 2 ≤ 1 / (C₀ + 1) := by
      have h := pow_le_pow_left₀ hr.le (min_le_right _ _ : r ≤ 1 / Real.sqrt (C₀ + 1)) 2
      rwa [div_pow, one_pow, Real.sq_sqrt (show (0 : ℝ) ≤ C₀ + 1 by linarith)] at h
    have h := (le_one_div (pow_pos hr 2) (show (0 : ℝ) < C₀ + 1 by linarith)).1 hr2
    rw [one_div] at h
    linarith
  obtain ⟨hc, hk⟩ := φ.kernelSpeed_hyps_of_curvDerivNorm_le ha hb hab hK₀ hcurv hrR hrC
    (right_mem_Icc.2 hab.le)
  obtain ⟨Ca, hCa, hW⟩ :=
    RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isHConcentrated.{u}
      H ((b - a) / r ^ 2)
  refine ⟨Ca * Real.sqrt (b - a), fun t ht hat htb => ?_⟩
  have hT : b - t ≤ (b - a) / r ^ 2 * r ^ 2 := by
    rw [div_mul_cancel₀ _ (by positivity)]
    linarith
  refine (hW F hI hIl hH hai φ p ⟨t, φ.times_subset ht⟩ ⟨b, φ.times_subset hb⟩ ht hb
    (Subtype.mk_le_mk.2 htb) hr hT hc (fun z hz => hk z ⟨?_, hz.2⟩)).trans ?_
  · have h1 := hz.1
    have e1 : b + -(b - t) = t := by ring
    have e2 : b + -(b - a) = a := by ring
    change z.1 ∈ uIcc b (b + -(b - t)) at h1
    change z.1 ∈ uIcc b (b + -(b - a))
    rw [e1, uIcc_of_ge htb] at h1
    rw [e2, uIcc_of_ge hab.le]
    exact ⟨hat.trans h1.1, h1.2⟩
  · exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hCa.le)

/-- **Chart points with bounded kernel speed lie in one `P*`.** Let `F` be `H`-concentrated, `x₀`
a point with base time `𝔱(x₀) - Tm`, `ψ` a regular chart, `y` a chart point and `b` a chart time
in `[𝔱(x₀) - Tm, 𝔱(x₀)]`. For every `M` there is `A` such that each `φ_σ(y)` with
`𝔱(x₀) - Tm ≤ σ ≤ b` and `d_{W₁}(δ_{ψ_σ(y)}, ν_{ψ_b(y); σ}) ≤ M` lies in `P*(x₀; A, -Tm)`:
`d_{W₁}(ν_{x₀;s}, ν_{ψ_σ(y);s}) ≤ d_{W₁}(ν_{x₀;s}, ν_{ψ_b(y);s}) + M`, and the first term is
finite (`wassersteinOnePrimal_kernel_le_dirac`, `wassersteinOnePrimal_kernel_dirac_ne_top`). -/
theorem thm1560_exists_pStar_chart {I : Set ℝ} {F : MetricFlow.{u} I} {H : ℝ≥0}
    (hH : F.IsHConcentrated H) (x₀ : F.SpaceTime) (Tm : ℝ≥0) (hbase : (x₀.time : ℝ) - Tm ∈ I)
    (ψ : F.RegularChart) (y : ψ.Carrier) {b : ℝ} (hb : b ∈ ψ.times)
    (hbb : (x₀.time : ℝ) - Tm ≤ b) (hb0 : b ≤ x₀.time) (M : ℝ) :
    ∃ A : ℝ≥0, ∀ (σ : ℝ) (hσ : σ ∈ ψ.times) (hσb : σ ≤ b), (x₀.time : ℝ) - Tm ≤ σ →
      wassersteinOnePrimal (Measure.dirac (ψ.slice ⟨σ, hσ⟩ y)).toProbabilityMeasure
        (F.kernelProbability ⟨σ, ψ.times_subset hσ⟩ ⟨b, ψ.times_subset hb⟩
          (Subtype.mk_le_mk.2 hσb) (ψ.slice ⟨b, hb⟩ y)) ≤ ENNReal.ofReal M →
      ψ.toSpaceTime (y, ⟨σ, hσ⟩) ∈ F.parabolicNeighborhood x₀ A Tm 0 hbase := by
  set s : I := ⟨(x₀.time : ℝ) - Tm, hbase⟩ with hs
  set bI : I := ⟨b, ψ.times_subset hb⟩ with hbI
  have hsb : s ≤ bI := hbb
  have hbx : bI ≤ x₀.time := hb0
  set G := wassersteinOnePrimal
    (F.kernelProbability s x₀.time (hsb.trans hbx) x₀.point)
    (F.kernelProbability s bI hsb (ψ.slice ⟨b, hb⟩ y)) with hG
  have hGne : G ≠ (⊤ : ℝ≥0∞) := ne_top_of_le_ne_top
    (F.wassersteinOnePrimal_kernel_dirac_ne_top hH bI x₀.time hbx x₀.point
      (ψ.slice ⟨b, hb⟩ y))
    (F.wassersteinOnePrimal_kernel_le_dirac s bI x₀.time hsb hbx x₀.point (ψ.slice ⟨b, hb⟩ y))
  have hne : G + ENNReal.ofReal M ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.add_ne_top.2 ⟨hGne, ENNReal.ofReal_ne_top⟩
  refine ⟨(G + ENNReal.ofReal M).toNNReal + 1, fun σ hσ hσb hsσ hM => ?_⟩
  set σI : I := ⟨σ, ψ.times_subset hσ⟩ with hσI
  have hsσ' : s ≤ σI := hsσ
  have hσb' : σI ≤ bI := hσb
  refine ⟨hsσ', ?_, ?_⟩
  · change σ ≤ (x₀.time : ℝ) + ((0 : ℝ≥0) : ℝ)
    rw [NNReal.coe_zero, add_zero]
    exact hσb.trans hb0
  · calc
      _ ≤ G + wassersteinOnePrimal (F.kernelProbability s bI hsb (ψ.slice ⟨b, hb⟩ y))
            (F.kernelProbability s σI hsσ' (ψ.slice ⟨σ, hσ⟩ y)) :=
          wassersteinOnePrimal_triangle _ _ _
      _ ≤ G + wassersteinOnePrimal (F.kernelProbability σI bI hσb' (ψ.slice ⟨b, hb⟩ y))
            (Measure.dirac (ψ.slice ⟨σ, hσ⟩ y)).toProbabilityMeasure :=
          add_le_add le_rfl (F.wassersteinOnePrimal_kernel_le_dirac s σI bI hsσ' hσb' _ _)
      _ ≤ G + ENNReal.ofReal M := by
          rw [wassersteinOnePrimal_comm]
          exact add_le_add le_rfl hM
      _ < _ := by
          rw [ENNReal.coe_add, ENNReal.coe_toNNReal hne, ENNReal.coe_one]
          exact ENNReal.lt_add_right hne one_ne_zero

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Thm1560WorldlinePStarStatement`: a compact piece of a worldline lies in one `P*`.** The
limit is `H_n`-concentrated (`CompactnessBounds`) and intrinsic (`thm1560_isIntrinsic`). Near each
`σ₀ ∈ [σ₁, σ₂]` the worldline `z(σ)` is a chart line `σ ↦ ψ_σ(y)` (`IsWorldlineOn`); with the
anchor `b = min (σ₀ + δ/2) σ₂` and a chart time `a < σ₀`, `thm1560_chart_kernel_speed_bound` and
`thm1560_exists_pStar_chart` give one `A` on a neighbourhood of `σ₀` in `[σ₁, σ₂]`. Compactness
(`IsCompact.induction_on`) and `parabolicNeighborhood_mono` give one `A` on `[σ₁, σ₂]`. -/
theorem thm1560WorldlinePStar : Thm1560WorldlinePStarStatement.{u} E := by
  intro _ Y Z _ φ R C hZ hI hIn hcompat z σ₁ σ₂ h1 h2 hσ0 x₀ hx₀ Tm hbase hbσ
  set S := thm1560Spacetime R.flow hI hIn hcompat with hS
  have hH := (hZ.2.2.2.1 ∅ (empty_subset _)).concentrated
  have hai : R.flow.IsAlmostAlwaysIntrinsic := (thm1560_isIntrinsic hZ).isAlmostAlwaysIntrinsic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hZ.2.1]
    intro t ht
    exact ⟨t - 1, mem_Iic.2 (by linarith [mem_Iic.1 ht]), by linarith⟩
  have hsub : Icc σ₁ σ₂ ⊆ S.survivalTimes z := fun σ hσ =>
    (S.ordConnected_survivalTimes z).out h1 h2 hσ
  have hw : S.IsWorldlineOn (S.survivalPoint z) (Icc σ₁ σ₂) :=
    RicciFlow.Geometry.RicciFlowSpacetime.isWorldlineOn_survivalPoint hsub
  refine isCompact_Icc.induction_on (p := fun U => ∃ A : ℝ≥0, ∀ σ ∈ U,
    ((S.survivalPoint z σ : R.flow.regularPart) : R.flow.SpaceTime) ∈
      R.flow.parabolicNeighborhood x₀ A Tm 0 hbase) ?_ ?_ ?_ ?_
  · exact ⟨0, fun σ hσ => hσ.elim⟩
  · rintro s t hst ⟨A, hA⟩
    exact ⟨A, fun σ hσ => hA σ (hst hσ)⟩
  · rintro s t ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨max A B, fun σ hσ => ?_⟩
    rcases hσ with hσ | hσ
    · exact parabolicNeighborhood_mono R.flow x₀ (le_max_left A B) le_rfl le_rfl hbase hbase
        (hA σ hσ)
    · exact parabolicNeighborhood_mono R.flow x₀ (le_max_right A B) le_rfl le_rfl hbase hbase
        (hB σ hσ)
  · intro σ₀ hσ₀
    obtain ⟨_, ⟨ψ, rfl⟩, y, hy⟩ := hw σ₀ hσ₀
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hy
    obtain ⟨hσ₀ψ, -⟩ := hball ⟨Metric.mem_ball_self hδ, hσ₀⟩
    have hσ₀ψ' : σ₀ ∈ ψ.openTimes := hσ₀ψ
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.1 hσ₀ψ'.2
    have ha : σ₀ - ε / 2 ∈ ψ.times := by
      refine hεsub ⟨?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      · rw [hZ.2.1]
        exact mem_Iic.2 (by linarith [hσ₀.2])
    have hbT : min (σ₀ + δ / 2) σ₂ ∈ Icc σ₁ σ₂ :=
      ⟨hσ₀.1.trans (le_min (by linarith) hσ₀.2), min_le_right _ _⟩
    have hbge : σ₀ ≤ min (σ₀ + δ / 2) σ₂ := le_min (by linarith) hσ₀.2
    have hbd : min (σ₀ + δ / 2) σ₂ ∈ Metric.ball σ₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor
      · linarith
      · linarith [min_le_left (σ₀ + δ / 2) σ₂]
    obtain ⟨hbψ, -⟩ := hball ⟨hbd, hbT⟩
    have hbψ' : min (σ₀ + δ / 2) σ₂ ∈ ψ.times := ψ.openTimes_subset hbψ
    have hab : σ₀ - ε / 2 < min (σ₀ + δ / 2) σ₂ := lt_of_lt_of_le (by linarith) hbge
    obtain ⟨M, hM⟩ := thm1560_chart_kernel_speed_bound hI hIl hH hai ψ y ha hbψ' hab
    have hx0 : (x₀.time : ℝ) = 0 := hx₀
    obtain ⟨A, hA⟩ := thm1560_exists_pStar_chart hH x₀ Tm hbase ψ y hbψ'
      (by linarith [hbT.1]) (by linarith [hbT.2]) M
    refine ⟨Icc σ₁ σ₂ ∩ Ioo (max (σ₀ - ε / 2) (σ₀ - δ)) (σ₀ + δ / 2),
      inter_mem_nhdsWithin _ (Ioo_mem_nhds (max_lt (by linarith) (by linarith))
        (by linarith)), A, ?_⟩
    rintro σ ⟨hσT, hσl, hσr⟩
    have hσl1 : σ₀ - ε / 2 < σ := (le_max_left _ _).trans_lt hσl
    have hσl2 : σ₀ - δ < σ := (le_max_right _ _).trans_lt hσl
    have hσd : σ ∈ Metric.ball σ₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    obtain ⟨hσψ, hzσ⟩ := hball ⟨hσd, hσT⟩
    have hσb : σ ≤ min (σ₀ + δ / 2) σ₂ := le_min hσr.le hσT.2
    have hz : ((S.survivalPoint z σ : R.flow.regularPart) : R.flow.SpaceTime) =
        ψ.toSpaceTime (y, ⟨σ, ψ.openTimes_subset hσψ⟩) := congrArg Subtype.val hzσ
    rw [hz]
    exact hA σ _ hσb (by linarith [hσT.1]) (hM σ _ hσl1.le hσb)

end RicciFlow.Bamler.Structure

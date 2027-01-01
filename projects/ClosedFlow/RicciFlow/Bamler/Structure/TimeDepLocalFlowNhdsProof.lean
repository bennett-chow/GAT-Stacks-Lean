/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartGradientFlowLengthBoundProof
import Mathlib.Analysis.ODE.ExistUnique

/-! # (B1) `TimeDepLocalFlowNhdsStatement`: neighbourhood-uniform local existence

Generic time-dependent ODE on a manifold; no Bamler data enters. The proof works in the chart
`φ = extChartAt (𝓡 d) x₀` and splits into three generic children:

* (B1a) `TimeDepPicardNhdsStatement`: Euclidean Picard–Lindelöf for a field `G : ℝ × E → E` that
  is `C¹` at `(e₀, y₀)`, with one existence time `r` for all initial data `(e, y)` near `(e₀, y₀)`
  and solutions staying in a prescribed neighbourhood `U` of `y₀`.
* (B1b) `ChartIntegralCurveTransferStatement`: a coordinate curve `α` in the chart target solving
  the coordinate equation at `t` gives `HasMFDerivAt` of `φ.symm ∘ α` at `t` with velocity `v`.
* (B1c) `CoordFieldContDiffAtStatement`: the coordinate field
  `(s, y) ↦ tangentCoordChange (φ.symm y) x₀ (φ.symm y) (X s (φ.symm y))` is `C¹` at
  `(e₀, φ x₀)` when the section `(s, x) ↦ ⟨x, X s x⟩` is `C¹` at `(e₀, x₀)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Metric
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **(B1a) Euclidean time-dependent Picard–Lindelöf, uniform near `(e₀, y₀)`.** -/
def TimeDepPicardNhdsStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (G : ℝ × E → E)
    (e₀ : ℝ) (y₀ : E) (U : Set E), ContDiffAt ℝ 1 G (e₀, y₀) → U ∈ 𝓝 y₀ →
    ∃ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (e : ℝ) (y : E), dist e e₀ < δ → dist y y₀ < δ →
      ∃ α : ℝ → E, α e = y ∧ ∀ t ∈ Ioo (e - r) (e + r), α t ∈ U ∧ HasDerivAt α (G (t, α t)) t

/-- **(B1b) pointwise chart transfer of an integral curve.** -/
def ChartIntegralCurveTransferStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] (x₀ : M) (v : (x : M) → TangentSpace (𝓡 d) x)
    (α : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ), α t ∈ (extChartAt (𝓡 d) x₀).target →
    HasDerivAt α (tangentCoordChange (𝓡 d) ((extChartAt (𝓡 d) x₀).symm (α t)) x₀
      ((extChartAt (𝓡 d) x₀).symm (α t)) (v ((extChartAt (𝓡 d) x₀).symm (α t)))) t →
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) ((extChartAt (𝓡 d) x₀).symm ∘ α) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v ((extChartAt (𝓡 d) x₀).symm (α t))))

/-- **(B1c) the coordinate field is `C¹`.** -/
def CoordFieldContDiffAtStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] (X : ℝ → (x : M) → TangentSpace (𝓡 d) x) (e₀ : ℝ) (x₀ : M),
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d)) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) 1
      (fun z : ℝ × M => (⟨z.2, X z.1 z.2⟩ : TangentBundle (𝓡 d) M)) (e₀, x₀) →
    ContDiffAt ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      tangentCoordChange (𝓡 d) ((extChartAt (𝓡 d) x₀).symm p.2) x₀
        ((extChartAt (𝓡 d) x₀).symm p.2) (X p.1 ((extChartAt (𝓡 d) x₀).symm p.2)))
      (e₀, extChartAt (𝓡 d) x₀ x₀)

/-- **(B1) over (B1a), (B1b), (B1c).** -/
theorem timeDepLocalFlowNhds_of_children (hA : TimeDepPicardNhdsStatement)
    (hB : ChartIntegralCurveTransferStatement.{u}) (hC : CoordFieldContDiffAtStatement.{u}) :
    TimeDepLocalFlowNhdsStatement.{u} := by
  intro d M _ _ _ _ X a b hX e₀ he₀ x₀
  obtain ⟨δ, hδ, r, hr, hflow⟩ := hA (EuclideanSpace ℝ (Fin d)) _ e₀ (extChartAt (𝓡 d) x₀ x₀)
    (extChartAt (𝓡 d) x₀).target (hC d M X e₀ x₀ (hX e₀ he₀ x₀))
    (extChartAt_target_mem_nhds x₀)
  refine ⟨ball e₀ δ ×ˢ ((extChartAt (𝓡 d) x₀).source ∩
    extChartAt (𝓡 d) x₀ ⁻¹' ball (extChartAt (𝓡 d) x₀ x₀) δ), ?_, r, hr, ?_⟩
  · exact prod_mem_nhds (ball_mem_nhds _ hδ) (inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt x₀).preimage_mem_nhds (ball_mem_nhds _ hδ)))
  · rintro ⟨e, x⟩ ⟨he, hxs, hx⟩
    obtain ⟨α, hα0, hα⟩ := hflow e _ he hx
    refine ⟨(extChartAt (𝓡 d) x₀).symm ∘ α, ?_, fun t ht => ?_⟩
    · simp only [Function.comp_apply, hα0]
      exact (extChartAt (𝓡 d) x₀).left_inv hxs
    · exact hB d M x₀ (X t) α t (hα t ht).1 (hα t ht).2

/-- **(B1a)**: `G` is `K`-Lipschitz on a ball of radius `ρ` about `(e₀, y₀)`; on the box of
radius `c = min ρ ρ' / 2` it is bounded by `L = K ρ + ‖G (e₀, y₀)‖ + 1`, and Mathlib's
Picard–Lindelöf at `t₀ = e`, centre `y₀`, with time `ε = c / (4 L)` applies for every
`|e - e₀| < c / 2`, `|y - y₀| < c / 2`. -/
theorem timeDepPicardNhds : TimeDepPicardNhdsStatement := by
  intro E _ _ _ G e₀ y₀ U hG hU
  obtain ⟨K, s, hs, hl⟩ := hG.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨ρ', hρ', hρU⟩ := Metric.mem_nhds_iff.mp hU
  set c : ℝ := min ρ ρ' / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcρ : c < ρ := by have := min_le_left ρ ρ'; have := lt_min hρ hρ'; linarith
  have hcρ' : c < ρ' := by have := min_le_right ρ ρ'; have := lt_min hρ hρ'; linarith
  set L : ℝ := K * ρ + ‖G (e₀, y₀)‖ + 1 with hL
  have hL1 : 1 ≤ L := by
    have : (0 : ℝ) ≤ K * ρ := by positivity
    have := norm_nonneg (G (e₀, y₀)); linarith
  set ε : ℝ := c / (4 * L) with hε
  have hε0 : 0 < ε := by positivity
  have hLε : L * ε = c / 4 := by rw [hε]; field_simp
  have hεc : ε ≤ c / 4 := by nlinarith
  have hmem : ∀ t y, dist t e₀ ≤ 3 * c / 4 → dist y y₀ ≤ c → (t, y) ∈ ball (e₀, y₀) ρ := by
    intro t y ht hy
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (by linarith) (by linarith)
  have hbd : ∀ p ∈ ball (e₀, y₀) ρ, ‖G p‖ ≤ L := by
    intro p hp
    have h1 := hl.norm_sub_le (hρs hp) (mem_of_mem_nhds hs)
    have h2 : ‖p - (e₀, y₀)‖ ≤ ρ := (mem_ball_iff_norm.mp hp).le
    calc ‖G p‖ ≤ ‖G p - G (e₀, y₀)‖ + ‖G (e₀, y₀)‖ := norm_le_norm_sub_add _ _
      _ ≤ K * ρ + ‖G (e₀, y₀)‖ := by gcongr; exact h1.trans (by gcongr)
      _ ≤ L := by linarith
  refine ⟨c / 2, by positivity, ε, hε0, fun e y he hy => ?_⟩
  have he' : e ∈ Icc (e - ε) (e + ε) := ⟨by linarith, by linarith⟩
  have htime : ∀ t ∈ Icc (e - ε) (e + ε), dist t e₀ ≤ 3 * c / 4 := by
    intro t ht
    have h1 : dist t e ≤ ε := by
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]
    linarith [dist_triangle t e e₀]
  have haN : ((c.toNNReal : NNReal) : ℝ) = c := Real.coe_toNNReal _ hc0.le
  have hrN : (((c / 2).toNNReal : NNReal) : ℝ) = c / 2 := Real.coe_toNNReal _ (by positivity)
  have hLN : ((L.toNNReal : NNReal) : ℝ) = L := Real.coe_toNNReal _ (by linarith)
  have hcb : ∀ x ∈ closedBall y₀ (c.toNNReal : ℝ), dist x y₀ ≤ c := fun x hx => by
    rw [mem_closedBall, haN] at hx; exact hx
  have hPL : IsPicardLindelof (fun t x => G (t, x)) (tmin := e - ε) (tmax := e + ε) ⟨e, he'⟩ y₀
      c.toNNReal (c / 2).toNNReal L.toNNReal K := by
    refine ⟨fun t ht => ?_, fun x hx => ?_, fun t ht x hx => ?_, ?_⟩
    · have h2 : MapsTo (Prod.mk t) (closedBall y₀ (c.toNNReal : ℝ)) (ball (e₀, y₀) ρ) :=
        fun x hx => hmem t x (htime t ht) (hcb x hx)
      have := (hl.mono hρs).comp (LipschitzWith.prodMk_left t).lipschitzOnWith h2
      rw [mul_one] at this
      exact this
    · exact (hl.continuousOn.mono hρs).comp
        (by fun_prop : Continuous fun t : ℝ => (t, x)).continuousOn
        (fun t ht => hmem t x (htime t ht) (hcb x hx))
    · rw [hLN]; exact hbd _ (hmem t x (htime t ht) (hcb x hx))
    · change (L.toNNReal : ℝ) * max (e + ε - e) (e - (e - ε)) ≤ (c.toNNReal : ℝ) - (c / 2).toNNReal
      rw [hLN, haN, hrN, show e + ε - e = ε by ring, show e - (e - ε) = ε by ring, max_self, hLε]
      linarith
  have hy' : y ∈ closedBall y₀ ((c / 2).toNNReal : ℝ) := by
    rw [mem_closedBall, hrN]; exact hy.le
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL hy'
  refine ⟨α.compProj, ?_, fun t ht => ?_⟩
  · change α.compProj ((⟨e, he'⟩ : Icc (e - ε) (e + ε)) : ℝ) = y
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  have htI : t ∈ Icc (e - ε) (e + ε) := Ioo_subset_Icc_self ht
  refine ⟨hρU ?_, ?_⟩
  · have := α.compProj_mem_closedBall hPL.mul_max_le (t := t)
    exact mem_ball.mpr (lt_of_le_of_lt (hcb _ this) hcρ')
  · have hd : HasDerivWithinAt α.compProj (G (t, α.compProj t)) (Icc (e - ε) (e + ε)) t := by
      apply ODE.hasDerivWithinAt_picard_Icc he' hPL.continuousOn_uncurry
        α.continuous_compProj.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hPL.mul_max_le)
        y htI |>.congr_of_mem _ htI
      intro t' ht'
      nth_rw 1 [← hα]
      rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
    exact hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

set_option backward.isDefEq.respectTransparency false in
/-- **(B1b)**: Mathlib's chart argument of `exists_isMIntegralCurveAt_of_contMDiffAt`, at one
time `t`. -/
theorem chartIntegralCurveTransfer : ChartIntegralCurveTransferStatement.{u} := by
  intro d M _ _ _ x₀ v α t hαt h
  set xₜ := (extChartAt (𝓡 d) x₀).symm (α t) with hxₜ
  have hft1 : xₜ ∈ (extChartAt (𝓡 d) x₀).source := (extChartAt (𝓡 d) x₀).map_target hαt
  have hft2 := mem_extChartAt_source (I := 𝓡 d) xₜ
  refine ⟨(continuousAt_extChartAt_symm'' hαt).comp h.continuousAt,
    HasDerivWithinAt.hasFDerivWithinAt ?_⟩
  simp only [mfld_simps, hasDerivWithinAt_univ]
  change HasDerivAt ((extChartAt (𝓡 d) xₜ ∘ (extChartAt (𝓡 d) x₀).symm) ∘ α) (v xₜ) t
  rw [← tangentCoordChange_self (I := 𝓡 d) (x := xₜ) (z := xₜ) (v := v xₜ) hft2,
    ← tangentCoordChange_comp (x := x₀) ⟨⟨hft2, hft1⟩, hft2⟩]
  apply HasFDerivAt.comp_hasDerivAt _ _ h
  apply HasFDerivWithinAt.hasFDerivAt (s := range (𝓡 d)) _ <| by
    rw [ModelWithCorners.range_eq_univ]; exact univ_mem
  rw [← (extChartAt (𝓡 d) x₀).right_inv hαt]
  exact hasFDerivWithinAt_tangentCoordChange ⟨hft1, hft2⟩

set_option backward.isDefEq.respectTransparency false in
/-- **(B1c)**: the second component of the tangent-bundle chart representation of the section. -/
theorem coordFieldContDiffAt : CoordFieldContDiffAtStatement.{u} := by
  intro d M _ _ _ X e₀ x₀ hX
  rw [contMDiffAt_iff] at hX
  have h := hX.2.snd
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
  exact h

/-- **(B1) `TimeDepLocalFlowNhdsStatement`, proved.** -/
theorem timeDepLocalFlowNhds : TimeDepLocalFlowNhdsStatement.{u} :=
  timeDepLocalFlowNhds_of_children timeDepPicardNhds chartIntegralCurveTransfer
    coordFieldContDiffAt

/-- **(FL-b) `ChartGradientFlowUniformStatement`, proved** via (B1) and J638's reduction. -/
theorem chartGradientFlowUniform : ChartGradientFlowUniformStatement.{u} :=
  chartGradientFlowUniform_of_localFlowNhds timeDepLocalFlowNhds

end RicciFlow.Bamler.Structure

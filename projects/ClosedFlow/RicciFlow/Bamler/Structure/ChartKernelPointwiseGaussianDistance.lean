/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartKernelPointwiseGaussianBlowup
import RicciFlow.Analysis.Heat.ChartBlowupSegment
import RicciFlow.Analysis.Heat.BlowUpChartVariance
import RicciFlow.Analysis.Heat.EvolvingLocallySmooth

/-! # The blow-up chart covers the rescaled ball almost isometrically

We prove `ChartBlowupDistanceStatement` (from `ChartKernelPointwiseGaussianBlowup.lean`), the
geometric child of the blow-up in Bamler III, arXiv:2009.03243v2, proof of `Thm_NN_in_limit`
(c), l.5317–5325.

Fix `κ < 1` close to `1`. For `s` near `t` and on a small chart region around `p`, the chart
Gram forms of `g_s` lie between `κ² ‖L ·‖²` (`exists_chartRegion`) and `κ⁻² ‖L ·‖²`
(`exists_chartRegion_upper`). The escape argument keeps `B_{g_s}(p, R√τ)` in the region and
gives `d ≥ κ ‖L (e q - e p)‖`, and the chart segment gives `d ≤ κ⁻¹ ‖L (e q - e p)‖`
(`riemannianEDistOf_le_of_chart_segment`). With `y = L (e q - e p)/√τ` we get
`Φ_τ(y) = q` and `κ ‖y‖ ≤ d/√τ ≤ κ⁻¹ ‖y‖`, `d/√τ < R`, which gives the claim.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.BlowUp
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal NNReal Manifold ContDiff

universe u

namespace RicciFlow.Bamler.Structure

section Upper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The upper chart region.** For a metric family smooth on `[c, d]`, an interior time `t`, an
isometry `L` of the chart Gram form of `g_t` at `p` and `0 < κ < 1`, there are `r, τ > 0` such
that `κ² G^{g_s}_{e⁻¹ z}(w, w) ≤ ‖L w‖²` for `‖L (z - e p)‖ ≤ r` and `|s - t| < τ`. -/
theorem exists_chartRegion_upper {g : ℝ → SmoothRiemannianMetric I M} {c d : ℝ}
    (hcd : c ≤ d) (hg : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) {t : ℝ}
    (hct : c < t) (htd : t < d) (p : M) (L : E ≃L[ℝ] F)
    (hL : ∀ w, ‖L w‖ ^ 2 = chartGramForm (g t) p p w w) {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < 1) :
    ∃ r, 0 < r ∧ ∃ τ, 0 < τ ∧ ∀ s ∈ Ioo (t - τ) (t + τ), ∀ z : E,
      ‖L (z - extChartAt I p p)‖ ≤ r → ∀ w : E,
        κ ^ 2 * chartGramForm (g s) p ((extChartAt I p).symm z) w w ≤ ‖L w‖ ^ 2 := by
  unfold chartGramForm at hL ⊢
  set e := extChartAt I p with he
  have hb : (trivializationAt E (TangentSpace I) p).baseSet ∈ 𝓝 p :=
    (trivializationAt E (TangentSpace I) p).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' p)
  have hslab : Icc c d ×ˢ (trivializationAt E (TangentSpace I) p).baseSet ∈ 𝓝 (t, p) :=
    prod_mem_nhds (Icc_mem_nhds hct htd) hb
  have hcont (i j : Fin (Module.finrank ℝ E)) :
      Tendsto (fun q : ℝ × M => chartGramMatrix (g q.1) p q.2 i j) (𝓝 (t, p))
        (𝓝 (chartGramMatrix (g t) p p i j)) :=
    ((hg.chartGramMatrix_continuousOn_carrier p i j).continuousAt hslab).tendsto
  have hsymm : Tendsto (fun q : ℝ × E => e.symm q.2) (𝓝 (t, e p)) (𝓝 p) := by
    have h := (continuousAt_extChartAt_symm (I := I) p).tendsto.comp
      (continuous_snd.tendsto (t, e p))
    rwa [Function.comp_def, extChartAt_to_inv] at h
  have hmap : Tendsto (fun q : ℝ × E => (q.1, e.symm q.2)) (𝓝 (t, e p)) (𝓝 (t, p)) :=
    (continuous_fst.tendsto (t, e p)).prodMk_nhds hsymm
  have hev : ∀ᶠ q : ℝ × E in 𝓝 (t, e p), ∀ w, κ ^ 2 *
      Matrix.toBilin (chartModelBasis E) (chartGramMatrix (g q.1) p (e.symm q.2)) w w ≤
        ‖L w‖ ^ 2 :=
    eventually_sq_mul_toBilin_le (chartModelBasis E) (fun i j => (hcont i j).comp hmap) L hL
      hκ0 hκ
  obtain ⟨T, hT, U, hU, hTU⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨τ, hτ, hτT⟩ := Metric.mem_nhds_iff.1 hT
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.mem_nhds_iff.1 hU
  set CL := ‖(L.symm : F →L[ℝ] E)‖
  refine ⟨r₀ / (2 * (CL + 1)), div_pos hr₀ (by positivity), τ, hτ, ?_⟩
  intro s hs z hz w
  have hzU : z ∈ U := by
    refine hr₀U ?_
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖z - e p‖ = ‖(L.symm : F →L[ℝ] E) (L (z - e p))‖ := by simp
      _ ≤ CL * ‖L (z - e p)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ CL * (r₀ / (2 * (CL + 1))) := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ < r₀ := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (L.symm : F →L[ℝ] E)]
  have hsT : s ∈ T := hτT (by rw [Real.ball_eq_Ioo]; exact hs)
  exact hTU (show (s, z) ∈ T ×ˢ U from ⟨hsT, hzU⟩) w

end Upper

/-- The arithmetic of the comparison. -/
theorem blowup_distance_arith {κ η R δ N D : ℝ} (hκ : κ = 1 - η) (hη0 : 0 < η)
    (hη : η ≤ 1 / 2) (hηR : η * (R + 1) ≤ 1) (hηδ : 2 * R * η < δ) (hR : 0 < R) (hN : 0 ≤ N)
    (h1 : κ * N ≤ D) (h2 : κ * D ≤ N) (h3 : D < R) : N ≤ R + 1 ∧ |D - N| ≤ δ := by
  subst hκ
  have hNR : (1 - η) * N < R := lt_of_le_of_lt h1 h3
  have hN1 : N ≤ R + 1 := by nlinarith
  have hN2 : N ≤ 2 * R := by nlinarith
  refine ⟨hN1, abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith
  · have hD0 : 0 ≤ D := le_trans (by nlinarith) h1
    nlinarith

/-- **The geometric child is proved.** -/
theorem chartBlowupDistance : ChartBlowupDistanceStatement.{u} := by
  intro m hm M _ _ _ _ _ g J hRF t ht p L hL R δ hδ
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨1, one_pos, fun τ _ _ q hq => ?_⟩
    exfalso
    have h0 : R * Real.sqrt τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hR (Real.sqrt_nonneg _)
    have hq' : riemannianEDistOf (g (t - τ)) p q < ENNReal.ofReal (R * Real.sqrt τ) := hq
    rw [ENNReal.ofReal_of_nonpos h0] at hq'
    exact (ENNReal.not_lt_zero hq')
  set e := extChartAt (𝓡 m) p with he
  -- the constant `κ`
  set η : ℝ := min (1 / 2) (min (1 / (R + 1)) (δ / (4 * (R + 1)))) with hηdef
  have hη0 : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hηR : η * (R + 1) ≤ 1 := by
    have : η ≤ 1 / (R + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  have hηδ : 2 * R * η < δ := by
    have : η ≤ δ / (4 * (R + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  set κ : ℝ := 1 - η with hκdef
  have hκ0 : 0 < κ := by linarith
  have hκ1 : κ < 1 := by linarith
  -- a closed time window inside `J`
  obtain ⟨ε, hε, hεJ⟩ := Metric.mem_nhds_iff.mp ht
  set c := t - ε / 2 with hc
  set d := t + ε / 2 with hd
  have hct : c < t := by rw [hc]; linarith
  have htd : t < d := by rw [hd]; linarith
  have hcd : c ≤ d := (hct.trans htd).le
  have hIJ : Icc c d ⊆ J := fun x hx => hεJ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hc, hd])
  have hsm : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g :=
    (hRF.locallySmooth c (hIJ ⟨le_rfl, hcd⟩) d (hIJ ⟨hcd, le_rfl⟩) hcd).metricFamilySmoothOn hcd
  have hL' : ∀ w, ‖L w‖ ^ 2 = chartGramForm (g t) p p w w := by
    intro w
    rw [hL, inner_eq_chartGramForm (g t) p (mem_chart_source _ p) w, mfderiv_extChartAt_self]
    rfl
  obtain ⟨R₀, hR₀, τ₀, hτ₀, hZ, hlow⟩ :=
    exists_chartRegion hcd hsm hct htd p L hL' hκ0.le hκ1
  obtain ⟨r₂, hr₂, τ₂, hτ₂, hup⟩ :=
    exists_chartRegion_upper hcd hsm hct htd p L hL' hκ0 hκ1
  set ρ := min R₀ r₂ with hρdef
  have hρ : 0 < ρ := lt_min hR₀ hr₂
  have hρ₀ : ρ ≤ R₀ := min_le_left _ _
  have hρ₂ : ρ ≤ r₂ := min_le_right _ _
  refine ⟨min (min τ₀ τ₂) ((κ * ρ / R) ^ 2), lt_min (lt_min hτ₀ hτ₂) (by positivity), ?_⟩
  intro τ hτ hτ₁ q hq
  have hτa : τ < τ₀ := hτ₁.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hτb : τ < τ₂ := hτ₁.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hτc : τ < (κ * ρ / R) ^ 2 := hτ₁.trans_le (min_le_right _ _)
  set s := t - τ with hs
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hsqc : Real.sqrt τ < κ * ρ / R := by
    rw [show κ * ρ / R = Real.sqrt ((κ * ρ / R) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt hτ.le hτc
  have hRs : R * Real.sqrt τ < κ * ρ := by
    have := (lt_div_iff₀' hR).mp hsqc
    linarith
  have hs₀ : s ∈ Ioo (t - τ₀) (t + τ₀) := ⟨by rw [hs]; linarith, by rw [hs]; linarith⟩
  have hs₂ : s ∈ Ioo (t - τ₂) (t + τ₂) := ⟨by rw [hs]; linarith, by rw [hs]; linarith⟩
  -- escape: `q` is in the chart region and `κ ‖L (e q - e p)‖ ≤ d`
  have hZ' : ∀ z, ‖L (z - e p)‖ ≤ ρ → z ∈ e.target := fun z hz => hZ z (hz.trans hρ₀)
  have hG' : ∀ y ∈ e.source, ‖L (e y - e p)‖ ≤ ρ → ∀ v : TangentSpace (𝓡 m) y,
      κ ^ 2 * ‖L (mfderiv (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) e y v)‖ ^ 2 ≤
        (g s).inner y v v :=
    fun y hy hyR v => hlow s hs₀ y hy (hyR.trans hρ₀) v
  have hq' : riemannianEDistOf (g s) p q < ENNReal.ofReal (R * Real.sqrt τ) := hq
  have hd : riemannianEDistOf (g s) p q < ENNReal.ofReal (κ * (ρ - ‖L (e p - e p)‖)) := by
    rw [sub_self, map_zero, norm_zero, sub_zero]
    exact hq'.trans_le (ENNReal.ofReal_le_ofReal hRs.le)
  obtain ⟨hqs, hqρ, hlow'⟩ := riemannianEDistOf_chart_escape (g s) p L hκ0 hZ' hG'
    (mem_extChartAt_source p) hd
  set A := ‖L (e q - e p)‖ with hA
  -- the chart segment: `d ≤ κ⁻¹ ‖L (e q - e p)‖`
  have hseg_norm : ∀ z ∈ segment ℝ (e p) (e q), ‖L (z - e p)‖ ≤ A := by
    intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
  have hseg : segment ℝ (e p) (e q) ⊆ e.target :=
    fun z hz => hZ' z ((hseg_norm z hz).trans hqρ.le)
  have hupper : riemannianEDistOf (g s) p q ≤ ENNReal.ofReal (κ⁻¹ * A) := by
    have h := riemannianEDistOf_le_of_chart_segment (g s) p
      (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) hκ0 hqs hseg
      (fun z hz w => by
        rw [ContinuousLinearEquiv.coe_coe]
        exact hup s hs₂ z (((hseg_norm z hz).trans hqρ.le).trans hρ₂) w)
    simpa only [ContinuousLinearEquiv.coe_coe] using h
  -- real distances
  set D := (riemannianEDistOf (g (t - τ)) p q).toReal with hD
  have hfin : riemannianEDistOf (g s) p q ≠ ⊤ := ne_top_of_lt hq'
  have hD1 : κ * A ≤ D := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hlow'
  have hD2 : D ≤ κ⁻¹ * A := ENNReal.toReal_le_of_le_ofReal (by positivity) hupper
  have hD3 : D < R * Real.sqrt τ := ENNReal.toReal_lt_of_lt_ofReal hq'
  -- the point `y`
  refine ⟨(Real.sqrt τ)⁻¹ • L (e q - e p), ?_, ?_, ?_⟩
  rotate_left
  · -- `Φ_τ(y) = q`
    unfold blowupChart
    rw [ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul,
      mul_inv_cancel₀ hsq.ne', one_smul, add_sub_cancel]
    exact e.left_inv hqs
  all_goals
    have hy : ‖(Real.sqrt τ)⁻¹ • L (e q - e p)‖ = A / Real.sqrt τ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq), inv_mul_eq_div]
    rw [hy]
    have h1 : κ * (A / Real.sqrt τ) ≤ D / Real.sqrt τ := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hD1 hsq.le
    have h2 : κ * (D / Real.sqrt τ) ≤ A / Real.sqrt τ := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hsq.le
      have := mul_le_mul_of_nonneg_left hD2 hκ0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hκ0.ne', one_mul] at this
    have h3 : D / Real.sqrt τ < R := (div_lt_iff₀ hsq).mpr hD3
    have key := blowup_distance_arith hκdef hη0 hη2 hηR hηδ hR (by positivity) h1 h2 h3
  · exact key.2
  · exact key.1

/-- **Headline (universe-polymorphic): pointwise Gaussian asymptotics over the compactness
child alone.** -/
theorem chartKernelPointwiseGaussianU_of_blowupConvergence
    (hK : ChartBlowupGaussianConvergenceStatement.{u}) :
    ChartKernelPointwiseGaussianStatementU.{u} :=
  chartKernelPointwiseGaussianU_of_blowup_children chartBlowupDistance hK

end RicciFlow.Bamler.Structure

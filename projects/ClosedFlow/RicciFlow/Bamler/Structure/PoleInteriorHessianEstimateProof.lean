/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPolePastLaplacianBoundGenSplit
import RicciFlow.Bamler.Structure.CaloricLaplacianInteriorBoundProof
import RicciFlow.Geometry.Operator.Hessian.FamilyRegularity

/-! # (L2) The interior Hessian estimate under `r_Rm ≥ 1`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7129 (proof of
`Lem_improve_rrm_10`, "interior parabolic estimates"). Job J115. We prove
`PoleInteriorHessianEstimateStatement` (`CentredPolePastLaplacianBoundGenSplit.lean:110`, J104)
with no child, by glue. The analytic input is the proved interior standard parabolic estimate at
order two, `Bamler.StdParabolic.stdParabolicInteriorModelAt_two` (Bamler, *Compactness theory
of the space of super Ricci flows*, Inventiones 2023, Lemma 9.15(b), `τ = r²`): if `|Rm| ≤ r⁻²`
and `|u| ≤ A` on `P(x; r, -r²)` for a heat solution `u`, then `|∇²u| ≤ C₂(n) A r⁻²` on
`P(x; r/2, -r²/4)`. The proof follows `caloricLaplacianInteriorBound`
(`CaloricLaplacianInteriorBoundProof.lean`), with a backward-only regular window.

Put `n = dim`, `r = e^{-n²/2}/4 ≤ 1/4`, `C₀ = C₂ r⁻²`.

* **Curvature.** `r_Rm(p, s) ≥ 1` makes `1/2` admissible: `|Rm| ≤ 4` on
  `B(p, s, 1/2) × [s - 1/4, s]` and `|Ric| ≤ 4 n²` there.
* **Balls.** For `t ∈ [s - 1/16, s]`, distance distortion on the slab `[s - 1/8, s]`
  (`ball_subset_of_local_ricci_norm`) gives `B(p, t, r) ⊆ B(p, s, 1/4)`.
* **`t < s`.** `HypB` holds at `(p, t)` with scale `r`, bound `K` and heat interval
  `[s - 1/4, s]`, so `|∇²u|(p, t) ≤ C₂ K r⁻²`.
* **`t = s`.** `t ↦ |∇²u(t)|_{g(t)}(p)` is continuous on `[s - 1/4, s]`
  (`continuousOn_hessNorm_closedWindow`: joint smoothness of `|∇²u|²` within the closed window,
  `contMDiffOn_hessian_norm_sq`), so the bound at earlier times passes to `t = s`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy Bamler.StdParabolic
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Continuity of `t ↦ |∇²u(t)|_{g(t)}(p)` on a closed regular window**, including its ends,
for `u` jointly smooth on `[a, b] × M`: `|∇²u|²` is jointly smooth within `[a, b] × M`
(`contMDiffOn_hessian_norm_sq`, the metric family being smooth on regular times). -/
theorem continuousOn_hessNorm_closedWindow {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (hS : IsSolutionOn S) {a b : ℝ}
    (hab : a < b) (hreg : Icc a b ⊆ D.regular) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Icc a b ×ˢ univ))
    (p : M) :
    ContinuousOn (fun t => hessNorm (S.base.metric t) (u t) p) (Icc a b) := by
  have hg := hS.smoothMetric.metricCLMSection_contMDiffOn (J := Icc a b) hreg
  have hJ : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have h := RicciFlow.Geometry.Metric.Family.contMDiffOn_hessian_norm_sq S.base.metric hJ hg hu
  have h1 := h.continuousOn
  have hmap : ContinuousOn (fun t : ℝ => ((t, p) : ℝ × M)) (Icc a b) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hmaps : MapsTo (fun t : ℝ => ((t, p) : ℝ × M)) (Icc a b) (Icc a b ×ˢ univ) :=
    fun t ht => ⟨ht, mem_univ p⟩
  have hc := h1.comp hmap hmaps
  have hs := hc.sqrt
  refine hs.congr fun t _ => ?_
  rfl

/-- **(L2) `PoleInteriorHessianEstimateStatement`**, proved with `C₀ = C₂ r⁻²`,
`r = caloricLapRadius n`, from `stdParabolicInteriorModelAt_two`. -/
theorem poleInteriorHessianEstimate : PoleInteriorHessianEstimateStatement.{u} E := by
  obtain ⟨C₂, -, h2⟩ := stdParabolicInteriorModelAt_two.{u, uE} (Module.finrank ℝ E)
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  set r : ℝ := caloricLapRadius n with hrdef
  have hr0 : 0 < r := caloricLapRadius_pos n
  have hr4 : r ≤ 1 / 4 := caloricLapRadius_le n
  have hr2p : 0 < r ^ 2 := by positivity
  have hr2 : r ^ 2 ≤ 1 / 16 := by nlinarith
  refine ⟨C₂ * (r ^ 2)⁻¹, ?_⟩
  intro X s p u K hreg hrad hu hdu hK
  have hcar : Icc (s - 1) s ⊆ X.domain.carrier := hreg.trans X.domain.regular_subset
  have hrad' : IsCurvatureRadius X.data.S p s ((1 : ℝ) / 2) :=
    isCurvatureRadius_of_lt X.data.S (r := (1 : ℝ) / 2) (by norm_num)
      (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)) hrad)
  have hRicT : ∀ σ ∈ Icc (s - 1 / 8) s, ∀ y,
      riemannianEDistOf (X.data.S.base.metric s) p y < ENNReal.ofReal (1 / 4) →
        Real.sqrt (normSq0S (X.data.S.base.metric σ) y 2 (X.data.S.ricciAt σ y)) ≤
          4 * n ^ 2 := by
    intro σ hσ y hy
    have hpy : riemannianEDistOf (X.data.S.base.metric s) p y <
        ENNReal.ofReal ((1 : ℝ) / 2) :=
      hy.trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
    have hst : |σ - s| ≤ ((1 : ℝ) / 2) ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [hσ.1, hσ.2]
    have h := sqrt_ricci_le_of_isCurvatureRadius_lap X.data.S (ε := 1) hrad'
      (hcar ⟨by linarith [hσ.1], hσ.2⟩) hst hpy
    rwa [one_pow, div_one] at h
  have hslab : Icc (s - 1 / 8) s ⊆ X.domain.carrier :=
    fun σ hσ => hcar ⟨by linarith [hσ.1], hσ.2⟩
  have hregI : Ioo (s - 1 / 8) s ⊆ X.domain.regular :=
    fun σ hσ => hreg ⟨by linarith [hσ.1], hσ.2.le⟩
  have hsmem : s ∈ Icc (s - 1 / 8) s := ⟨by linarith, le_rfl⟩
  have htds : Real.timeDisplacementSup (s - 1 / 8) s s = 1 / 8 := by
    rw [Real.timeDisplacementSup_eq_max (by linarith),
      show s - 1 / 8 - s = -(1 / 8 : ℝ) by ring, sub_self, abs_zero, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    norm_num
  have hball : ∀ σ ∈ Icc (s - 1 / 16) s, ∀ y,
      riemannianEDistOf (X.data.S.base.metric σ) p y < ENNReal.ofReal r →
        riemannianEDistOf (X.data.S.base.metric s) p y < ENNReal.ofReal (1 / 4) := by
    intro σ hσ y hy
    have h := ball_subset_of_local_ricci_norm X.data.S X.data.isSolution (K := 4 * n ^ 2)
      (R := 1 / 4) (by positivity) p hslab hregI hRicT (t := σ)
      ⟨by linarith [hσ.1], hσ.2⟩ hsmem
    rw [htds] at h
    exact h (show riemannianEDistOf (X.data.S.base.metric σ) p y <
      ENNReal.ofReal (Real.exp (-(4 * n ^ 2 * (1 / 8))) * (1 / 4)) from hy)
  have hab : s - 1 / 4 < s := by linarith
  have hheat := caloricLap_isHeatOn_closed X.data.S hab hu hdu
  have hmain : ∀ t ∈ Icc (s - 1 / 16) s, t < s →
      hessNorm (X.data.S.base.metric t) (u t) p ≤ C₂ * (r ^ 2)⁻¹ * K := by
    intro t ht hts
    have hlow : s - 1 / 4 ≤ t - r ^ 2 := by linarith [ht.1]
    have hwin : uIcc t (t + -r ^ 2) = Icc (t - r ^ 2) t := by
      rw [uIcc_of_ge (by linarith)]
      ring_nf
    have hB : HypB X.data.S (RealTimeInterval.closed (s - 1 / 4) s hab.le) u p t r (r ^ 2)
        K 0 :=
      { r_pos := hr0
        tau_pos := hr2p
        tau_le := le_rfl
        isCompact_closure := isClosed_closure.isCompact
        volume_ge := by simp
        carrier := fun σ hσ => hcar ⟨by linarith [hσ.1, ht.1], by linarith [hσ.2, ht.2]⟩
        regular := fun σ hσ => hreg ⟨by linarith [hσ.1, ht.1], by linarith [hσ.2, ht.2]⟩
        curvature := by
          rintro ⟨σ, w⟩ ⟨hσ, hw⟩
          rw [hwin] at hσ
          have hpw : riemannianEDistOf (X.data.S.base.metric s) p w <
              ENNReal.ofReal ((1 : ℝ) / 2) :=
            (hball t ht w hw).trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
          have hσs : |σ - s| ≤ ((1 : ℝ) / 2) ^ 2 := by
            rw [abs_le]
            constructor <;> linarith [hσ.1, hσ.2, ht.1, ht.2]
          have hbd := hrad'.2 σ (hcar ⟨by linarith [hσ.1, ht.1], by linarith [hσ.2, ht.2]⟩)
            hσs w hpw
          change Real.sqrt (normSq0S (X.data.S.base.metric σ) w 4
            (X.data.S.base.rm04 σ w)) ≤ (r ^ 2)⁻¹
          refine hbd.trans ?_
          rw [show ((1 : ℝ) / 2)⁻¹ ^ 2 = 4 by norm_num, le_inv_comm₀ (by norm_num) hr2p]
          linarith
        heat := hheat
        heat_carrier := fun σ hσ => ⟨hlow.trans hσ.1, hσ.2.trans hts.le⟩
        heat_regular := fun σ hσ => ⟨hlow.trans_lt hσ.1, hσ.2.trans hts⟩
        bound := by
          rintro ⟨σ, w⟩ ⟨hσ, hw⟩
          rw [hwin] at hσ
          exact hK σ ⟨by linarith [hσ.1, ht.1], hσ.2.trans ht.2⟩ w
            ((hball t ht w hw).trans_le (ENNReal.ofReal_le_ofReal (by norm_num))) }
    have hC := h2 E rfl X.data.M X.domain X.data.S X.data.isSolution _ u p t r K 0 hB
      (fun σ hσ => hreg ⟨by linarith [hσ.1, ht.1], by linarith [hσ.2, ht.2]⟩)
      (fun σ hσ => ⟨hlow.trans_lt hσ.1, hσ.2.trans_lt hts⟩)
    have hmin : min (r ^ 2) (r ^ 2 / 4) = r ^ 2 / 4 := min_eq_right (by linarith)
    have hmem : (t, p) ∈ Bamler.StdParabolic.parabolicNbhd X.data.S.base.metric p t (r / 2)
        (-min (r ^ 2) (r ^ 2 / 4)) := by
      refine ⟨?_, ?_⟩
      · rw [hmin, uIcc_of_ge (by linarith)]
        exact ⟨by linarith, le_rfl⟩
      · change riemannianEDistOf (X.data.S.base.metric t) p p < ENNReal.ofReal (r / 2)
        rw [riemannianEDistOf_self]
        exact ENNReal.ofReal_pos.mpr (by positivity)
    have hp := hC.1 rfl (t, p) hmem
    simp only [mul_zero, add_zero, zpow_neg, zpow_natCast, mixedDerivNorm,
      iteratedDeriv_zero] at hp
    have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u t) :=
      caloricLap_slice_contMDiff hu ⟨by linarith [ht.1], ht.2⟩
    rw [funDerivNorm_two_eq_sqrt_normSq_hessTensorAt _ hsm] at hp
    calc hessNorm (X.data.S.base.metric t) (u t) p ≤ C₂ * K * (r ^ 2)⁻¹ := hp
      _ = C₂ * (r ^ 2)⁻¹ * K := by ring
  intro t ht
  rcases ht.2.lt_or_eq with hts | hts
  · exact hmain t ht hts
  · rw [hts]
    have hcont := continuousOn_hessNorm_closedWindow X.data.S X.data.isSolution hab
      (fun σ hσ => hreg ⟨by linarith [hσ.1], hσ.2⟩) hu p
    have hlt : s - 1 / 16 < s := by linarith
    have hcw : ContinuousWithinAt (fun σ => hessNorm (X.data.S.base.metric σ) (u σ) p)
        (Ico (s - 1 / 16) s) s :=
      (hcont s ⟨by linarith, le_rfl⟩).mono (fun σ hσ => ⟨by linarith [hσ.1], hσ.2.le⟩)
    have := right_nhdsWithin_Ico_neBot hlt
    exact le_of_tendsto hcw
      (eventually_nhdsWithin_of_forall fun σ hσ => hmain σ ⟨hσ.1, hσ.2.le⟩ hσ.2)

end RicciFlow.Bamler.Structure

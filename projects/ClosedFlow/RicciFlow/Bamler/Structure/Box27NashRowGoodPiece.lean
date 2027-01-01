/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210ChartVolume
import RicciFlow.Bamler.Structure.Box210ChartPieceMeasure
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionDensity

/-! # The two-sided chart-piece estimate for the distinguished conjugate heat flows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a),
l.5293–5302, with `μ_i` in place of `ν_{x'_i}` (`Thm_more_general_F_limit`, l.670–671), through
Bamler II, Theorem 9.21 (a), (f) in atlas form.

`chartPieceConj_good`: the analogue of `box210ChartPiece` with the distinguished conjugate heat
flows `μ_o` of a `Setting` in place of the conjugate heat kernels, at a fixed time `s` interior to
the limit chart times and non-terminal in every flow. For an atlas member `K`, a compact `Q` of its
chart manifold, a constant `c` and `ε > 0`, for large `k` the stage image `Φ_k(Q)` is measurable,
`(1 - ε) μ_{∞,s}(Φ(Q)) ≤ μ_{k,s}(Φ_k(Q))`, `-log v_k - c` is `μ_{k,s}`-integrable on `Φ_k(Q)` and
`|∫_{Φ_k(Q)} (-log v_k - c) dμ_{k,s} - ∫_{Φ(Q)} (-log v_∞ - c) dμ_{∞,s}| ≤ ε`, with
`v_o = nonterminalDensity` the density of `μ_o` on the regular part.

Proof. The proof of `box210ChartPiece_of_children`, with the densities
`comap_eq_withDensity_nonterminalDensity` (journal Theorem 9.12 (d)) on both sides, the convergence
`v_k ∘ ψ_k → v_∞` of `ConvergenceChart.nonterminalDensity_tendsto` (Theorem 9.21 (f)) on the
compact `{s} × Q`, the positivity `v_∞ > 0` on the regular part
(`nonterminalDensity_pos_of_mem_regularPart`), and the volume line `box210ChartVolume` at the
constant times `s`; `chartPiece_generic` concludes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure

universe u v

attribute [local instance] borelOf

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **The two-sided chart-piece estimate for the distinguished conjugate heat flows.** See the
module docstring. -/
theorem chartPieceConj_good {H : ℝ≥0} (hS : Setting P C J H) (K : ConvergenceChart P C J)
    {s : ℝ} (hs : s ∈ interior K.lim.times) (hsm : ∀ o, ¬ IsGreatest (P o).times s)
    (Q : Set K.lim.Carrier) (hQ : IsCompact Q) (cn : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ hk : s ∈ (P (some k)).times,
      ∃ hkc : s ∈ (K.chart k).times,
        MeasurableSet ((fun p => (K.chart k).slice ⟨s, hkc⟩ (K.toCarrier k p)) '' Q) ∧
        ENNReal.ofReal (1 - ε) *
            ((P none).conjugate.probability ⟨s, K.lim.times_subset (interior_subset hs)⟩ :
              Measure _) (K.lim.slice ⟨s, interior_subset hs⟩ '' Q) ≤
          ((P (some k)).conjugate.probability ⟨s, hk⟩ : Measure _)
            ((fun p => (K.chart k).slice ⟨s, hkc⟩ (K.toCarrier k p)) '' Q) ∧
        IntegrableOn (fun y => -Real.log (nonterminalDensity (hS.ordConnected_times (some k))
            (P (some k)).conjugate ⟨⟨s, hk⟩, y⟩) - cn)
          ((fun p => (K.chart k).slice ⟨s, hkc⟩ (K.toCarrier k p)) '' Q)
          ((P (some k)).conjugate.probability ⟨s, hk⟩ : Measure _) ∧
        |(∫ y in (fun p => (K.chart k).slice ⟨s, hkc⟩ (K.toCarrier k p)) '' Q,
              -Real.log (nonterminalDensity (hS.ordConnected_times (some k))
                (P (some k)).conjugate ⟨⟨s, hk⟩, y⟩) - cn
              ∂((P (some k)).conjugate.probability ⟨s, hk⟩ : Measure _)) -
          ∫ y in K.lim.slice ⟨s, interior_subset hs⟩ '' Q,
              -Real.log (nonterminalDensity (hS.ordConnected_times none)
                (P none).conjugate ⟨⟨s, K.lim.times_subset (interior_subset hs)⟩, y⟩) - cn
              ∂((P none).conjugate.probability ⟨s, K.lim.times_subset (interior_subset hs)⟩ :
                Measure _)| ≤ ε := by
  have hIl : ∀ o, ∀ t ∈ (P o).times, ∃ r ∈ (P o).times, r < t := fun o => by
    rw [(P o).subset.antisymm (hS.fullyDefined o)]
    exact hS.leftOpen o
  have hsT : s ∈ K.lim.times := interior_subset hs
  have hsI : s ∈ (P none).times := K.lim.times_subset hsT
  have hsO : s ∈ K.lim.openTimes :=
    K.lim.mem_openTimes_of_mem_nhds (mem_interior_iff_mem_nhds.1 hs)
  have hacc : IsLeftAccumulationTime (P none).times s :=
    isLeftAccumulationTime_of_leftOpen (hS.ordConnected_times none) (hIl none) hsI
  have := borelSpace_borelOf K.lim.Carrier
  set vol := riemannianVolumeMeasure (𝓡 K.lim.dim) K.lim.Carrier (K.lim.metric s) with hvol
  have : IsLocallyFiniteMeasure vol := riemannianVolumeMeasure_isLocallyFiniteMeasure _
  have hvQ : vol Q ≠ (∞ : ℝ≥0∞) := hQ.measure_lt_top.ne
  have hQm : MeasurableSet Q := hQ.isClosed.measurableSet
  -- the limit density `a = v_∞(φ_∞(·, s))`
  set v0 := nonterminalDensity (hS.ordConnected_times none) (P none).conjugate with hv0
  set a : K.lim.Carrier → ℝ := fun p => v0 (K.lim.toSpaceTime (p, ⟨s, hsT⟩)) with hadef
  have haC : Continuous a :=
    continuous_nonterminalDensity (hS.ordConnected_times none) (P none).conjugate K.lim hsO
      (hsm none)
  have hreg : ∀ p, K.lim.toSpaceTime (p, ⟨s, hsT⟩) ∈ (P none).flow.regularPart :=
    fun p => ⟨K.lim, hsO.2, _, rfl⟩
  have hlater : ∃ r ∈ (P none).times, s < r :=
    (mem_nonterminalTimes_iff.2 ⟨hsI, hsm none⟩).2
  have hapos : ∀ p, 0 < a p := fun p =>
    nonterminalDensity_pos_of_mem_regularPart (P none) (hS.ordConnected_times none) (hreg p)
      (hIl none s hsI) hlater
  obtain ⟨Cb0, hCb0⟩ := hQ.exists_bound_of_continuousOn haC.continuousOn
  set Cb := max Cb0 0 with hCb
  have hCb0' : 0 ≤ Cb := le_max_right _ _
  have haCb : ∀ p ∈ Q, a p ≤ Cb := fun p hp => by
    have h := hCb0 p hp
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_left _ _))
  obtain ⟨D, hD⟩ := hQ.exists_bound_of_continuousOn
    (haC.continuousOn.inv₀ fun p _ => (hapos p).ne')
  set D' := max D 1 with hD'
  have hD'0 : 0 < D' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set c0 := 1 / D' with hc0
  have hc00 : 0 < c0 := by positivity
  have hac0 : ∀ p ∈ Q, c0 ≤ a p := fun p hp => by
    have h := hD p hp
    rw [Real.norm_eq_abs, Pi.inv_apply, abs_of_pos (inv_pos.2 (hapos p))] at h
    have h' : (a p)⁻¹ ≤ D' := h.trans (le_max_left _ _)
    rw [hc0, div_le_iff₀ hD'0]
    have := mul_le_mul_of_nonneg_left h' (hapos p).le
    rwa [mul_inv_cancel₀ (hapos p).ne'] at this
  obtain ⟨M0, hM0⟩ := hQ.exists_bound_of_continuousOn
    (((haC.continuousOn.log fun p _ => (hapos p).ne').neg).sub
      (continuousOn_const (c := cn)))
  set M := max M0 0 with hM
  have hM0' : 0 ≤ M := le_max_right _ _
  set V := vol.real Q with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  -- the tolerances
  set η : ℝ := min 1 (min (ε * c0) (ε / ((Cb + 1 + M) * (V + 1)))) with hη
  have hη0 : 0 < η := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηc : η ≤ ε * c0 := (min_le_right _ _).trans (min_le_left _ _)
  have hηV : η ≤ ε / ((Cb + 1 + M) * (V + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  set δ1 : ℝ := min (min (η / (Cb + 2)) (η * c0 / 2)) (c0 / 2) with hδ1
  have hδ10 : 0 < δ1 := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδ1a : δ1 ≤ η / (Cb + 2) := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1b : δ1 ≤ η * c0 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ1c : δ1 ≤ c0 / 2 := min_le_right _ _
  set δ2 : ℝ := min (η / (Cb + 2)) 1 with hδ2
  have hδ20 : 0 < δ2 := lt_min (by positivity) one_pos
  have hδ2a : δ2 ≤ η / (Cb + 2) := min_le_left _ _
  have hδ21 : δ2 ≤ 1 := min_le_right _ _
  -- `v_k ∘ ψ_k → v_∞` uniformly on `{s} × Q`
  have hQs : IsCompact (({s} : Set ℝ) ×ˢ Q) := isCompact_singleton.prod hQ
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hQs).1
    ((K.nonterminalDensity_tendsto hS).1.mono fun z hz => by
      have hz1 : z.1 = s := mem_singleton_iff.1 (mem_prod.1 hz).1
      change z.1 ∈ interior K.lim.times
      rw [hz1]
      exact hs)
  filter_upwards [K.eventually_embedding, Metric.tendstoUniformlyOn_iff.1 hU δ1 hδ10,
    box210ChartVolume K hs (tendsto_const_nhds : Tendsto (fun _ : ℕ => s) atTop (𝓝 s)) Q hQ
      δ2 hδ20] with k hemb hker hvk
  intro hk
  obtain ⟨ρ, hρm, hρ0, hρ1, hρB⟩ := hvk
  have hkc : s ∈ (K.chart k).times := hemb.1 hsT
  refine ⟨hkc, ?_⟩
  have hkO : s ∈ (K.chart k).openTimes :=
    (K.chart k).mem_openTimes_of_mem_nhds
      (mem_interior_iff_mem_nhds.1 (interior_mono hemb.1 hs))
  have := borelSpace_borelOf (K.chart k).Carrier
  have hψe : IsOpenEmbedding (K.toCarrier k) :=
    .of_continuous_injective_isOpenMap hemb.2.2.contMDiff.continuous hemb.2.1
      hemb.2.2.isOpenMap
  have hacck : IsLeftAccumulationTime (P (some k)).times s :=
    isLeftAccumulationTime_of_leftOpen (hS.ordConnected_times (some k)) (hIl (some k)) hk
  have hΦ : MeasurableEmbedding (K.lim.slice ⟨s, hsT⟩) :=
    K.lim.measurableEmbedding_slice_of_leftAccumulation ⟨s, hsT⟩ hacc
  have hslk : MeasurableEmbedding ((K.chart k).slice ⟨s, hkc⟩) :=
    (K.chart k).measurableEmbedding_slice_of_leftAccumulation ⟨s, hkc⟩ hacck
  have hΦk : MeasurableEmbedding fun p => (K.chart k).slice ⟨s, hkc⟩ (K.toCarrier k p) :=
    hslk.comp hψe.measurableEmbedding
  -- the stage density read on the limit chart
  set vk := nonterminalDensity (hS.ordConnected_times (some k)) (P (some k)).conjugate with hvk'
  set κ : (K.chart k).Carrier → ℝ := fun y =>
    vk ((K.chart k).toSpaceTime (y, ⟨s, hkc⟩)) with hκ
  have hκc : Continuous κ :=
    continuous_nonterminalDensity (hS.ordConnected_times (some k)) (P (some k)).conjugate
      (K.chart k) hkO (hsm (some k))
  have hκ0 : ∀ y, 0 ≤ κ y := fun y => nonterminalDensity_nonneg _ _ _
  set Kk : K.lim.Carrier → ℝ := fun p => κ (K.toCarrier k p) with hKk
  have hKkc : Continuous Kk := hκc.comp hψe.continuous
  have hkp : ∀ p ∈ Q, |Kk p - a p| < δ1 := fun p hp => by
    have h := hker (s, p) ⟨rfl, hp⟩
    have e1 : pullFun (K.chart k) (K.toCarrier k) vk (s, p) = Kk p := dite_eq_left hkc
    have e2 : pullFun K.lim id v0 (s, p) = a p := dite_eq_left hsT
    rw [e1, e2, Real.dist_eq, abs_sub_comm] at h
    exact h
  have hKklow : ∀ p ∈ Q, c0 / 2 ≤ Kk p := fun p hp => by
    have h1 := (abs_lt.1 (hkp p hp)).1
    linarith [hac0 p hp]
  -- the two density identities on the subsets of `Q`
  have hν : ∀ B ⊆ Q, MeasurableSet B →
      ((P none).conjugate.probability ⟨s, hsI⟩ : Measure _) (K.lim.slice ⟨s, hsT⟩ '' B) =
        ∫⁻ x in B, ENNReal.ofReal (a x) ∂vol := by
    intro B _ hB
    have hc := comap_eq_withDensity_nonterminalDensity (hS.ordConnected_times none)
      (P none).conjugate K.lim hsO (hsm none)
    rw [← hΦ.comap_apply]
    exact (congrArg (fun m : Measure K.lim.Carrier => m B) hc).trans (withDensity_apply _ hB)
  have hνk : ∀ B ⊆ Q, MeasurableSet B →
      ((P (some k)).conjugate.probability ⟨s, hk⟩ : Measure _)
          ((fun p => (K.chart k).slice ⟨s, hkc⟩ (K.toCarrier k p)) '' B) =
        ∫⁻ x in B, ENNReal.ofReal (Kk x * ρ x) ∂vol := by
    intro B hBQ hB
    have hc := comap_eq_withDensity_nonterminalDensity (hS.ordConnected_times (some k))
      (P (some k)).conjugate (K.chart k) hkO (hsm (some k))
    have hψB : MeasurableSet (K.toCarrier k '' B) :=
      hψe.measurableEmbedding.measurableSet_image.2 hB
    rw [← image_image ((K.chart k).slice ⟨s, hkc⟩) (K.toCarrier k) B, ← hslk.comap_apply,
      (congrArg (fun m : Measure (K.chart k).Carrier => m (K.toCarrier k '' B)) hc).trans
        (withDensity_apply _ hψB),
      hρB B hBQ hB (fun y => ENNReal.ofReal (κ y))
        (ENNReal.measurable_ofReal.comp hκc.measurable)]
    refine setLIntegral_congr_fun hB fun p _ => ?_
    exact (ENNReal.ofReal_mul (hκ0 _)).symm
  -- the pointwise estimates on `Q`
  have hakη : ∀ p ∈ Q, |Kk p * ρ p - a p| ≤ η := fun p hp => by
    have hρ2 : ρ p ≤ 2 := by linarith [(abs_le.1 (hρ1 p hp)).2]
    have e1 : |Kk p - a p| * ρ p ≤ δ1 * 2 :=
      mul_le_mul (hkp p hp).le hρ2 (hρ0 p) hδ10.le
    have e2 : a p * |ρ p - 1| ≤ Cb * δ2 :=
      mul_le_mul (haCb p hp) (hρ1 p hp) (abs_nonneg _) hCb0'
    have e3 : δ1 * 2 + Cb * δ2 ≤ η := by
      have h1 : δ1 * 2 + Cb * δ2 ≤ η / (Cb + 2) * 2 + Cb * (η / (Cb + 2)) := by
        gcongr
      have h2 : η / (Cb + 2) * 2 + Cb * (η / (Cb + 2)) = η := by
        field_simp
        ring
      linarith
    rw [show Kk p * ρ p - a p = (Kk p - a p) * ρ p + a p * (ρ p - 1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hρ0 p), abs_of_pos (hapos p)]
    linarith
  have hlow : ∀ p ∈ Q, (1 - ε) * a p ≤ Kk p * ρ p := fun p hp => by
    have h1 := (abs_le.1 (hakη p hp)).1
    have h2 : ε * c0 ≤ ε * a p := mul_le_mul_of_nonneg_left (hac0 p hp) hε.le
    nlinarith
  set fk : (P (some k)).flow.Slice ⟨s, hk⟩ → ℝ := fun y =>
    -Real.log (vk ⟨⟨s, hk⟩, y⟩) - cn with hfk
  set f : (P none).flow.Slice ⟨s, hsI⟩ → ℝ := fun y => -Real.log (v0 ⟨⟨s, hsI⟩, y⟩) - cn
    with hf
  have hfη : ∀ p ∈ Q, |fk ((fun p => (K.chart k).slice ⟨s, hkc⟩ (K.toCarrier k p)) p) -
      f (K.lim.slice ⟨s, hsT⟩ p)| ≤ η := by
    intro p hp
    change |(-Real.log (Kk p) - cn) - (-Real.log (a p) - cn)| ≤ η
    rw [show (-Real.log (Kk p) - cn) - (-Real.log (a p) - cn) =
      -(Real.log (Kk p) - Real.log (a p)) by ring, abs_neg]
    refine (abs_log_sub_log_le_of_le (by positivity) (hKklow p hp)
      (by linarith [hac0 p hp])).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hkp p hp]
  have hfM : ∀ p ∈ Q, |f (K.lim.slice ⟨s, hsT⟩ p)| ≤ M := by
    intro p hp
    have h := hM0 p hp
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hfm : AEStronglyMeasurable (fun p => f (K.lim.slice ⟨s, hsT⟩ p)) (vol.restrict Q) :=
    ((haC.measurable.log.neg).sub_const cn).aestronglyMeasurable
  have hfkm : AEStronglyMeasurable
      (fun p => fk ((fun p => (K.chart k).slice ⟨s, hkc⟩ (K.toCarrier k p)) p))
      (vol.restrict Q) :=
    ((hKkc.measurable.log.neg).sub_const cn).aestronglyMeasurable
  obtain ⟨h1, h2, h3⟩ := chartPiece_generic vol hQm hvQ
    ((P none).conjugate.probability ⟨s, hsI⟩ : Measure _)
    ((P (some k)).conjugate.probability ⟨s, hk⟩ : Measure _) hΦ hΦk haC.measurable
    (hKkc.measurable.mul hρm) hν hνk hfm hfkm hη0.le (fun p _ => (hapos p).le)
    (fun p _ => mul_nonneg (hκ0 _) (hρ0 p)) haCb hlow hakη hfM hfη
  refine ⟨hΦk.measurableSet_image.2 hQm, h1, h2, h3.trans ?_⟩
  have hE : η * ((Cb + 1 + M) * (V + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 hηV
  have hstep : η * (Cb + η) + M * η ≤ η * (Cb + 1 + M) := by nlinarith
  calc (η * (Cb + η) + M * η) * V ≤ η * (Cb + 1 + M) * V :=
        mul_le_mul_of_nonneg_right hstep hV0
    _ ≤ η * (Cb + 1 + M) * (V + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ ε := by linarith

end RicciFlow.Bamler.Structure

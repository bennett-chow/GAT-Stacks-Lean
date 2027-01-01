/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210BoundsLimitChart
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionDensity

/-! # The Fatou direction on one chart piece, for the distinguished conjugate heat flows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a),
l.5285–5291, with `ν_{x'_∞} = μ_∞` (l.646–648, l.669–670), through Bamler II, Theorem 9.21 (a)
in atlas form.

`chartPieceConj_lintegral_le`: the analogue of `chartPiece_lintegral_le` with the distinguished
conjugate heat flows `μ_o` of a `Setting` in place of the conjugate heat kernels, at a fixed
non-terminal time `s` interior to the limit chart times. For an atlas member `K`, a compact `Q`
of its chart manifold, a continuous `ψ`, a constant `c` and `ε > 0`, for large `k` the stage
image `Φ_k(Q)` is measurable and
`∫_{Φ(Q)} ψ(-log v_∞ - c) dμ_{∞,s} ≤ ∫_{Φ_k(Q)} ψ(-log v_k - c) dμ_{k,s} + ε`,
with `v_o = nonterminalDensity` the density of `μ_o` on the regular part.

Proof. The proof of `chartPiece_lintegral_le`, with the densities
`comap_eq_withDensity_nonterminalDensity` (journal Theorem 9.12 (d)) on both sides, the
convergence `v_k ∘ ψ_k → v_∞` of `ConvergenceChart.nonterminalDensity_tendsto` (Theorem 9.21 (f))
on the compact `{s} × Q`, the positivity `v_∞ > 0` on the regular part
(`nonterminalDensity_pos_of_mem_regularPart`), and the one-sided volume child at the constant
times `s`.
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

/-- **The Fatou direction on one chart piece, for the distinguished conjugate heat flows.** See
the module docstring. -/
theorem chartPieceConj_lintegral_le (hVol : Box210ChartVolumeLowerStatement.{u, v}) {H : ℝ≥0}
    (hS : Setting P C J H) (K : ConvergenceChart P C J) {s : ℝ}
    (hs : s ∈ interior K.lim.times) (hsm : ∀ o, ¬ IsGreatest (P o).times s)
    (Q : Set K.lim.Carrier) (hQ : IsCompact Q) (ψ : ℝ → ℝ) (hψ : Continuous ψ) (cn : ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ hk : s ∈ (P (some k)).times,
      ∃ hkc : s ∈ (K.chart k).times,
        MeasurableSet ((fun p => (K.chart k).slice ⟨s, hkc⟩ (K.toCarrier k p)) '' Q) ∧
        ∫⁻ y in K.lim.slice ⟨s, interior_subset hs⟩ '' Q,
            ENNReal.ofReal (ψ (-Real.log (nonterminalDensity (hS.ordConnected_times none)
              (P none).conjugate ⟨⟨s, K.lim.times_subset (interior_subset hs)⟩, y⟩) - cn))
            ∂((P none).conjugate.probability ⟨s, K.lim.times_subset (interior_subset hs)⟩ :
              Measure _) ≤
          ∫⁻ y in (fun p => (K.chart k).slice ⟨s, hkc⟩ (K.toCarrier k p)) '' Q,
              ENNReal.ofReal (ψ (-Real.log (nonterminalDensity (hS.ordConnected_times (some k))
                (P (some k)).conjugate ⟨⟨s, hk⟩, y⟩) - cn))
              ∂((P (some k)).conjugate.probability ⟨s, hk⟩ : Measure _) +
            ENNReal.ofReal ε := by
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
  -- the integrand as a function of the density
  set h : ℝ → ℝ := fun z => z * ψ (-Real.log z - cn) with hhdef
  set S : Set ℝ := Icc (c0 / 2) (Cb + 1) with hSdef
  have hS0 : ∀ z ∈ S, z ≠ 0 := fun z hz => by
    have := hz.1
    exact (lt_of_lt_of_le (by positivity) this).ne'
  have hhc : ContinuousOn h S :=
    continuousOn_id.mul (hψ.comp_continuousOn
      (((Real.continuousOn_log.mono fun z hz => hS0 z hz).neg).sub continuousOn_const))
  have hha : ContinuousOn (fun p => h (a p)) Q :=
    hhc.comp haC.continuousOn fun p hp =>
      ⟨by linarith [hac0 p hp], by linarith [haCb p hp]⟩
  obtain ⟨Mh0, hMh0⟩ := hQ.exists_bound_of_continuousOn hha
  set Mh := max Mh0 0 with hMh
  have hMh0' : 0 ≤ Mh := le_max_right _ _
  have hhaM : ∀ p ∈ Q, h (a p) ≤ Mh := fun p hp => by
    have h1 := hMh0 p hp
    rw [Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
  set V := vol.real Q with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hVe : vol Q = ENNReal.ofReal V := (ofReal_measureReal hvQ).symm
  -- the tolerances
  set η : ℝ := min 1 (ε / (2 * (V + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηV : η * V ≤ ε / 2 := by
    have h1 : η * (2 * (V + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  set X : ℝ := (Mh + 1) * V with hX
  have hX0 : 0 ≤ X := by positivity
  set δ : ℝ := min (1 / 2) (ε / (2 * (X + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδX : δ * X ≤ ε / 2 := by
    have h1 : δ * (2 * (X + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  obtain ⟨δu, hδu0, hδu⟩ :=
    Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hhc) η hη0
  set δ1 : ℝ := min δu (min (c0 / 2) 1) with hδ1def
  have hδ10 : 0 < δ1 := lt_min hδu0 (lt_min (by positivity) one_pos)
  -- `v_k ∘ ψ_k → v_∞` uniformly on `{s} × Q`
  have hQs : IsCompact (({s} : Set ℝ) ×ˢ Q) := isCompact_singleton.prod hQ
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hQs).1
    ((K.nonterminalDensity_tendsto hS).1.mono fun z hz => by
      have hz1 : z.1 = s := mem_singleton_iff.1 (mem_prod.1 hz).1
      change z.1 ∈ interior K.lim.times
      rw [hz1]
      exact hs)
  filter_upwards [K.eventually_embedding, Metric.tendstoUniformlyOn_iff.1 hU δ1 hδ10,
    hVol K hs (tendsto_const_nhds : Tendsto (fun _ : ℕ => s) atTop (𝓝 s)) Q hQ δ hδ0]
    with k hemb hker hvk
  intro hk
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
  refine ⟨hΦk.measurableSet_image.2 hQm, ?_⟩
  -- the stage density
  set vk := nonterminalDensity (hS.ordConnected_times (some k)) (P (some k)).conjugate with hvk'
  set κ : (K.chart k).Carrier → ℝ := fun y =>
    vk ((K.chart k).toSpaceTime (y, ⟨s, hkc⟩)) with hκ
  have hκc : Continuous κ :=
    continuous_nonterminalDensity (hS.ordConnected_times (some k)) (P (some k)).conjugate
      (K.chart k) hkO (hsm (some k))
  have hκ0 : ∀ y, 0 ≤ κ y := fun y => nonterminalDensity_nonneg _ _ _
  set Kk : K.lim.Carrier → ℝ := fun p => κ (K.toCarrier k p) with hKk
  have hkp : ∀ p ∈ Q, |Kk p - a p| < δ1 := fun p hp => by
    have h := hker (s, p) ⟨rfl, hp⟩
    have e1 : pullFun (K.chart k) (K.toCarrier k) vk (s, p) = Kk p := dite_eq_left hkc
    have e2 : pullFun K.lim id v0 (s, p) = a p := dite_eq_left hsT
    rw [e1, e2, Real.dist_eq, abs_sub_comm] at h
    exact h
  -- the pointwise comparison on `Q`
  have hKS : ∀ p ∈ Q, Kk p ∈ S := fun p hp => by
    have h1 := abs_lt.1 (hkp p hp)
    have h2 : δ1 ≤ c0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : δ1 ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hac0 p hp], by linarith [haCb p hp]⟩
  have haS : ∀ p ∈ Q, a p ∈ S := fun p hp =>
    ⟨by linarith [hac0 p hp], by linarith [haCb p hp]⟩
  have hhη : ∀ p ∈ Q, |h (Kk p) - h (a p)| < η := fun p hp => by
    have := hδu _ (hKS p hp) _ (haS p hp)
      (by rw [Real.dist_eq]; exact (hkp p hp).trans_le (min_le_left _ _))
    rwa [Real.dist_eq] at this
  set w' : (K.chart k).Carrier → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (κ y) * ENNReal.ofReal (ψ (-Real.log (κ y) - cn)) with hw'
  have hw'm : Measurable w' :=
    hκc.measurable.ennreal_ofReal.mul
      ((hψ.measurable.comp ((hκc.measurable.log.neg).sub_const cn)).ennreal_ofReal)
  have hw'h : ∀ p, w' (K.toCarrier k p) = ENNReal.ofReal (h (Kk p)) := fun p =>
    (ENNReal.ofReal_mul (hκ0 _)).symm
  -- the limit side, read on `Q`
  have hν : ∀ B ⊆ Q, MeasurableSet B →
      ((P none).conjugate.probability ⟨s, hsI⟩ : Measure _) (K.lim.slice ⟨s, hsT⟩ '' B) =
        ∫⁻ x in B, ENNReal.ofReal (a x) ∂vol := by
    intro B _ hB
    have hc := comap_eq_withDensity_nonterminalDensity (hS.ordConnected_times none)
      (P none).conjugate K.lim hsO (hsm none)
    rw [← hΦ.comap_apply]
    exact (congrArg (fun m : Measure K.lim.Carrier => m B) hc).trans (withDensity_apply _ hB)
  have hL : ∫⁻ y in K.lim.slice ⟨s, hsT⟩ '' Q,
      ENNReal.ofReal (ψ (-Real.log (v0 ⟨⟨s, hsI⟩, y⟩) - cn))
        ∂((P none).conjugate.probability ⟨s, hsI⟩ : Measure _) =
      ∫⁻ p in Q, ENNReal.ofReal (h (a p)) ∂vol := by
    rw [setLIntegral_image_eq_of_density vol hQm _ hΦ haC.measurable hν]
    refine lintegral_congr fun p => ?_
    exact (ENNReal.ofReal_mul (hapos p).le).symm
  -- the stage side, read on `ψ_k(Q)`
  have hψQ : MeasurableSet (K.toCarrier k '' Q) :=
    hψe.measurableEmbedding.measurableSet_image.2 hQm
  have hνk : ∀ B ⊆ K.toCarrier k '' Q, MeasurableSet B →
      ((P (some k)).conjugate.probability ⟨s, hk⟩ : Measure _)
          ((K.chart k).slice ⟨s, hkc⟩ '' B) =
        ∫⁻ y in B, ENNReal.ofReal (κ y)
          ∂riemannianVolumeMeasure (𝓡 (K.chart k).dim) (K.chart k).Carrier
            ((K.chart k).metric s) := by
    intro B _ hB
    have hc := comap_eq_withDensity_nonterminalDensity (hS.ordConnected_times (some k))
      (P (some k)).conjugate (K.chart k) hkO (hsm (some k))
    rw [← hslk.comap_apply]
    exact (congrArg (fun m : Measure (K.chart k).Carrier => m B) hc).trans
      (withDensity_apply _ hB)
  have hR : ∫⁻ y in (fun p => (K.chart k).slice ⟨s, hkc⟩ (K.toCarrier k p)) '' Q,
      ENNReal.ofReal (ψ (-Real.log (vk ⟨⟨s, hk⟩, y⟩) - cn))
        ∂((P (some k)).conjugate.probability ⟨s, hk⟩ : Measure _) =
      ∫⁻ y in K.toCarrier k '' Q, w' y
        ∂riemannianVolumeMeasure (𝓡 (K.chart k).dim) (K.chart k).Carrier
          ((K.chart k).metric s) := by
    rw [← image_image ((K.chart k).slice ⟨s, hkc⟩) (K.toCarrier k) Q,
      setLIntegral_image_eq_of_density _ hψQ _ hslk hκc.measurable hνk]
    rfl
  have hvk' := hvk w' hw'm
  -- the comparison
  set Hk := ∫⁻ p in Q, w' (K.toCarrier k p) ∂vol with hHk
  have hA : ∫⁻ p in Q, ENNReal.ofReal (h (a p)) ∂vol ≤ Hk + ENNReal.ofReal η * vol Q := by
    rw [← setLIntegral_const, ← lintegral_add_right _ measurable_const]
    refine lintegral_mono_ae ((ae_restrict_iff' hQm).2 (Eventually.of_forall fun p hp => ?_))
    rw [hw'h p]
    refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_add_le)
    linarith [(abs_lt.1 (hhη p hp)).1]
  have hHkb : Hk ≤ ENNReal.ofReal (Mh + 1) * vol Q := by
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ((ae_restrict_iff' hQm).2 (Eventually.of_forall fun p hp => ?_))
    rw [hw'h p]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [(abs_lt.1 (hhη p hp)).2, hhaM p hp, hη1]
  have hsplit : Hk = ENNReal.ofReal (1 - δ) * Hk + ENNReal.ofReal δ * Hk := by
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hδ0.le, sub_add_cancel,
      ENNReal.ofReal_one, one_mul]
  have htail : ENNReal.ofReal δ * (ENNReal.ofReal (Mh + 1) * vol Q) +
      ENNReal.ofReal η * vol Q ≤ ENNReal.ofReal ε := by
    rw [hVe, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hδ0.le,
      ← ENNReal.ofReal_mul hη0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hX]
    linarith
  rw [hL, hR]
  calc ∫⁻ p in Q, ENNReal.ofReal (h (a p)) ∂vol
      ≤ Hk + ENNReal.ofReal η * vol Q := hA
    _ = ENNReal.ofReal (1 - δ) * Hk + ENNReal.ofReal δ * Hk + ENNReal.ofReal η * vol Q := by
        rw [← hsplit]
    _ ≤ (∫⁻ y in K.toCarrier k '' Q, w' y
          ∂riemannianVolumeMeasure (𝓡 (K.chart k).dim) (K.chart k).Carrier
            ((K.chart k).metric s)) +
        (ENNReal.ofReal δ * (ENNReal.ofReal (Mh + 1) * vol Q) + ENNReal.ofReal η * vol Q) := by
        rw [add_assoc]
        gcongr
    _ ≤ _ := by gcongr

end RicciFlow.Bamler.Structure

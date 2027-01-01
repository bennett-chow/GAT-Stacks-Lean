/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210BoundsLimitPiece

/-! # The Fatou direction on one chart piece

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a),
l.5285–5291, with Bamler II, Theorem 9.21 (a), (e) in atlas form.

`chartPiece_lintegral_le`: for an atlas member `K`, a compact `Q` of its chart manifold, a
continuous `ψ` and `ε > 0`, for large `k` the stage image `Φ_k(Q)` is measurable and
`∫_{Φ(Q)} ψ(f_∞) dν ≤ ∫_{Φ_k(Q)} ψ(f_k) dν_k + ε`, over `Box210ChartVolumeLowerStatement`.
See `Box210BoundsLimitPiece.lean` for the proof outline.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure

universe u v

attribute [local instance] borelOf

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **The Fatou direction on one chart piece.** See the module docstring. -/
theorem chartPiece_lintegral_le (hVol : Box210ChartVolumeLowerStatement.{u, v}) {H : ℝ≥0}
    (hS : Setting P C J H) (K : ConvergenceChart P C J) (n : ℕ)
    (xInf : (P none).flow.SpaceTime) (xs : ∀ k, (P (some k)).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (τ : ℝ) (hτ : 0 < τ) (hs : (xInf.time : ℝ) - τ ∈ interior K.lim.times)
    (Q : Set K.lim.Carrier) (hQ : IsCompact Q) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ hk : 0 < τ ∧ ((xs k).time : ℝ) - τ ∈ (P (some k)).times,
      ∃ hkc : ((xs k).time : ℝ) - τ ∈ (K.chart k).times,
        MeasurableSet ((fun p => (K.chart k).slice ⟨_, hkc⟩ (K.toCarrier k p)) '' Q) ∧
        ∫⁻ y in K.lim.slice ⟨_, interior_subset hs⟩ '' Q,
            ENNReal.ofReal (ψ (nashIntegrand (P none).flow n xInf τ
              ⟨hτ, K.lim.times_subset (interior_subset hs)⟩ y))
            ∂nashBaseMeasure (P none).flow xInf τ
              ⟨hτ, K.lim.times_subset (interior_subset hs)⟩ ≤
          ∫⁻ y in (fun p => (K.chart k).slice ⟨_, hkc⟩ (K.toCarrier k p)) '' Q,
              ENNReal.ofReal (ψ (nashIntegrand (P (some k)).flow n (xs k) τ hk y))
              ∂nashBaseMeasure (P (some k)).flow (xs k) τ hk +
            ENNReal.ofReal ε := by
  have hIl : ∀ o, ∀ t ∈ (P o).times, ∃ r ∈ (P o).times, r < t := fun o => by
    rw [(P o).subset.antisymm (hS.fullyDefined o)]
    exact hS.leftOpen o
  set s : ℝ := (xInf.time : ℝ) - τ with hsdef
  have hsT : s ∈ K.lim.times := interior_subset hs
  have hsI : s ∈ (P none).times := K.lim.times_subset hsT
  have hsO : s ∈ K.lim.openTimes :=
    K.lim.mem_openTimes_of_mem_nhds (mem_interior_iff_mem_nhds.1 hs)
  have hsx : s < (xInf.time : ℝ) := by rw [hsdef]; linarith
  have hacc : IsLeftAccumulationTime (P none).times s :=
    isLeftAccumulationTime_of_leftOpen (hS.ordConnected_times none) (hIl none) hsI
  have hTt : Tendsto (fun k => ((xs k).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)) :=
    ((MetricFlow.Correspondence.pointConvergesWithin_iff C _ _ _).1 hconv).1
  have hT : Tendsto (fun k => ((xs k).time : ℝ) - τ) atTop (𝓝 s) := hTt.sub_const τ
  have := borelSpace_borelOf K.lim.Carrier
  set vol := riemannianVolumeMeasure (𝓡 K.lim.dim) K.lim.Carrier (K.lim.metric s) with hvol
  have : IsLocallyFiniteMeasure vol := riemannianVolumeMeasure_isLocallyFiniteMeasure _
  have hvQ : vol Q ≠ (∞ : ℝ≥0∞) := hQ.measure_lt_top.ne
  have hQm : MeasurableSet Q := hQ.isClosed.measurableSet
  -- the limit density `a = K_∞(x_∞; φ_∞(·, s))`
  set a : K.lim.Carrier → ℝ := fun p =>
    (P none).flow.regularPartHeatKernel xInf (K.lim.toSpaceTime (p, ⟨s, hsT⟩)) with hadef
  have haC : Continuous a :=
    (isChartDensityBefore_regularPartHeatKernel (hS.ordConnected_times none) (hIl none) xInf
      K.lim s hsO hsx).1
  have hreg : ∀ p, K.lim.toSpaceTime (p, ⟨s, hsT⟩) ∈ (P none).flow.regularPart :=
    fun p => ⟨K.lim, hsO.2, _, rfl⟩
  have hapos : ∀ p, 0 < a p := fun p => hS.regularPartHeatKernel_pos none (hreg p) hsx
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
  set cn : ℝ := (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) with hcn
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
  filter_upwards [K.eventually_embedding, hT.eventually (isOpen_interior.mem_nhds hs),
    ConvergenceChart.eventually_heatKernel_shifted hS K xInf xs J hconv hs hsx hT hQ hδ10,
    hVol K hs hT Q hQ δ hδ0] with k hemb hkint hker hvk
  intro hk
  have hkc : ((xs k).time : ℝ) - τ ∈ (K.chart k).times := hemb.1 (interior_subset hkint)
  refine ⟨hkc, ?_⟩
  set tk : ℝ := ((xs k).time : ℝ) - τ with htk
  have hkO : tk ∈ (K.chart k).openTimes :=
    (K.chart k).mem_openTimes_of_mem_nhds
      (mem_interior_iff_mem_nhds.1 (interior_mono hemb.1 hkint))
  have hkx : tk < ((xs k).time : ℝ) := by rw [htk]; linarith
  have := borelSpace_borelOf (K.chart k).Carrier
  have hψe : IsOpenEmbedding (K.toCarrier k) :=
    .of_continuous_injective_isOpenMap hemb.2.2.contMDiff.continuous hemb.2.1
      hemb.2.2.isOpenMap
  have hacck : IsLeftAccumulationTime (P (some k)).times tk :=
    isLeftAccumulationTime_of_leftOpen (hS.ordConnected_times (some k)) (hIl (some k)) hk.2
  have hΦ : MeasurableEmbedding (K.lim.slice ⟨s, hsT⟩) :=
    K.lim.measurableEmbedding_slice_of_leftAccumulation ⟨s, hsT⟩ hacc
  have hslk : MeasurableEmbedding ((K.chart k).slice ⟨tk, hkc⟩) :=
    (K.chart k).measurableEmbedding_slice_of_leftAccumulation ⟨tk, hkc⟩ hacck
  have hΦk : MeasurableEmbedding fun p => (K.chart k).slice ⟨tk, hkc⟩ (K.toCarrier k p) :=
    hslk.comp hψe.measurableEmbedding
  refine ⟨hΦk.measurableSet_image.2 hQm, ?_⟩
  -- the stage density
  set κ : (K.chart k).Carrier → ℝ := fun y =>
    (P (some k)).flow.regularPartHeatKernel (xs k) ((K.chart k).toSpaceTime (y, ⟨tk, hkc⟩))
    with hκ
  have hκc : Continuous κ :=
    (isChartDensityBefore_regularPartHeatKernel (hS.ordConnected_times (some k)) (hIl (some k))
      (xs k) (K.chart k) tk hkO hkx).1
  have hregk : ∀ y, (K.chart k).toSpaceTime (y, ⟨tk, hkc⟩) ∈ (P (some k)).flow.regularPart :=
    fun y => ⟨K.chart k, hkO.2, _, rfl⟩
  have hκ0 : ∀ y, 0 ≤ κ y := fun y =>
    regularPartHeatKernel_nonneg (hS.ordConnected_times (some k)) (hIl (some k)) (hregk y) hkx
  set Kk : K.lim.Carrier → ℝ := fun p => κ (K.toCarrier k p) with hKk
  have hkp : ∀ p ∈ Q, |Kk p - a p| < δ1 := fun p hp => by
    have h := hker p hp
    have e1 : SmoothConvergence.pullFun (K.chart k) (K.toCarrier k)
        ((P (some k)).flow.regularPartHeatKernel (xs k)) (tk, p) = Kk p := dite_eq_left hkc
    have e2 : SmoothConvergence.pullFun K.lim id
        ((P none).flow.regularPartHeatKernel xInf) (s, p) = a p := dite_eq_left hsT
    rwa [e1, e2] at h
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
      nashBaseMeasure (P none).flow xInf τ ⟨hτ, hsI⟩ (K.lim.slice ⟨s, hsT⟩ '' B) =
        ∫⁻ x in B, ENNReal.ofReal (a x) ∂vol := by
    intro B _ hB
    have hsub : K.lim.slice ⟨s, hsT⟩ '' B ⊆ regularSlice (P none).flow ⟨s, hsI⟩ := by
      rintro _ ⟨p, -, rfl⟩
      exact hreg p
    have hc : Measure.comap (K.lim.slice ⟨s, hsT⟩)
        ((P none).flow.kernel ⟨s, hsI⟩ xInf.time (sub_le_self _ hτ.le) xInf.point) =
        vol.withDensity fun p => ENNReal.ofReal (a p) :=
      comap_kernel_eq_withDensity_regularPartHeatKernel (hS.ordConnected_times none) (hIl none)
        K.lim xInf hsO hsx
    rw [nashBaseMeasure, Measure.restrict_eq_self _ hsub, ← hΦ.comap_apply, hc,
      withDensity_apply _ hB]
  have hL : ∫⁻ y in K.lim.slice ⟨s, hsT⟩ '' Q,
      ENNReal.ofReal (ψ (nashIntegrand (P none).flow n xInf τ ⟨hτ, hsI⟩ y))
        ∂nashBaseMeasure (P none).flow xInf τ ⟨hτ, hsI⟩ =
      ∫⁻ p in Q, ENNReal.ofReal (h (a p)) ∂vol := by
    rw [setLIntegral_image_eq_of_density vol hQm _ hΦ haC.measurable hν]
    refine lintegral_congr fun p => ?_
    exact (ENNReal.ofReal_mul (hapos p).le).symm
  -- the stage side, read on `ψ_k(Q)`
  have hψQ : MeasurableSet (K.toCarrier k '' Q) := hψe.measurableEmbedding.measurableSet_image.2 hQm
  have hνk : ∀ B ⊆ K.toCarrier k '' Q, MeasurableSet B →
      nashBaseMeasure (P (some k)).flow (xs k) τ hk ((K.chart k).slice ⟨tk, hkc⟩ '' B) =
        ∫⁻ y in B, ENNReal.ofReal (κ y)
          ∂riemannianVolumeMeasure (𝓡 (K.chart k).dim) (K.chart k).Carrier
            ((K.chart k).metric tk) := by
    intro B _ hB
    have hsub : (K.chart k).slice ⟨tk, hkc⟩ '' B ⊆
        regularSlice (P (some k)).flow ⟨tk, hk.2⟩ := by
      rintro _ ⟨y, -, rfl⟩
      exact hregk y
    have hc : Measure.comap ((K.chart k).slice ⟨tk, hkc⟩)
        ((P (some k)).flow.kernel ⟨tk, hk.2⟩ (xs k).time (sub_le_self _ hτ.le) (xs k).point) =
        (riemannianVolumeMeasure (𝓡 (K.chart k).dim) (K.chart k).Carrier
          ((K.chart k).metric tk)).withDensity fun y => ENNReal.ofReal (κ y) :=
      comap_kernel_eq_withDensity_regularPartHeatKernel (hS.ordConnected_times (some k))
        (hIl (some k)) (K.chart k) (xs k) hkO hkx
    rw [nashBaseMeasure, Measure.restrict_eq_self _ hsub, ← hslk.comap_apply, hc,
      withDensity_apply _ hB]
  have hR : ∫⁻ y in (fun p => (K.chart k).slice ⟨tk, hkc⟩ (K.toCarrier k p)) '' Q,
      ENNReal.ofReal (ψ (nashIntegrand (P (some k)).flow n (xs k) τ hk y))
        ∂nashBaseMeasure (P (some k)).flow (xs k) τ hk =
      ∫⁻ y in K.toCarrier k '' Q, w' y
        ∂riemannianVolumeMeasure (𝓡 (K.chart k).dim) (K.chart k).Carrier
          ((K.chart k).metric tk) := by
    rw [← image_image ((K.chart k).slice ⟨tk, hkc⟩) (K.toCarrier k) Q,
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
    linarith [(abs_lt.1 (hhη p hp)).2, hhaM p hp]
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
            ((K.chart k).metric tk)) +
        (ENNReal.ofReal δ * (ENNReal.ofReal (Mh + 1) * vol Q) + ENNReal.ofReal η * vol Q) := by
        rw [add_assoc]
        gcongr
    _ ≤ _ := by gcongr

end RicciFlow.Bamler.Structure

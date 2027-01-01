/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210ChartPieceKernel

/-! # `Box210ChartPieceStatement` over one volume child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a)
(l.5293–5302), with Bamler II, Theorem 9.21 (a), (e) in atlas form.

`box210ChartPiece_of_children` proves `Box210ChartPieceStatement` over one child:

* `Box210ChartVolumeStatement` (**the metric line of Theorem 9.21 (a), integrated**): for an
  atlas member `K`, times `t_k → s ∈ interior K.lim.times`, a compact `Q` of the chart manifold
  and `δ > 0`, for large `k` the volume of `g^k_{t_k}` read through `ψ_k` on `Q` is
  `ρ_k dg^∞_s` with a measurable `ρ_k ≥ 0`, `|ρ_k - 1| ≤ δ` on `Q`.

Proof of the glue. With `Φ = φ^∞_s`, `Φ_k = φ^k_{t_k} ∘ ψ_k` (measurable embeddings: slice maps
at left-accumulation times and the injective local diffeomorphism `ψ_k`), Theorem 9.12 (f)
chartwise (`comap_kernel_eq_withDensity_regularPartHeatKernel`) and the child give
`ν(Φ(B)) = ∫_B a dg^∞_s` and `ν_k(Φ_k(B)) = ∫_B a_k dg^∞_s` for `B ⊆ Q`, with
`a = K_∞(x_∞; Φ(·))` and `a_k = K_k(x_k; Φ_k(·)) ρ_k`. Theorem 9.21 (e) at shifted times
(`ConvergenceChart.eventually_heatKernel_shifted`) gives `K_k(x_k; Φ_k) → a` uniformly on `Q`;
`a` is continuous and positive on `Q` (Theorem 9.12 (f), `Setting.regularPartHeatKernel_pos`),
hence between `c > 0` and `C`, and the logarithms converge uniformly. `chartPiece_generic`
concludes.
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

/-- **Child (the metric line of Theorem 9.21 (a), integrated on a compact set at shifted
times)** (Bamler II, Theorem 9.21 (a); Bamler III, l.5293–5302). For an atlas member `K`, times
`t_k → s` with `s` interior to the limit chart times, a compact `Q` of the chart manifold and
`δ > 0`, for large `k` there is a measurable `ρ_k ≥ 0` with `|ρ_k - 1| ≤ δ` on `Q` such that
`∫_{ψ_k(B)} w dg^k_{t_k} = ∫_B (w ∘ ψ_k) ρ_k dg^∞_s` for every measurable `B ⊆ Q` and
measurable `w ≥ 0`.

*Why true.* Eventually `ψ_k = K.toCarrier k` is an injective local diffeomorphism
(`eventually_embedding`), so by the area formula for injective local isometries
(`setLIntegral_image_of_injective_local_isometry`, with the metric `ψ_k^* g^k_{t_k}`,
`localPullMetric`) the left side is `∫_B (w ∘ ψ_k) d(ψ_k^* g^k_{t_k})`, and
`d(ψ_k^* g^k_{t_k}) = ρ_k dg^∞_s` with `ρ_k` the volume density of `ψ_k^* g^k_{t_k}` against
`g^∞_s` (`riemannianVolumeMeasure_eq_withDensity`). Fix a window `[a, b] ⊆ K.lim.times` with
`s ∈ (a, b)`; for large `k`, `t_k ∈ [a, b]`. The metric line of Theorem 9.21 (a)
(`metric_tendsto` with `m = 0`) gives `ψ_k^* g^k_t → g^∞_t` uniformly on `Q` and in
`t ∈ [a, b]`, and `g^∞` is smooth, hence uniformly continuous, in time on `Q × [a, b]` (it is a
smooth Ricci flow, `isRicciFlowOn`), so `ψ_k^* g^k_{t_k} → g^∞_s` uniformly on `Q` and
`ρ_k → 1` uniformly on `Q`. (If `Q ≠ ∅`, the local diffeomorphism forces equal dimensions.) -/
def Box210ChartVolumeStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
    (K : ConvergenceChart P C J) {s : ℝ}, s ∈ interior K.lim.times →
    ∀ {t : ℕ → ℝ}, Tendsto t atTop (𝓝 s) → ∀ Q : Set K.lim.Carrier, IsCompact Q →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      ∃ ρ : K.lim.Carrier → ℝ, Measurable ρ ∧ (∀ p, 0 ≤ ρ p) ∧ (∀ p ∈ Q, |ρ p - 1| ≤ δ) ∧
        ∀ B ⊆ Q, MeasurableSet B → ∀ w : (K.chart k).Carrier → ℝ≥0∞, Measurable w →
          ∫⁻ y in K.toCarrier k '' B, w y
              ∂riemannianVolumeMeasure (𝓡 (K.chart k).dim) (K.chart k).Carrier
                ((K.chart k).metric (t k)) =
            ∫⁻ p in B, w (K.toCarrier k p) * ENNReal.ofReal (ρ p)
              ∂riemannianVolumeMeasure (𝓡 K.lim.dim) K.lim.Carrier (K.lim.metric s)

/-- `|log x - log y| ≤ |x - y| / m` for `x, y ≥ m > 0`. -/
theorem abs_log_sub_log_le_of_le {x y m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / m := by
  have hx0 : 0 < x := hm.trans_le hx
  have hy0 : 0 < y := hm.trans_le hy
  have h1 : Real.log x - Real.log y ≤ |x - y| / m := by
    rw [← Real.log_div hx0.ne' hy0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx0 hy0)).trans ?_
    rw [div_sub_one hy0.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) hy0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hm hy)
  have h2 : Real.log y - Real.log x ≤ |x - y| / m := by
    rw [← Real.log_div hy0.ne' hx0.ne', abs_sub_comm]
    refine (Real.log_le_sub_one_of_pos (div_pos hy0 hx0)).trans ?_
    rw [div_sub_one hx0.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) hx0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hm hx)
  exact abs_le.2 ⟨by linarith, h1⟩

/-- **`Box210ChartPieceStatement` over the volume child.** -/
theorem box210ChartPiece_of_children (hVol : Box210ChartVolumeStatement.{u, v}) :
    Box210ChartPieceStatement.{u, v} := by
  intro I P A C J H hS K n xInf xs hconv τ hτ hs Q hQ ε hε
  have hIl : ∀ o, ∀ t ∈ (P o).times, ∃ r ∈ (P o).times, r < t := fun o => by
    rw [(P o).subset.antisymm (hS.fullyDefined o)]
    exact hS.leftOpen o
  set s : ℝ := (xInf.time : ℝ) - τ with hsdef
  have hsT : s ∈ K.lim.times := interior_subset hs
  have hsI : s ∈ (P none).times := K.lim.times_subset hsT
  have hsO : s ∈ K.lim.openTimes := K.lim.mem_openTimes_of_mem_nhds (mem_interior_iff_mem_nhds.1 hs)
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
  set cn : ℝ := (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) with hcn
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
  filter_upwards [K.eventually_embedding, hT.eventually (isOpen_interior.mem_nhds hs),
    ConvergenceChart.eventually_heatKernel_shifted hS K xInf xs J hconv hs hsx hT hQ hδ10,
    hVol K hs hT Q hQ δ2 hδ20] with k hemb hkint hker hvk
  intro hk
  obtain ⟨ρ, hρm, hρ0, hρ1, hρB⟩ := hvk
  have hkc : ((xs k).time : ℝ) - τ ∈ (K.chart k).times := hemb.1 (interior_subset hkint)
  refine ⟨hkc, ?_⟩
  set tk : ℝ := ((xs k).time : ℝ) - τ with htk
  have hkO : tk ∈ (K.chart k).openTimes :=
    (K.chart k).mem_openTimes_of_mem_nhds (mem_interior_iff_mem_nhds.1 (interior_mono hemb.1 hkint))
  have hkx : tk < ((xs k).time : ℝ) := by rw [htk]; linarith
  have := borelSpace_borelOf (K.chart k).Carrier
  have hψ : IsOpenEmbedding (K.toCarrier k) :=
    .of_continuous_injective_isOpenMap hemb.2.2.contMDiff.continuous hemb.2.1 hemb.2.2.isOpenMap
  have hacck : IsLeftAccumulationTime (P (some k)).times tk :=
    isLeftAccumulationTime_of_leftOpen (hS.ordConnected_times (some k)) (hIl (some k)) hk.2
  have hΦ : MeasurableEmbedding (K.lim.slice ⟨s, hsT⟩) :=
    K.lim.measurableEmbedding_slice_of_leftAccumulation ⟨s, hsT⟩ hacc
  have hslk : MeasurableEmbedding ((K.chart k).slice ⟨tk, hkc⟩) :=
    (K.chart k).measurableEmbedding_slice_of_leftAccumulation ⟨tk, hkc⟩ hacck
  have hΦk : MeasurableEmbedding fun p => (K.chart k).slice ⟨tk, hkc⟩ (K.toCarrier k p) :=
    hslk.comp hψ.measurableEmbedding
  -- the stage density read on the limit chart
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
  have hKkc : Continuous Kk := hκc.comp hψ.continuous
  have hkp : ∀ p ∈ Q, |Kk p - a p| < δ1 := fun p hp => by
    have h := hker p hp
    have e1 : SmoothConvergence.pullFun (K.chart k) (K.toCarrier k)
        ((P (some k)).flow.regularPartHeatKernel (xs k)) (tk, p) = Kk p := dite_eq_left hkc
    have e2 : SmoothConvergence.pullFun K.lim id
        ((P none).flow.regularPartHeatKernel xInf) (s, p) = a p := dite_eq_left hsT
    rwa [e1, e2] at h
  have hKklow : ∀ p ∈ Q, c0 / 2 ≤ Kk p := fun p hp => by
    have h1 := (abs_lt.1 (hkp p hp)).1
    linarith [hac0 p hp]
  -- the two density identities on the subsets of `Q`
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
  have hνk : ∀ B ⊆ Q, MeasurableSet B →
      nashBaseMeasure (P (some k)).flow (xs k) τ hk
          ((fun p => (K.chart k).slice ⟨tk, hkc⟩ (K.toCarrier k p)) '' B) =
        ∫⁻ x in B, ENNReal.ofReal (Kk x * ρ x) ∂vol := by
    intro B hBQ hB
    have hsub : (fun p => (K.chart k).slice ⟨tk, hkc⟩ (K.toCarrier k p)) '' B ⊆
        regularSlice (P (some k)).flow ⟨tk, hk.2⟩ := by
      rintro _ ⟨p, -, rfl⟩
      exact hregk _
    have hc : Measure.comap ((K.chart k).slice ⟨tk, hkc⟩)
        ((P (some k)).flow.kernel ⟨tk, hk.2⟩ (xs k).time (sub_le_self _ hτ.le) (xs k).point) =
        (riemannianVolumeMeasure (𝓡 (K.chart k).dim) (K.chart k).Carrier
          ((K.chart k).metric tk)).withDensity fun y => ENNReal.ofReal (κ y) :=
      comap_kernel_eq_withDensity_regularPartHeatKernel (hS.ordConnected_times (some k))
        (hIl (some k)) (K.chart k) (xs k) hkO hkx
    have hψB : MeasurableSet (K.toCarrier k '' B) := hψ.measurableEmbedding.measurableSet_image.2 hB
    rw [nashBaseMeasure, Measure.restrict_eq_self _ hsub,
      ← image_image ((K.chart k).slice ⟨tk, hkc⟩) (K.toCarrier k) B, ← hslk.comap_apply, hc,
      withDensity_apply _ hψB, hρB B hBQ hB (fun y => ENNReal.ofReal (κ y))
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
  have hfη : ∀ p ∈ Q, |nashIntegrand (P (some k)).flow n (xs k) τ hk
      ((fun p => (K.chart k).slice ⟨tk, hkc⟩ (K.toCarrier k p)) p) -
      nashIntegrand (P none).flow n xInf τ ⟨hτ, hsI⟩ (K.lim.slice ⟨s, hsT⟩ p)| ≤ η := by
    intro p hp
    change |(-Real.log (Kk p) - cn) - (-Real.log (a p) - cn)| ≤ η
    rw [show (-Real.log (Kk p) - cn) - (-Real.log (a p) - cn) =
      -(Real.log (Kk p) - Real.log (a p)) by ring, abs_neg]
    refine (abs_log_sub_log_le_of_le (by positivity) (hKklow p hp)
      (by linarith [hac0 p hp])).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hkp p hp]
  have hfM : ∀ p ∈ Q, |nashIntegrand (P none).flow n xInf τ ⟨hτ, hsI⟩
      (K.lim.slice ⟨s, hsT⟩ p)| ≤ M := by
    intro p hp
    have h := hM0 p hp
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hf : AEStronglyMeasurable
      (fun p => nashIntegrand (P none).flow n xInf τ ⟨hτ, hsI⟩ (K.lim.slice ⟨s, hsT⟩ p))
      (vol.restrict Q) :=
    ((haC.measurable.log.neg).sub_const cn).aestronglyMeasurable
  have hfk : AEStronglyMeasurable
      (fun p => nashIntegrand (P (some k)).flow n (xs k) τ hk
        ((fun p => (K.chart k).slice ⟨tk, hkc⟩ (K.toCarrier k p)) p)) (vol.restrict Q) :=
    ((hKkc.measurable.log.neg).sub_const cn).aestronglyMeasurable
  obtain ⟨h1, h2, h3⟩ := chartPiece_generic vol hQm hvQ
    (nashBaseMeasure (P none).flow xInf τ ⟨hτ, hsI⟩)
    (nashBaseMeasure (P (some k)).flow (xs k) τ hk) hΦ hΦk haC.measurable
    (hKkc.measurable.mul hρm) hν hνk hf hfk hη0.le (fun p _ => (hapos p).le)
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

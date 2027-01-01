/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210ChartPiece
import RicciFlow.Bamler.Structure.Box210ChartVolume
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionDensity
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentificationGeneric
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-! # The chart-piece estimate at the final point

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a)
(l.5293–5302) with `x'_∞ = x_∞` and `ν_{x_∞;t} = μ_{∞,t}` (`Thm_more_general_F_limit`,
l.646–648, l.669–670), through Bamler II, Theorem 9.21 (a), (f) in atlas form.

* `eventually_abs_sub_lt_shifted`: locally uniform convergence on `U × M` (`U ⊆ ℝ` open) to a
  limit continuous there gives `|F_k(t_k, p) - F(s, p)| < δ` uniformly on a compact `Q` for times
  `t_k → s ∈ U` (the topological half of `ConvergenceChart.eventually_heatKernel_shifted`).
* `ConvergenceChart.conjugateTendsto_of_timeSets`: Theorem 9.21 (f) (`conjugateTendsto_self`)
  for conjugate heat flows whose truncations `S o` are only propositionally equal to
  `(P o).times ∩ (-∞, T o)`, with the chart densities stated against `S o`.
* `chartPieceFinal`: the analogue of `box210ChartPiece_of_children` with the stage kernels
  `ν_{x_k}` at the shifted times `t(x_k) - τ` and, on the limit side, the distinguished conjugate
  heat flow `μ_∞` at a non-terminal time `s` with its density `v_∞ = nonterminalDensity`, given
  the convergence `K_k(x_k; ψ_k(·)) → v_∞` in `C^∞_loc` below a time `T₀ > s`.

Proof of `chartPieceFinal`. The proof of `box210ChartPiece_of_children`, with the limit density
identity `comap_eq_withDensity_nonterminalDensity` (journal Theorem 9.12 (d)), the continuity
`continuous_nonterminalDensity` and positivity `nonterminalDensity_pos_of_mem_regularPart` of
`v_∞` on the chart slice, its joint continuity at interior chart times
(`RegularChart.continuousAt_pullFun_nonterminalDensity`) for the shifted uniform convergence, and
the volume line `box210ChartVolume`; `chartPiece_generic` concludes.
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

/-- **Locally uniform convergence read at shifted times.** If `F_k → F` locally uniformly on
`U × M` with `U ⊆ ℝ` open and `F` continuous there, `t_k → s ∈ U` and `Q ⊆ M` is compact, then
eventually `|F_k(t_k, p) - F(s, p)| < δ` for all `p ∈ Q`. -/
theorem eventually_abs_sub_lt_shifted {M : Type*} [TopologicalSpace M] {U : Set ℝ}
    (hUo : IsOpen U) {Fk : ℕ → ℝ × M → ℝ} {F : ℝ × M → ℝ}
    (hconv : TendstoLocallyUniformlyOn Fk F atTop {z | z.1 ∈ U})
    (hcont : ∀ z : ℝ × M, z.1 ∈ U → ContinuousAt F z) {s : ℝ} (hs : s ∈ U) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 s)) {Q : Set M} (hQ : IsCompact Q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ p ∈ Q, |Fk k (t k, p) - F (s, p)| < δ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo s hs
  have hIcc : Icc (s - r / 2) (s + r / 2) ⊆ U := fun z hz => by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  set Q' : Set (ℝ × M) := Icc (s - r / 2) (s + r / 2) ×ˢ Q with hQ'
  have hQ'c : IsCompact Q' := isCompact_Icc.prod hQ
  have hQ'S : Q' ⊆ {z | z.1 ∈ U} := fun z hz => hIcc hz.1
  have hU : TendstoUniformlyOn Fk F atTop Q' :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hQ'c).1 (hconv.mono hQ'S)
  have hev : ∀ᶠ τ in 𝓝 s, ∀ p ∈ Q, |F (τ, p) - F (s, p)| < δ / 2 := by
    refine hQ.eventually_forall_of_forall_eventually fun p _ => ?_
    have hc : ContinuousAt F (s, p) := hcont (s, p) hs
    have h1 : ∀ᶠ z in 𝓝 (s, p), |F z - F (s, p)| < δ / 4 := by
      have := hc.eventually (Metric.ball_mem_nhds (F (s, p)) (by positivity : 0 < δ / 4))
      exact this.mono fun z hz => by rwa [Real.dist_eq] at hz
    have hsnd : Tendsto (fun z : ℝ × M => (s, z.2)) (𝓝 (s, p)) (𝓝 (s, p)) :=
      (continuous_const.prodMk continuous_snd).tendsto' _ _ rfl
    filter_upwards [h1, hsnd.eventually h1]
    rintro ⟨a, b⟩ hz hz'
    have hz'' : |F (s, b) - F (s, p)| < δ / 4 := hz'
    calc |F (a, b) - F (s, b)| ≤ |F (a, b) - F (s, p)| + |F (s, b) - F (s, p)| := by
          rw [show F (a, b) - F (s, b) = (F (a, b) - F (s, p)) - (F (s, b) - F (s, p)) by ring]
          exact abs_sub _ _
      _ < δ / 4 + δ / 4 := add_lt_add hz hz''
      _ = δ / 2 := by ring
  have hIccmem : Icc (s - r / 2) (s + r / 2) ∈ 𝓝 s :=
    Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [ht.eventually hev, ht.eventually hIccmem,
    Metric.tendstoUniformlyOn_iff.1 hU (δ / 2) (by positivity)] with k h1 h2 h3
  intro p hp
  have h3' := h3 (t k, p) ⟨h2, hp⟩
  rw [Real.dist_eq] at h3'
  calc |Fk k (t k, p) - F (s, p)| ≤ |F (t k, p) - Fk k (t k, p)| + |F (t k, p) - F (s, p)| := by
        rw [show Fk k (t k, p) - F (s, p) =
          -(F (t k, p) - Fk k (t k, p)) + (F (t k, p) - F (s, p)) by ring]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
    _ < δ / 2 + δ / 2 := add_lt_add h3' (h1 p hp)
    _ = δ := by ring

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Theorem 9.21 (f) for truncations given up to equality.**
`ConvergenceChart.conjugateTendsto_self` for conjugate heat flows `μ o` on truncations `S o` with
`S o = (P o).times ∩ (-∞, T o)`, whose chart densities `w o` are stated at the times of `S o`. -/
theorem ConvergenceChart.conjugateTendsto_of_timeSets (K : ConvergenceChart P C J)
    (T : Option ℕ → ℝ) (hT : Tendsto (fun n => T (some n)) atTop (𝓝 (T none)))
    (S : Option ℕ → Set ℝ) (hSP : ∀ o, S o ⊆ (P o).times)
    (hST : ∀ o, S o = (P o).times ∩ Iio (T o))
    (μ : ∀ o, ((P o).flow.restrict (hSP o)).ConjugateHeatFlow)
    (w : ∀ o, (P o).flow.SpaceTime → ℝ) (J₀ : Set ℝ)
    (hμ : C.ConjugateFlowConvergesWithinOnCompacts S hSP μ J₀)
    (hw : ∀ o (φ : (P o).flow.RegularChart) (s : ℝ) (hs : s ∈ φ.openTimes) (hsS : s ∈ S o),
      Continuous (fun y => w o (φ.toSpaceTime (y, ⟨s, hs.1⟩))) ∧
      Measure.comap (φ.slice ⟨s, hs.1⟩) ((μ o).probability ⟨s, hsS⟩).toMeasure =
        (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)).withDensity
          fun y => ENNReal.ofReal (w o (φ.toSpaceTime (y, ⟨s, hs.1⟩)))) :
    CInfLocConvergesOn (n := K.lim.dim) {z | z.1 ∈ interior K.lim.times ∧ z.1 < T none}
      (fun n => pullFun (K.chart n) (K.toCarrier n) (w (some n)))
      (pullFun K.lim id (w none)) := by
  obtain rfl : S = fun o => (P o).times ∩ Iio (T o) := funext hST
  exact K.conjugateTendsto_self T hT μ w J₀ hμ fun o φ s hs hs₀ =>
    hw o φ s hs ⟨φ.times_subset hs.1, hs₀⟩

/-- **The chart-piece estimate at the final point.** See the module docstring. -/
theorem chartPieceFinal {H : ℝ≥0} (hS : Setting P C J H) (K : ConvergenceChart P C J) (n : ℕ)
    (xs : ∀ k, (P (some k)).flow.SpaceTime) (τ : ℝ) (hτ : 0 < τ) {s T₀ : ℝ} (hsT₀ : s < T₀)
    (hT : Tendsto (fun k => ((xs k).time : ℝ) - τ) atTop (𝓝 s))
    (hconv : CInfLocConvergesOn (n := K.lim.dim) {z | z.1 ∈ interior K.lim.times ∧ z.1 < T₀}
      (fun k => pullFun (K.chart k) (K.toCarrier k)
        ((P (some k)).flow.regularPartHeatKernel (xs k)))
      (pullFun K.lim id (nonterminalDensity (hS.ordConnected_times none) (P none).conjugate)))
    (hs : s ∈ interior K.lim.times) (hlater : ∃ r ∈ (P none).times, s < r)
    (Q : Set K.lim.Carrier) (hQ : IsCompact Q) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ hk : 0 < τ ∧ ((xs k).time : ℝ) - τ ∈ (P (some k)).times,
      ∃ hkc : ((xs k).time : ℝ) - τ ∈ (K.chart k).times,
        MeasurableSet ((fun p => (K.chart k).slice ⟨_, hkc⟩ (K.toCarrier k p)) '' Q) ∧
        ENNReal.ofReal (1 - ε) *
            ((P none).conjugate.probability ⟨s, K.lim.times_subset (interior_subset hs)⟩ :
              Measure _) (K.lim.slice ⟨_, interior_subset hs⟩ '' Q) ≤
          nashBaseMeasure (P (some k)).flow (xs k) τ hk
            ((fun p => (K.chart k).slice ⟨_, hkc⟩ (K.toCarrier k p)) '' Q) ∧
        IntegrableOn (nashIntegrand (P (some k)).flow n (xs k) τ hk)
          ((fun p => (K.chart k).slice ⟨_, hkc⟩ (K.toCarrier k p)) '' Q)
          (nashBaseMeasure (P (some k)).flow (xs k) τ hk) ∧
        |(∫ y in (fun p => (K.chart k).slice ⟨_, hkc⟩ (K.toCarrier k p)) '' Q,
              nashIntegrand (P (some k)).flow n (xs k) τ hk y
              ∂nashBaseMeasure (P (some k)).flow (xs k) τ hk) -
          ∫ y in K.lim.slice ⟨_, interior_subset hs⟩ '' Q,
              -Real.log (nonterminalDensity (hS.ordConnected_times none) (P none).conjugate
                ⟨⟨s, K.lim.times_subset (interior_subset hs)⟩, y⟩) -
                (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)
              ∂((P none).conjugate.probability ⟨s, K.lim.times_subset (interior_subset hs)⟩ :
                Measure _)| ≤ ε := by
  have hIl : ∀ o, ∀ t ∈ (P o).times, ∃ r ∈ (P o).times, r < t := fun o => by
    rw [(P o).subset.antisymm (hS.fullyDefined o)]
    exact hS.leftOpen o
  have hsT : s ∈ K.lim.times := interior_subset hs
  have hsI : s ∈ (P none).times := K.lim.times_subset hsT
  have hsO : s ∈ K.lim.openTimes := K.lim.mem_openTimes_of_mem_nhds (mem_interior_iff_mem_nhds.1 hs)
  have hsm : ¬ IsGreatest (P none).times s := fun hg => by
    obtain ⟨r, hr, hsr⟩ := hlater
    exact absurd (hg.2 hr) (not_le.2 hsr)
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
    continuous_nonterminalDensity (hS.ordConnected_times none) (P none).conjugate K.lim hsO hsm
  have hreg : ∀ p, K.lim.toSpaceTime (p, ⟨s, hsT⟩) ∈ (P none).flow.regularPart :=
    fun p => ⟨K.lim, hsO.2, _, rfl⟩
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
  -- `K_k(x_k; ψ_k(·, t(x_k) - τ)) → v_∞(·, s)` uniformly on `Q`
  have hUo : IsOpen (interior K.lim.times ∩ Iio T₀) := isOpen_interior.inter isOpen_Iio
  have hker0 := eventually_abs_sub_lt_shifted hUo hconv.1
    (fun z hz => RegularChart.continuousAt_pullFun_nonterminalDensity
      (hS.ordConnected_times none) (P none).conjugate K.lim hz.1) ⟨hs, hsT₀⟩ hT hQ hδ10
  filter_upwards [K.eventually_embedding, hT.eventually (isOpen_interior.mem_nhds hs),
    hker0, box210ChartVolume K hs hT Q hQ δ2 hδ20] with k hemb hkint hker hvk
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
    have e2 : SmoothConvergence.pullFun K.lim id v0 (s, p) = a p := dite_eq_left hsT
    rwa [e1, e2] at h
  have hKklow : ∀ p ∈ Q, c0 / 2 ≤ Kk p := fun p hp => by
    have h1 := (abs_lt.1 (hkp p hp)).1
    linarith [hac0 p hp]
  -- the two density identities on the subsets of `Q`
  have hν : ∀ B ⊆ Q, MeasurableSet B →
      ((P none).conjugate.probability ⟨s, hsI⟩ : Measure _) (K.lim.slice ⟨s, hsT⟩ '' B) =
        ∫⁻ x in B, ENNReal.ofReal (a x) ∂vol := by
    intro B _ hB
    have hc := comap_eq_withDensity_nonterminalDensity (hS.ordConnected_times none)
      (P none).conjugate K.lim hsO hsm
    rw [← hΦ.comap_apply]
    exact (congrArg (fun m : Measure K.lim.Carrier => m B) hc).trans (withDensity_apply _ hB)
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
  set f : (P none).flow.Slice ⟨s, hsI⟩ → ℝ := fun y => -Real.log (v0 ⟨⟨s, hsI⟩, y⟩) - cn
    with hf
  have hfη : ∀ p ∈ Q, |nashIntegrand (P (some k)).flow n (xs k) τ hk
      ((fun p => (K.chart k).slice ⟨tk, hkc⟩ (K.toCarrier k p)) p) -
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
  have hfk : AEStronglyMeasurable
      (fun p => nashIntegrand (P (some k)).flow n (xs k) τ hk
        ((fun p => (K.chart k).slice ⟨tk, hkc⟩ (K.toCarrier k p)) p)) (vol.restrict Q) :=
    ((hKkc.measurable.log.neg).sub_const cn).aestronglyMeasurable
  obtain ⟨h1, h2, h3⟩ := chartPiece_generic vol hQm hvQ
    ((P none).conjugate.probability ⟨s, hsI⟩ : Measure _)
    (nashBaseMeasure (P (some k)).flow (xs k) τ hk) hΦ hΦk haC.measurable
    (hKkc.measurable.mul hρm) hν hνk hfm hfk hη0.le (fun p _ => (hapos p).le)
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

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRowBridge
import RicciFlow.Bamler.Structure.Box211NashBasedCore
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction
import RicciFlow.Bamler.MetricFlow.ChartDensityTimeRestriction

/-! # Transport (c1) of the row bridge: the Nash entropy at the final point

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.647–648 and l.670 (the extension
`𝒳_0 = {x_max}`, `ν_{x_max;t} = μ_{∞,t}`), with Bamler II, Theorem 9.12 (f) (the heat kernel on
the regular part and the reproduction formula).

`rowBridgeNashTransport` proves the frozen `RowBridgeNashTransportStatement`:
`limitPointedNash R.flow n x₀ τ = L.limitNash τ`.

Proof.
1. The time set `R.times` is `(-T_∞, 0) ∪ (R.times ∩ {0})` (`subset`, `neg_mem`), hence
   order-connected and left-open.
2. Since the slice at `0` is a singleton, `R.conjugate` at `0` is `δ_{x₀}`, and the reproduction
   formula gives `μ_s = ν_{x₀;s}` for every `s ≤ 0`.
3. `setIntegral_reproduction_eq_of_kernel` (Box211 core) rewrites the integral of
   `-log K(x₀; ·)` against `ν_{x₀;-τ}` over `ℛ_{-τ}` as the integral of
   `-log ∫ K(y; ·) dμ_{-τ/2}(y)` against `μ_{-τ}`.
4. Both times now lie in `(-T_∞, 0)`. The flow isometry `ι.iso` of `R` restricted to
   `(-T_∞, 0)` onto `L.flow` carries regular slices to regular slices
   (`FlowIsometry.isRegularPoint_iff`, `isRegularPoint_restrict_iff`), the regular-part heat
   kernel to the regular-part heat kernel (chartwise density uniqueness, through the mapped chart,
   and invariance under the open time restriction), and `R.conjugate` to `μ_∞`
   (`map_probability`). Change variables in both integrals.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ENNReal NNReal

namespace RicciFlow.Bamler.Structure

section Kernel

attribute [local instance] borelOf

/-! ## The regular-part heat kernel under isometries and open time restrictions -/

/-- The regular-part heat kernel is invariant under an all-time flow isometry. On the regular
strict-past branch, the mapped chart has the same carrier, times and metric; the kernel equation
transports the original chart density, and chartwise density uniqueness identifies it with the
target heat kernel. Off that branch both sides are the zero extension. -/
private theorem flowIsometry_regularPartHeatKernel_eq {I : Set ℝ} (hI : I.OrdConnected)
    (hleft : ∀ t ∈ I, ∃ s ∈ I, s < t) {F G : MetricFlow.{0} I} (e : FlowIsometry F G)
    (z y : F.SpaceTime) :
    G.regularPartHeatKernel (e.spaceTimeEquiv z) (e.spaceTimeEquiv y) =
      F.regularPartHeatKernel z y := by
  by_cases hy : F.IsRegularPoint y
  · by_cases hyz : (y.time : ℝ) < z.time
    · obtain ⟨c, hc, ⟨p, s⟩, rfl⟩ := hy
      change (s : ℝ) < z.time at hyz
      have hsOpen : (s : ℝ) ∈ c.openTimes := ⟨s.2, hc⟩
      have hsKernel : (s : ℝ) ∈ c.kernelTimes z.time :=
        c.mem_kernelTimes_of_mem_nhdsWithin hI hc (c.times_subset s.2) z.time.2 hyz
      let sI : I := ⟨s, c.times_subset s.2⟩
      let cG := c.mapFlowIsometry e
      have hsOpenG : (s : ℝ) ∈ cG.openTimes := hsOpen
      have hsGz : (s : ℝ) < (e.spaceTimeEquiv z).time := hyz
      have hcMeas : MeasurableEmbedding (c.slice s) :=
        c.measurableEmbedding_slice_of_sigmaCompact s.2
      have heMeas : MeasurableEmbedding (e.slice sI) :=
        (e.slice sI).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      have htransport :
          Measure.comap ((e.slice sI) ∘ c.slice s)
              (G.kernel sI z.time hyz.le (e.slice z.time z.point)) =
            (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)).withDensity
              fun q => ENNReal.ofReal (c.kernelDensity z s q) := by
        calc
          Measure.comap ((e.slice sI) ∘ c.slice s)
                (G.kernel sI z.time hyz.le (e.slice z.time z.point)) =
              Measure.comap (c.slice s)
                (Measure.comap (e.slice sI)
                  (G.kernel sI z.time hyz.le (e.slice z.time z.point))) :=
            (Measure.comap_comap hcMeas.measurableSet_image' heMeas.injective
              heMeas.measurableSet_image'
              (G.kernel sI z.time hyz.le (e.slice z.time z.point))).symm
          _ = Measure.comap (c.slice s)
                (Measure.comap (e.slice sI)
                  ((F.kernel sI z.time hyz.le z.point).map (e.slice sI))) := by
            rw [e.map_kernel sI z.time hyz.le z.point]
          _ = Measure.comap (c.slice s) (F.kernel sI z.time hyz.le z.point) := by
            rw [heMeas.comap_map]
          _ = (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)).withDensity
                fun q => ENNReal.ofReal (c.kernelDensity z s q) :=
            c.comap_kernel_eq_withDensity_kernelDensity z hsKernel
      have htargetDensity :
          Measure.comap (cG.slice ⟨s, hsOpenG.1⟩)
              (G.kernel ⟨s, cG.times_subset hsOpenG.1⟩ (e.spaceTimeEquiv z).time hsGz.le
                (e.spaceTimeEquiv z).point) =
            (riemannianVolumeMeasure (𝓡 cG.dim) cG.Carrier (cG.metric s)).withDensity
              fun q => ENNReal.ofReal (c.kernelDensity z s q) := by
        exact htransport
      have htargetValue :
          c.kernelDensity z s p =
            G.regularPartHeatKernel (e.spaceTimeEquiv z) (cG.toSpaceTime (p, ⟨s, hsOpenG.1⟩)) :=
        eq_regularPartHeatKernel_of_comap_eq_withDensity hI hleft cG (e.spaceTimeEquiv z)
          hsOpenG hsGz (c.continuous_kernelDensity z hsKernel) (c.kernelDensity_nonneg z hsKernel)
          htargetDensity p
      calc
        G.regularPartHeatKernel (e.spaceTimeEquiv z) (e.spaceTimeEquiv (c.toSpaceTime (p, s))) =
            G.regularPartHeatKernel (e.spaceTimeEquiv z)
              (cG.toSpaceTime (p, ⟨s, hsOpenG.1⟩)) := rfl
        _ = c.kernelDensity z s p := htargetValue.symm
        _ = F.regularPartHeatKernel z (c.toSpaceTime (p, s)) :=
          (regularPartHeatKernel_toSpaceTime_eq hI hleft c z hsOpen hyz p).symm
    · have hF : ¬ (y ∈ F.regularPart ∧ (y.time : ℝ) < z.time) := fun h => hyz h.2
      have hG : ¬ (e.spaceTimeEquiv y ∈ G.regularPart ∧
          ((e.spaceTimeEquiv y).time : ℝ) < (e.spaceTimeEquiv z).time) :=
        fun h => hyz h.2
      rw [regularPartHeatKernel_of_not_mem hG, regularPartHeatKernel_of_not_mem hF]
  · have hF : ¬ (y ∈ F.regularPart ∧ (y.time : ℝ) < z.time) := fun h => hy h.1
    have hG : ¬ (e.spaceTimeEquiv y ∈ G.regularPart ∧
        ((e.spaceTimeEquiv y).time : ℝ) < (e.spaceTimeEquiv z).time) :=
      fun h => hy ((e.isRegularPoint_iff y).mp h.1)
    rw [regularPartHeatKernel_of_not_mem hG, regularPartHeatKernel_of_not_mem hF]

/-- The regular-part heat kernel is unchanged by an open time restriction: both kernels are
continuous chart densities of `ν_{z;s}` in every regular chart of the restriction, hence agree;
off `{y ∈ ℛ, 𝔱(y) < 𝔱(z)}` both vanish. -/
private theorem restrict_regularPartHeatKernel_eq {I J : Set ℝ} {F : MetricFlow.{0} I}
    (hJI : J ⊆ I) (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) (z y : (F.restrict hJI).SpaceTime) :
    (F.restrict hJI).regularPartHeatKernel z y =
      F.regularPartHeatKernel (F.restrictSpaceTimeEquiv hJI z).val
        (F.restrictSpaceTimeEquiv hJI y).val := by
  have hJl : ∀ t ∈ J, ∃ s ∈ J, s < t := fun t ht => by
    obtain ⟨s, hs, -, h2⟩ := hleft ⟨t, ht⟩ 1 one_pos
    exact ⟨s, hs, h2⟩
  by_cases h : y ∈ (F.restrict hJI).regularPart ∧ (y.time : ℝ) < z.time
  · obtain ⟨⟨c, hc, ⟨p, s⟩, rfl⟩, hlt⟩ := h
    have hs : (s : ℝ) ∈ c.openTimes := ⟨s.2, hc⟩
    obtain ⟨hcont₁, hd₁⟩ := isChartDensityBefore_regularPartHeatKernel hJ hJl z c s hs hlt
    obtain ⟨hcont₂, hd₂⟩ := isChartDensityBefore_originalHeatKernel_restrictFlowTime hI hIl hJI
      hopen hleft (F.restrictSpaceTimeEquiv hJI z).val c s hs hlt
    have hreg : ∀ q, (F.restrict hJI).IsRegularPoint (c.toSpaceTime (q, ⟨s, hs.1⟩)) :=
      fun q => c.isRegularPoint (q, ⟨s, hs.1⟩) hs.2
    exact RegularChart.density_eq_of_slice_eq c c hs.1 hs.1 (hleft ⟨s, c.times_subset hs.1⟩) _
      hcont₁ hcont₂
      (fun q => regularPartHeatKernel_nonneg hJ hJl (hreg q) hlt)
      (fun q => regularPartHeatKernel_nonneg hI hIl
        ((isRegularPoint_restrict_iff hJI hJ hopen hleft _).mp (hreg q)) hlt)
      hd₁ hd₂ rfl
  · rw [regularPartHeatKernel_of_not_mem h, regularPartHeatKernel_of_not_mem]
    exact fun h' => h ⟨(isRegularPoint_restrict_iff hJI hJ hopen hleft y).mpr h'.1, h'.2⟩

end Kernel

/-! ## The time set of `R` -/

section Identification

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} {L : NoncollapsedRFLimit n Y₀ τ₀ Tinf}
  {R : MetricFlowPair.{0} (Iic (0 : ℝ))}

/-- `(-T, 0)` is open. -/
private theorem isOpen_limitTimes_rbnt (T : ℝ≥0∞) : IsOpen (limitTimes T) :=
  (isOpen_lt continuous_id continuous_const).inter
    (isOpen_lt (ENNReal.continuous_ofReal.comp continuous_neg) continuous_const)

/-- Under an identification, `R.times` is order-connected (it is `(-T_∞, 0)` plus possibly `0`). -/
private theorem ordConnected_times (ι : RowBridgeIdentification L R) : R.times.OrdConnected := by
  refine ⟨fun a ha b hb c hc => ?_⟩
  have hb0 : b ≤ 0 := R.subset hb
  rcases (hc.2.trans hb0).lt_or_eq with hc0 | hc0
  · have haL : a ∈ L.limit.times := ι.neg_mem a ha (hc.1.trans_lt hc0)
    apply ι.subset
    rw [L.times_eq] at haL ⊢
    exact ⟨hc0, (ENNReal.ofReal_le_ofReal (by linarith [hc.1])).trans_lt haL.2⟩
  · have hcb : c = b := le_antisymm hc.2 (by linarith)
    rw [hcb]
    exact hb

/-- Under an identification, every time of `R` has an earlier time of `R`. -/
private theorem leftOpen_times (ι : RowBridgeIdentification L R) :
    ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
  intro t ht
  have ht0 : t ≤ 0 := R.subset ht
  rcases ht0.lt_or_eq with h | h
  · have htL := ι.neg_mem t ht h
    rw [L.times_eq] at htL
    obtain ⟨s, hs, hst⟩ := limitTimes_leftOpen Tinf t htL
    rw [← L.times_eq] at hs
    exact ⟨s, ι.subset hs, hst⟩
  · obtain ⟨s, hs⟩ := L.nontrivial.nonempty
    have hsL := hs
    rw [L.times_eq] at hsL
    exact ⟨s, ι.subset hs, by rw [h]; exact hsL.1⟩

/-- At a singleton slice the conjugate heat flow is the backward kernel of its point. -/
private theorem conjugate_eq_kernel (x₀ : R.flow.SpaceTime)
    (hsub : Subsingleton (R.flow.Slice x₀.time)) (s : R.times) (hs : s ≤ x₀.time) :
    (R.conjugate.probability s : Measure (R.flow.Slice s)) =
      R.flow.kernel s x₀.time hs x₀.point := by
  have hδ : (R.conjugate.probability x₀.time : Measure (R.flow.Slice x₀.time)) =
      Measure.dirac x₀.point := by
    ext A hA
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [hne.eq_univ]
      simp
  rw [R.conjugate.reproduction s x₀.time hs, hδ]
  exact Measure.dirac_bind (ProbabilityTheory.Kernel.measurable _) _

/-! ## Transport of the entropy integral -/

/-- **The entropy integral of the reproduction density, transported** from `R` at times of
`(-T_∞, 0)` to `L`, through the identification. -/
private theorem transport_integral (ι : RowBridgeIdentification L R) (s t : L.limit.times)
    (s' t' : R.times) (hs : (s' : ℝ) = s) (ht : (t' : ℝ) = t) (c : ℝ) :
    ∫ z in regularSlice R.flow s',
        (-Real.log (∫ y, R.flow.regularPartHeatKernel ⟨t', y⟩ ⟨s', z⟩
          ∂(R.conjugate.probability t' : Measure (R.flow.Slice t'))) - c)
      ∂(R.conjugate.probability s' : Measure (R.flow.Slice s')) =
    ∫ z in regularSlice L.flow s,
        (-Real.log (∫ y, L.flow.regularPartHeatKernel ⟨t, y⟩ ⟨s, z⟩
          ∂(L.limit.conjugate.probability t : Measure (L.flow.Slice t))) - c)
      ∂(L.limit.conjugate.probability s : Measure (L.flow.Slice s)) := by
  obtain ⟨s', hs'T⟩ := s'
  obtain ⟨t', ht'T⟩ := t'
  change s' = _ at hs
  change t' = _ at ht
  subst hs ht
  have hJ : L.limit.times.OrdConnected := L.ordConnected
  have hJl : ∀ r ∈ L.limit.times, ∃ q ∈ L.limit.times, q < r := by
    rw [L.times_eq]
    exact limitTimes_leftOpen Tinf
  have hleft : ∀ r : L.limit.times, IsLeftAccumulationTime L.limit.times r :=
    fun r => isLeftAccumulationTime_of_leftOpen hJ hJl r.2
  have hopen : IsOpen (Subtype.val ⁻¹' L.limit.times : Set R.times) := by
    rw [L.times_eq]
    exact (isOpen_limitTimes_rbnt Tinf).preimage continuous_subtype_val
  have hK : ∀ (y : R.flow.Slice ⟨t, ht'T⟩) (z : R.flow.Slice ⟨s, hs'T⟩),
      L.flow.regularPartHeatKernel ⟨t, ι.iso.slice t y⟩ ⟨s, ι.iso.slice s z⟩ =
        R.flow.regularPartHeatKernel ⟨⟨t, ht'T⟩, y⟩ ⟨⟨s, hs'T⟩, z⟩ := fun y z =>
    (flowIsometry_regularPartHeatKernel_eq hJ hJl ι.iso ⟨t, y⟩ ⟨s, z⟩).trans
      (restrict_regularPartHeatKernel_eq ι.subset (ordConnected_times ι) (leftOpen_times ι)
        hJ hopen hleft ⟨t, y⟩ ⟨s, z⟩)
  have hR : ι.iso.slice s ⁻¹' regularSlice L.flow s = regularSlice R.flow ⟨s, hs'T⟩ := by
    ext z
    exact (ι.iso.isRegularPoint_iff ⟨s, z⟩).trans
      (isRegularPoint_restrict_iff ι.subset hJ hopen hleft ⟨s, z⟩)
  have he : ∀ r : L.limit.times, MeasurableEmbedding (ι.iso.slice r : _ → _) := fun r =>
    (ι.iso.slice r).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← ι.map_probability s, ← ι.map_probability t]
  refine Eq.trans ?_ ((he s).setIntegral_map _ _).symm
  rw [hR]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  refine congrArg (fun r => -Real.log r - c) ?_
  refine Eq.trans ?_ ((he t).integral_map _).symm
  exact integral_congr_ae (ae_of_all _ fun y => (hK y z).symm)

end Identification

/-- **(c1) of the row bridge, proved.** See the module docstring. -/
theorem rowBridgeNashTransport {n : ℕ} [NeZero n] : RowBridgeNashTransportStatement n := by
  intro Y₀ τ₀ Tinf L R ι _ hsing x₀ hx₀ τ hτ hτT
  obtain ⟨h0, hsub⟩ := hsing
  have hsJ : -τ ∈ L.limit.times := by
    rw [L.times_eq]
    exact ⟨by linarith, by rwa [neg_neg]⟩
  have htJ : -(τ / 2) ∈ L.limit.times := by
    rw [L.times_eq]
    exact ⟨by linarith, by
      rw [neg_neg]; exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hτT⟩
  have hsT : (x₀.time : ℝ) - τ ∈ R.times := by rw [hx₀, zero_sub]; exact ι.subset hsJ
  have htT : (x₀.time : ℝ) - τ / 2 ∈ R.times := by
    rw [hx₀, zero_sub]; exact ι.subset htJ
  rw [limitPointedNash, dite_eq_left_of_eq_true (eq_true ⟨hτ, hsT⟩),
    NoncollapsedRFLimit.limitNash, dite_eq_left_of_eq_true (eq_true ⟨hτ, hsJ, htJ⟩)]
  congr 1
  have hst : (⟨_, hsT⟩ : R.times) < ⟨_, htT⟩ :=
    show (x₀.time : ℝ) - τ < x₀.time - τ / 2 by linarith
  have htx : (⟨_, htT⟩ : R.times) ≤ x₀.time :=
    show (x₀.time : ℝ) - τ / 2 ≤ x₀.time by linarith
  have hsub' : Subsingleton (R.flow.Slice x₀.time) := by
    have : x₀.time = ⟨0, h0⟩ := Subtype.ext hx₀
    rw [this]
    exact hsub
  refine (setIntegral_reproduction_eq_of_kernel (ordConnected_times ι) (leftOpen_times ι)
    R.conjugate x₀ _ _ hst htx (conjugate_eq_kernel x₀ hsub' _ _) _).symm.trans ?_
  exact transport_integral ι ⟨-τ, hsJ⟩ ⟨-(τ / 2), htJ⟩ _ _
    (show (x₀.time : ℝ) - τ = -τ by rw [hx₀, zero_sub])
    (show (x₀.time : ℝ) - τ / 2 = -(τ / 2) by rw [hx₀, zero_sub]) _

end RicciFlow.Bamler.Structure

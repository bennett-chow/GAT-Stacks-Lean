/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27NashLimitBounds
import RicciFlow.Bamler.Structure.Box211NashBasedCore
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionDensity

/-! # `finalIntegrand` is a.e. strongly measurable (`Box27NashLimitMeasurableStatement`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a),
l.5283–5291, at the final point `x'_∞ = x_∞` (l.669–670), through Bamler II, Theorem 9.12 (d),
(f) and Theorem 9.21.

`box27NashLimitMeasurable_direct` proves `Box27NashLimitMeasurableStatement` outright. On the
compacts `G_j ⊆ R_{-τ} ∩ R*_{-τ}` of `final_tight`, which exhaust `μ_{∞,-τ}|_R`, the reproduction
integral agrees a.e. with the density `v_∞ = nonterminalDensity`
(`integral_regularPartHeatKernel_ae_eq_nonterminalDensity`, chartwise, plus
`μ_{∞,-τ} ≪ dg'` on chart slice images and a finite subcover of `G_j`), so
`finalIntegrand = -log v_∞ - c` a.e.; and `-log v_∞ - c` is continuous on `R_{-τ}`, since `v_∞`
is continuous on chart slices (`continuous_nonterminalDensity`) and positive on `R`
(`nonterminalDensity_pos_of_mem_regularPart`). No Nash-entropy convergence is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ENNReal NNReal

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- An a.e. implication on the members of an open cover of a compact set holds a.e. on the
compact set. -/
theorem ae_imp_of_isCompact_of_forall_isOpen_meas {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {G : Set X} (hG : IsCompact G) {p : X → Prop}
    (h : ∀ y ∈ G, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧ ∀ᵐ z ∂μ, z ∈ O → p z) :
    ∀ᵐ z ∂μ, z ∈ G → p z := by
  classical
  choose O hOo hyO hO using h
  obtain ⟨F, hF⟩ := hG.elim_finite_subcover (fun y : G => O y.1 y.2) (fun y => hOo _ _)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hyO y hy⟩)
  have hall := (eventually_all_finset F).2 fun (i : G) (_ : i ∈ F) => hO i.1 i.2
  filter_upwards [hall] with z hz hzG
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hF hzG)
  exact hz i hi hzi

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- **On a compact set of `R_{-τ}`, `finalIntegrand = -log v_∞ - c` a.e.** See the module
docstring. -/
theorem ae_finalIntegrand_eq_nonterminalDensity_meas (τ : ℝ)
    (h : 0 < τ ∧ -τ ∈ L.limit.times ∧ -(τ / 2) ∈ L.limit.times)
    (G : Set (L.flow.Slice ⟨-τ, h.2.1⟩)) (hGc : IsCompact G)
    (hGR : G ⊆ regularSlice L.flow ⟨-τ, h.2.1⟩) :
    ∀ᵐ z ∂(L.limit.conjugate.probability ⟨-τ, h.2.1⟩ : Measure (L.flow.Slice ⟨-τ, h.2.1⟩)),
      z ∈ G → L.finalIntegrand τ h z =
        -Real.log (nonterminalDensity L.ordConnected L.limit.conjugate ⟨⟨-τ, h.2.1⟩, z⟩) -
          (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) := by
  have hIl : ∀ t ∈ L.limit.times, ∃ r ∈ L.limit.times, r < t := by
    intro t ht
    rw [L.times_eq] at ht ⊢
    exact limitTimes_leftOpen Tinf t ht
  have hsm : ¬ IsGreatest L.limit.times (-τ) := fun hg =>
    absurd (hg.2 h.2.2) (by linarith [h.1])
  refine ae_imp_of_isCompact_of_forall_isOpen_meas hGc fun y hy => ?_
  obtain ⟨φ, hφ, ⟨q, ⟨t', ht'⟩⟩, hq⟩ := hGR hy
  have hts : t' = -τ := congrArg (fun z : L.flow.SpaceTime => (z.time : ℝ)) hq
  subst hts
  have hsO : -τ ∈ φ.openTimes := ⟨ht', hφ⟩
  have hacc : IsLeftAccumulationTime L.limit.times (-τ) :=
    isLeftAccumulationTime_of_leftOpen L.ordConnected hIl h.2.1
  have hemb := φ.isOpenEmbedding_slice_of_leftAccumulation ⟨-τ, ht'⟩ hacc
  have hmemb := φ.measurableEmbedding_slice_of_leftAccumulation ⟨-τ, ht'⟩ hacc
  have hyq : φ.slice ⟨-τ, ht'⟩ q = y := (φ.eq_slice_of_toSpaceTime_eq (t := ⟨_, ht'⟩) hq).2
  refine ⟨range (φ.slice ⟨-τ, ht'⟩), hemb.isOpen_range, ⟨q, hyq⟩, ?_⟩
  have hst : -τ < (⟨-(τ / 2), h.2.2⟩ : L.limit.times) := show -τ < -(τ / 2) by linarith [h.1]
  have hae := integral_regularPartHeatKernel_ae_eq_nonterminalDensity L.ordConnected hIl
    L.limit.conjugate φ hsO hsm ⟨-(τ / 2), h.2.2⟩ hst
  set N := {p | ¬ (∫ y, L.flow.regularPartHeatKernel ⟨⟨-(τ / 2), h.2.2⟩, y⟩
      (φ.toSpaceTime (p, ⟨-τ, hsO.1⟩))
      ∂(L.limit.conjugate.probability ⟨-(τ / 2), h.2.2⟩ : Measure (L.flow.Slice _)) =
    nonterminalDensity L.ordConnected L.limit.conjugate (φ.toSpaceTime (p, ⟨-τ, hsO.1⟩)))}
    with hN
  have hN0 : riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric (-τ)) N = 0 :=
    ae_iff.1 hae
  have hc := comap_eq_withDensity_nonterminalDensity L.ordConnected L.limit.conjugate φ hsO hsm
  have hμN : (L.limit.conjugate.probability ⟨-τ, h.2.1⟩ : Measure (L.flow.Slice _))
      (φ.slice ⟨-τ, ht'⟩ '' N) = 0 := by
    rw [← hmemb.comap_apply]
    have := congrArg (fun m : Measure φ.Carrier => m N) hc
    simp only at this
    rw [this]
    exact withDensity_absolutelyContinuous _ _ hN0
  refine measure_mono_null (fun z hz => ?_) hμN
  obtain ⟨⟨p, rfl⟩, hne⟩ := Classical.not_imp.1 hz
  refine ⟨p, fun hp => hne ?_, rfl⟩
  exact congrArg (fun r => -Real.log r - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)) hp

end NoncollapsedRFLimit

/-- **The density of a conjugate heat flow is continuous and positive on a regular slice.** For a
metric flow pair over a left-open interval and a non-terminal time `t`, `v = nonterminalDensity`
is continuous, as a function on the slice, and positive at every point of `R_t`. -/
theorem continuousAt_pos_nonterminalDensity_of_mem_regularSlice_meas {I' : Set ℝ}
    (P₀ : MetricFlowPair.{0} I') (hI : P₀.times.OrdConnected)
    (hIl : ∀ t ∈ P₀.times, ∃ r ∈ P₀.times, r < t) {t : ℝ} (htI : t ∈ P₀.times)
    (hsm : ¬ IsGreatest P₀.times t) {z : P₀.flow.Slice ⟨t, htI⟩}
    (hz : z ∈ regularSlice P₀.flow ⟨t, htI⟩) :
    ContinuousAt (fun y => nonterminalDensity hI P₀.conjugate ⟨⟨t, htI⟩, y⟩) z ∧
      0 < nonterminalDensity hI P₀.conjugate ⟨⟨t, htI⟩, z⟩ := by
  have hlater : ∃ r ∈ P₀.times, t < r := (mem_nonterminalTimes_iff.2 ⟨htI, hsm⟩).2
  refine ⟨?_, nonterminalDensity_pos_of_mem_regularPart P₀ hI hz (hIl t htI) hlater⟩
  obtain ⟨φ, hφ, ⟨q, ⟨t', ht'⟩⟩, hq⟩ := hz
  have hts : t' = t := congrArg (fun z : P₀.flow.SpaceTime => (z.time : ℝ)) hq
  subst hts
  have hsO : t' ∈ φ.openTimes := ⟨ht', hφ⟩
  have hacc : IsLeftAccumulationTime P₀.times t' :=
    isLeftAccumulationTime_of_leftOpen hI hIl htI
  have hemb := φ.isOpenEmbedding_slice_of_leftAccumulation ⟨t', ht'⟩ hacc
  have hyq : φ.slice ⟨t', ht'⟩ q = z := (φ.eq_slice_of_toSpaceTime_eq (t := ⟨_, ht'⟩) hq).2
  have hc := continuous_nonterminalDensity hI P₀.conjugate φ hsO hsm
  have := (hemb.continuousAt_iff (x := q)
    (g := fun y => nonterminalDensity hI P₀.conjugate ⟨⟨t', htI⟩, y⟩)).1 hc.continuousAt
  rw [hyq] at this
  exact this

/-- **`Box27NashLimitMeasurableStatement`.** See the module docstring. -/
theorem box27NashLimitMeasurable_direct : Box27NashLimitMeasurableStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn hnull τ h
  set ν := L.finalBaseMeasure τ h with hν
  set cn : ℝ := (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) with hcn
  have ht := fun j : ℕ => L.final_tight hS hIn hnull τ h (1 / ((j : ℝ) + 1)) (by positivity)
  choose Gj hGc hGR hGs hGm using ht
  set U := ⋃ j, Gj j with hUdef
  have hUm : MeasurableSet U := MeasurableSet.iUnion fun j => (hGc j).isClosed.measurableSet
  have hUnull : ν Uᶜ = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from hε)
    rw [zero_add]
    calc ν Uᶜ ≤ ν (Gj j)ᶜ := measure_mono (compl_subset_compl.2 fun y hy =>
          mem_iUnion.2 ⟨j, hy⟩)
      _ ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := hGm j
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hj.le
      _ = ε := ENNReal.ofReal_coe_nnreal
  have hνU : ν.restrict U = ν := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hUnull)
  have hIl : ∀ t ∈ L.limit.times, ∃ r ∈ L.limit.times, r < t := by
    intro t ht
    rw [L.times_eq] at ht ⊢
    exact limitTimes_leftOpen Tinf t ht
  have hsm : ¬ IsGreatest L.limit.times (-τ) := fun hg =>
    absurd (hg.2 h.2.2) (by linarith [h.1])
  set g : L.flow.Slice ⟨-τ, h.2.1⟩ → ℝ := fun z =>
    -Real.log (nonterminalDensity L.ordConnected L.limit.conjugate ⟨⟨-τ, h.2.1⟩, z⟩) - cn
    with hg
  have hgU : ContinuousOn g U := fun z hz => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    obtain ⟨hc, hpos⟩ := continuousAt_pos_nonterminalDensity_of_mem_regularSlice_meas L.limit
      L.ordConnected hIl h.2.1 hsm (hGR j hj)
    exact ((hc.log hpos.ne').neg.sub continuousAt_const).continuousWithinAt
  have hae : ∀ᵐ z ∂(L.limit.conjugate.probability ⟨-τ, h.2.1⟩ : Measure (L.flow.Slice _)),
      ∀ j, z ∈ Gj j → L.finalIntegrand τ h z = g z :=
    ae_all_iff.2 fun j => L.ae_finalIntegrand_eq_nonterminalDensity_meas τ h (Gj j) (hGc j) (hGR j)
  have hfg : L.finalIntegrand τ h =ᵐ[ν] g := by
    filter_upwards [ae_restrict_of_ae hae, ae_iff.2 hUnull] with z hz hzU
    obtain ⟨j, hj⟩ := mem_iUnion.1 hzU
    exact hz j hj
  have hgm : AEStronglyMeasurable g ν := by
    rw [← hνU]
    exact hgU.aestronglyMeasurable hUm
  exact hgm.congr hfg.symm

end RicciFlow.Bamler.Structure

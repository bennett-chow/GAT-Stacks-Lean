/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27NashFatouDensity
import RicciFlow.Bamler.Structure.LimitPointedNash

/-! # The reproduction integral of a conjugate heat flow from a point mass

Bamler II (Inventiones 2023), Theorem 9.12 (d), (f) and the reproduction formula
`μ_s = ∫ ν_{y;s} dμ_t(y)`; Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.646–648.

For a metric flow `F` over a left-open interval, a conjugate heat flow `μ` with
`μ_s = ν_{x;s}`, and times `s < t ≤ 𝔱(x)`:
`ae_integral_regularPartHeatKernel_eq_of_kernel` shows that `μ_s`-a.e. on the regular slice
`ℛ_s`, `∫ K(y; z) dμ_t(y) = K(x; z)`; `setIntegral_reproduction_eq_of_kernel` integrates this.

Chartwise, `∫ K(y; φ(p, s)) dμ_t(y)` is the density `nonterminalDensity` of `μ_s`
(`integral_regularPartHeatKernel_ae_eq_nonterminalDensity`), which agrees `dg'_s`-a.e. with the
density `K(x; φ(·, s))` of `ν_{x;s} = μ_s`; `μ_s ≪ dg'_s` on the chart image, and countably many
chart slice images cover `ℛ_s` (the slice is second countable).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure

universe u

attribute [local instance] borelOf

/-- An a.e. implication on the members of an open cover of a set holds a.e. on the set, in a
second countable space. -/
theorem ae_imp_of_forall_isOpen_of_secondCountable {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] {μ : Measure X} {G : Set X}
    {p : X → Prop} (h : ∀ y ∈ G, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧ ∀ᵐ z ∂μ, z ∈ O → p z) :
    ∀ᵐ z ∂μ, z ∈ G → p z := by
  classical
  choose O hOo hyO hO using h
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun y : G => O y.1 y.2)
    (fun y => hOo _ _)
  have hall := (ae_ball_iff hT).2 fun (i : G) (_ : i ∈ T) => hO i.1 i.2
  filter_upwards [hall] with z hz hzG
  have hzU : z ∈ ⋃ i : G, O i.1 i.2 := mem_iUnion.2 ⟨⟨z, hzG⟩, hyO z hzG⟩
  rw [← hTU] at hzU
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hzU
  exact hz i hi hzi

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A regular slice at a left-accumulation time is open. -/
theorem isOpen_regularSlice (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (s : I) :
    IsOpen (regularSlice F s) := by
  obtain ⟨s, hsI⟩ := s
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨φ, hφ, ⟨q, ⟨t', ht'⟩⟩, hq⟩ := hy
  have hts : t' = s := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hq
  subst hts
  have hacc : IsLeftAccumulationTime I t' := isLeftAccumulationTime_of_leftOpen hI hIl hsI
  have hemb := φ.isOpenEmbedding_slice_of_leftAccumulation ⟨t', ht'⟩ hacc
  have hyq : φ.slice ⟨t', ht'⟩ q = y := (φ.eq_slice_of_toSpaceTime_eq (t := ⟨_, ht'⟩) hq).2
  refine ⟨range (φ.slice ⟨t', ht'⟩), ?_, hemb.isOpen_range, ⟨q, hyq⟩⟩
  rintro _ ⟨p, rfl⟩
  exact ⟨φ, hφ, (p, ⟨t', ht'⟩), rfl⟩

/-- **The reproduction integral is `K(x; ·)` a.e. on `ℛ_s`.** See the module docstring. -/
theorem ae_integral_regularPartHeatKernel_eq_of_kernel (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (μ : F.ConjugateHeatFlow) (x : F.SpaceTime) (s t : I)
    (hst : s < t) (htx : t ≤ x.time)
    (hμs : (μ.probability s : Measure (F.Slice s)) =
      F.kernel s x.time (hst.le.trans htx) x.point) :
    ∀ᵐ z ∂(μ.probability s : Measure (F.Slice s)), z ∈ regularSlice F s →
      ∫ y, F.regularPartHeatKernel ⟨t, y⟩ ⟨s, z⟩ ∂(μ.probability t : Measure (F.Slice t)) =
        F.regularPartHeatKernel x ⟨s, z⟩ := by
  obtain ⟨s, hsI⟩ := s
  refine ae_imp_of_forall_isOpen_of_secondCountable fun y hy => ?_
  obtain ⟨φ, hφ, ⟨q, ⟨t', ht'⟩⟩, hq⟩ := hy
  have hts : t' = s := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hq
  subst hts
  have hsO : t' ∈ φ.openTimes := ⟨ht', hφ⟩
  have hsm : ¬ IsGreatest I t' := fun hg => absurd (hg.2 t.2) (not_le.2 hst)
  have hacc : IsLeftAccumulationTime I t' := isLeftAccumulationTime_of_leftOpen hI hIl hsI
  have hemb := φ.isOpenEmbedding_slice_of_leftAccumulation ⟨t', ht'⟩ hacc
  have hmemb := φ.measurableEmbedding_slice_of_leftAccumulation ⟨t', ht'⟩ hacc
  have hyq : φ.slice ⟨t', ht'⟩ q = y := (φ.eq_slice_of_toSpaceTime_eq (t := ⟨_, ht'⟩) hq).2
  refine ⟨range (φ.slice ⟨t', ht'⟩), hemb.isOpen_range, ⟨q, hyq⟩, ?_⟩
  have hsx : t' < x.time := hst.trans_le htx
  have hae1 := integral_regularPartHeatKernel_ae_eq_nonterminalDensity hI hIl μ φ hsO hsm t hst
  have hc1 := comap_eq_withDensity_nonterminalDensity hI μ φ hsO hsm
  have hc2 := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl φ x hsO hsx
  set vol := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t') with hvol
  have heq : vol.withDensity (fun p => ENNReal.ofReal (nonterminalDensity hI μ
        (φ.toSpaceTime (p, ⟨t', hsO.1⟩)))) =
      vol.withDensity fun p => ENNReal.ofReal (F.regularPartHeatKernel x
        (φ.toSpaceTime (p, ⟨t', hsO.1⟩))) := by
    rw [← hc1, ← hc2]
    exact congrArg (Measure.comap (φ.slice ⟨t', hsO.1⟩)) hμs
  have := borelSpace_borelOf φ.Carrier
  have hm1 : Measurable fun p => ENNReal.ofReal (nonterminalDensity hI μ
      (φ.toSpaceTime (p, ⟨t', hsO.1⟩))) :=
    (continuous_nonterminalDensity hI μ φ hsO hsm).measurable.ennreal_ofReal
  have hm2 : Measurable fun p => ENNReal.ofReal (F.regularPartHeatKernel x
      (φ.toSpaceTime (p, ⟨t', hsO.1⟩))) :=
    (isChartDensityBefore_regularPartHeatKernel hI hIl x φ t' hsO hsx).1.measurable.ennreal_ofReal
  have : SecondCountableTopology φ.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin φ.dim)) φ.Carrier
  have : TopologicalSpace.MetrizableSpace φ.Carrier :=
    Manifold.metrizableSpace (𝓡 φ.dim) φ.Carrier
  have : LocallyCompactSpace φ.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) φ.Carrier
  have : IsLocallyFiniteMeasure vol := riemannianVolumeMeasure_isLocallyFiniteMeasure _
  have hae2 := (withDensity_eq_iff_of_sigmaFinite hm1.aemeasurable hm2.aemeasurable).1 heq
  have hreg : ∀ p, φ.toSpaceTime (p, ⟨t', hsO.1⟩) ∈ F.regularPart :=
    fun p => ⟨φ, hsO.2, _, rfl⟩
  set N := {p | ¬ (∫ y, F.regularPartHeatKernel ⟨t, y⟩ (φ.toSpaceTime (p, ⟨t', hsO.1⟩))
      ∂(μ.probability t : Measure (F.Slice t)) =
    F.regularPartHeatKernel x (φ.toSpaceTime (p, ⟨t', hsO.1⟩)))} with hN
  have hN0 : vol N = 0 := by
    refine ae_iff.1 ?_
    filter_upwards [hae1, hae2] with p h1 h2
    rw [h1]
    exact (ENNReal.ofReal_eq_ofReal_iff (nonterminalDensity_nonneg hI μ _)
      (regularPartHeatKernel_nonneg hI hIl (hreg p) hsx)).1 h2
  have hμN : (μ.probability ⟨t', hsI⟩ : Measure (F.Slice ⟨t', hsI⟩))
      (φ.slice ⟨t', ht'⟩ '' N) = 0 := by
    rw [← hmemb.comap_apply]
    have := congrArg (fun m : Measure φ.Carrier => m N) hc1
    simp only at this
    rw [this]
    exact withDensity_absolutelyContinuous _ _ hN0
  refine measure_mono_null (fun z hz => ?_) hμN
  obtain ⟨⟨p, rfl⟩, hne⟩ := Classical.not_imp.1 (show ¬ (_ → _) from hz)
  exact ⟨p, hne, rfl⟩

/-- **The entropy integral of the reproduction integral is that of `K(x; ·)`.** -/
theorem setIntegral_reproduction_eq_of_kernel (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (μ : F.ConjugateHeatFlow) (x : F.SpaceTime) (s t : I)
    (hst : s < t) (htx : t ≤ x.time)
    (hμs : (μ.probability s : Measure (F.Slice s)) =
      F.kernel s x.time (hst.le.trans htx) x.point) (c : ℝ) :
    ∫ z in regularSlice F s,
        (-Real.log (∫ y, F.regularPartHeatKernel ⟨t, y⟩ ⟨s, z⟩
          ∂(μ.probability t : Measure (F.Slice t))) - c)
      ∂(μ.probability s : Measure (F.Slice s)) =
    ∫ z in regularSlice F s, (-Real.log (F.regularPartHeatKernel x ⟨s, z⟩) - c)
      ∂F.kernel s x.time (hst.le.trans htx) x.point := by
  have hae := ae_integral_regularPartHeatKernel_eq_of_kernel hI hIl μ x s t hst htx hμs
  rw [hμs] at hae ⊢
  refine setIntegral_congr_ae (isOpen_regularSlice hI hIl s).measurableSet ?_
  filter_upwards [hae] with z hz hzG
  rw [hz hzG]

end RicciFlow.Bamler.Structure

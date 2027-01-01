/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashKernelCap
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # A transition-a.e. cap extends to every genuine regular chart point

The comap identity uses the same transition law and the native actual
regular kernel. No distinguished density or unweighted measure domination
is assumed.
-/
noncomputable section
open Set MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open RicciFlow.Analysis.Heat.SmoothKernel DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy.Closing
universe u v
attribute [local instance] borelOf

/-- Full-support chart volume and the literal native transition-density
identity extend a transition-a.e. kernel cap to every regular chart point. -/
theorem regular_kernel_cap_of_transition_ae_cap
    {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (φ : F.RegularChart) (x : F.SpaceTime) {s : ℝ}
    (hs : s ∈ φ.openTimes) (hsx : s < (x.time : ℝ))
    {B : ℝ} (hB : 0 ≤ B)
    (hcap : ∀ᵐ y ∂F.kernel ⟨s, φ.times_subset hs.1⟩ x.time hsx.le x.point,
      F.regularPartHeatKernel x ⟨⟨s, φ.times_subset hs.1⟩, y⟩ ≤ B) :
    ∀ p : φ.Carrier,
      F.regularPartHeatKernel x (φ.toSpaceTime (p, ⟨s, hs.1⟩)) ≤ B := by
  let : BorelSpace φ.Carrier := borelSpace_borelOf φ.Carrier
  let μ := F.kernel ⟨s, φ.times_subset hs.1⟩ x.time hsx.le x.point
  let f := φ.slice ⟨s, hs.1⟩
  let K (p : φ.Carrier) := F.regularPartHeatKernel x (φ.toSpaceTime (p, ⟨s, hs.1⟩))
  have hks := φ.mem_kernelTimes_of_mem_nhdsWithin hI hs.2
    (φ.times_subset hs.1) x.time.2 hsx
  have hK : Continuous K := (φ.continuous_kernelDensity x hks).congr
    (fun p => (regularPartHeatKernel_toSpaceTime_eq hI hIl φ x hs hsx p).symm)
  have hm : MeasurableSet {p : φ.Carrier | ¬K p ≤ B} := by
    simpa only [not_le] using (isOpen_lt continuous_const hK).measurableSet
  have hz : μ {y | ¬F.regularPartHeatKernel x ⟨⟨s, φ.times_subset hs.1⟩,y⟩ ≤ B} = 0 :=
    ae_iff.mp hcap
  have himage : f '' {p : φ.Carrier | ¬K p ≤ B} ⊆
      {y | ¬F.regularPartHeatKernel x ⟨⟨s, φ.times_subset hs.1⟩,y⟩ ≤ B} := by
    rintro y ⟨p, hp, rfl⟩
    exact hp
  have hzero : μ.comap f {p : φ.Carrier | ¬K p ≤ B} = 0 := by
    exact le_antisymm ((Measure.comap_apply_le f μ hm.nullMeasurableSet).trans
      ((measure_mono himage).trans_eq hz)) bot_le
  have hlocal : ∀ᵐ p ∂μ.comap f, K p ≤ B := ae_iff.mpr hzero
  have hdensity := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl φ x hs hsx
  change μ.comap f =
    (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)).withDensity
      (fun p => ENNReal.ofReal (K p)) at hdensity
  rw [hdensity] at hlocal
  let : (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (φ.metric s)
  exact continuous_density_cap_of_weighted_ae_cap
    (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)) hK hB hlocal


/-- Pointwise potential floors on one full-transition-mass family suffice
for a cap on every native regular chart, including charts not selected in
that family. All measures are the same actual moving-pole transition law. -/
theorem regular_kernel_cap_of_full_mass_chart_floors
    {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (φ : F.RegularChart) (pole : F.SpaceTime) {s : ℝ}
    (hs : s ∈ φ.openTimes) (hsx : s < (pole.time : ℝ))
    {ι : Type v} (ψ : ι → F.RegularChart) (hψ : ∀ i, s ∈ (ψ i).times)
    {C A : ℝ}
    (hfloor : ∀ i (p : (ψ i).Carrier),
      -C ≤ -Real.log (F.regularPartHeatKernel pole ((ψ i).toSpaceTime (p, ⟨s, hψ i⟩))) - A)
    (hfull : F.kernel ⟨s, φ.times_subset hs.1⟩ pole.time hsx.le pole.point
      (⋃ i, range ((ψ i).slice ⟨s, hψ i⟩ : (ψ i).Carrier →
        F.Slice ⟨s, φ.times_subset hs.1⟩)) = 1) :
    ∀ p : φ.Carrier,
      F.regularPartHeatKernel pole (φ.toSpaceTime (p, ⟨s,hs.1⟩)) ≤ Real.exp (C - A) := by
  let μ := F.kernel ⟨s, φ.times_subset hs.1⟩ pole.time hsx.le pole.point
  let : IsProbabilityMeasure μ :=
    (F.kernelProbability ⟨s, φ.times_subset hs.1⟩ pole.time hsx.le pole.point).property
  let U : Set (F.Slice ⟨s, φ.times_subset hs.1⟩) :=
    ⋃ i, range ((ψ i).slice ⟨s, hψ i⟩ : (ψ i).Carrier →
      F.Slice ⟨s, φ.times_subset hs.1⟩)
  have hacc := isLeftAccumulationTime_of_leftOpen hI hIl (φ.times_subset hs.1)
  have hU : IsOpen U := isOpen_iUnion fun i =>
    ((ψ i).isOpenEmbedding_slice (hψ i) hacc).isOpen_range
  change μ U = 1 at hfull
  have hmem : ∀ᵐ y ∂μ, y ∈ U := by
    exact ae_iff.mpr ((prob_compl_eq_zero_iff hU.measurableSet).mpr hfull)
  have hc : ∀ᵐ y ∂μ,
      F.regularPartHeatKernel pole ⟨⟨s,φ.times_subset hs.1⟩,y⟩ ≤ Real.exp (C - A) := by
    filter_upwards [hmem] with y hy
    obtain ⟨i,p,rfl⟩ := mem_iUnion.mp hy
    apply Real.le_exp_of_log_le
    have hf := hfloor i p
    change -C ≤ -Real.log (F.regularPartHeatKernel pole
      ⟨⟨s,φ.times_subset hs.1⟩,(ψ i).slice ⟨s, hψ i⟩ p⟩) - A at hf
    linarith
  exact regular_kernel_cap_of_transition_ae_cap hI hIl φ pole hs hsx
    (Real.exp_pos _).le hc

end RicciFlow.VolumeDichotomy.Closing

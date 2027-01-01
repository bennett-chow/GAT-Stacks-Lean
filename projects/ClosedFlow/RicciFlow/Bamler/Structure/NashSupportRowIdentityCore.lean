/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitPointedNash

/-! # The intrinsic pointed Nash entropy read in one regular chart

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection 15.1 (l.4531–4539) with the
smooth definition of `subsec_NN_WW` (l.1838–1847), and Bamler II, Theorem 9.12(f).

* `regularPartHeatKernel_toSpaceTime_eq_of_leftAccumulation`,
  `eq_regularPartHeatKernel_of_comap_eq_withDensity_of_leftAccumulation`: the heat kernel on the
  regular part in an admissible chart and its uniqueness, over an order-connected time set, with
  left accumulation required only at the time considered (not at every time).
* `limitPointedNash_eq_of_regularChart` (**the core**): if one admissible chart covers the slice
  `𝒳_{𝔱(z) - τ}`, the chart manifold is compact and `ν_{z; 𝔱(z) - τ}` has a positive continuous
  density `k` in it, then `𝒩_z(τ) = -∫ k log k - (n/2) log(4πτ) - n/2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal
universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} {F : MetricFlow.{u} I}

attribute [local instance] borelOf

/-- **The heat kernel in an admissible chart**, with left accumulation only at the time `s`. -/
theorem regularPartHeatKernel_toSpaceTime_eq_of_leftAccumulation (hI : I.OrdConnected)
    (φ : F.RegularChart) (x : F.SpaceTime) {s : ℝ} (hs : s ∈ φ.openTimes)
    (hsx : s < x.time) (hacc : IsLeftAccumulationTime I s) (p : φ.Carrier) :
    F.regularPartHeatKernel x (φ.toSpaceTime (p, ⟨s, hs.1⟩)) = φ.kernelDensity x s p := by
  set y := φ.toSpaceTime (p, ⟨s, hs.1⟩) with hydef
  have hyreg : F.IsRegularPoint y := φ.isRegularPoint (p, ⟨s, hs.1⟩) hs.2
  have hyt : (y.time : ℝ) = s := rfl
  have h : F.IsRegularPoint y ∧ (y.time : ℝ) < x.time := ⟨hyreg, hsx⟩
  have hsI : s ∈ I := φ.times_subset hs.1
  have hxI : (x.time : ℝ) ∈ I := x.time.2
  rw [regularPartHeatKernel, dite_eq_left h]
  set ψ := Classical.choose h.1 with hψdef
  have hψ := Classical.choose_spec h.1
  set q := Classical.choose hψ.2 with hqdef
  have hq : ψ.toSpaceTime q = y := Classical.choose_spec hψ.2
  have hq2 : (q.2 : ℝ) = s := (congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hq).trans hyt
  have hsψ : s ∈ ψ.kernelTimes x.time :=
    ψ.mem_kernelTimes_of_mem_nhdsWithin hI (hyt ▸ hψ.1) hsI hxI hsx
  have hsφ : s ∈ φ.kernelTimes x.time :=
    φ.mem_kernelTimes_of_mem_nhdsWithin hI hs.2 hsI hxI hsx
  have hq' : q = (q.1, ⟨s, hsψ.1⟩) := Prod.ext rfl (Subtype.ext hq2)
  have key := ψ.kernelDensity_eq_of_toSpaceTime_eq φ x hsψ hsφ hacc (p := q.1) (q := p)
    (by rw [← hq', hq])
  rw [← key]
  exact congrArg (fun r => ψ.kernelDensity x r q.1) hq2

/-- **Uniqueness of the heat kernel**, with left accumulation only at the time `s`: in an
admissible chart at `s < 𝔱(x)`, every continuous nonnegative density of `φ_s^* ν_{x;s}` is
`K(x; φ_s(·))`. -/
theorem eq_regularPartHeatKernel_of_comap_eq_withDensity_of_leftAccumulation
    (hI : I.OrdConnected) (φ : F.RegularChart) (x : F.SpaceTime) {s : ℝ}
    (hs : s ∈ φ.openTimes) (hsx : s < x.time) (hacc : IsLeftAccumulationTime I s)
    {w : φ.Carrier → ℝ} (hw : Continuous w) (hw0 : ∀ p, 0 ≤ w p)
    (hwμ : Measure.comap (φ.slice ⟨s, hs.1⟩)
        (F.kernel ⟨s, φ.times_subset hs.1⟩ x.time hsx.le x.point) =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)).withDensity
        fun p => ENNReal.ofReal (w p)) (p : φ.Carrier) :
    w p = F.regularPartHeatKernel x (φ.toSpaceTime (p, ⟨s, hs.1⟩)) := by
  have hsφ : s ∈ φ.kernelTimes x.time :=
    φ.mem_kernelTimes_of_mem_nhdsWithin hI hs.2 (φ.times_subset hs.1) x.time.2 hsx
  rw [regularPartHeatKernel_toSpaceTime_eq_of_leftAccumulation hI φ x hs hsx hacc p]
  exact RegularChart.density_eq_of_slice_eq φ φ hs.1 hs.1 hacc _ hw
    (φ.continuous_kernelDensity x hsφ) hw0 (φ.kernelDensity_nonneg x hsφ) hwμ
    (φ.comap_kernel_eq_withDensity_kernelDensity x hsφ) rfl

end Bamler.MetricFlow

namespace RicciFlow.Bamler.Structure

open _root_.Bamler _root_.Bamler.MetricFlow

/-- The entropy integral against a probability measure with a positive continuous density. -/
theorem integral_neg_log_sub_of_withDensity' {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] (hX : OpensMeasurableSpace X) (ν vol : Measure X)
    (hν1 : IsProbabilityMeasure ν)
    {k : X → ℝ} (hk : Continuous k) (hpos : ∀ p, 0 < k p)
    (hν : ν = vol.withDensity fun y => ENNReal.ofReal (k y)) (c : ℝ) :
    ∫ y, (-Real.log (k y) - c) ∂ν = -(∫ y, k y * Real.log (k y) ∂vol) - c := by
  have := hX
  have hlog : Continuous fun p => Real.log (k p) := hk.log fun p => (hpos p).ne'
  have hint : Integrable (fun p => Real.log (k p)) ν :=
    hlog.integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  rw [integral_sub (f := fun y => -Real.log (k y)) (g := fun _ => c) hint.neg (integrable_const c),
    integral_neg, integral_const]
  simp only [probReal_univ, one_smul]
  rw [hν, integral_withDensity_eq_integral_toReal_smul hk.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hfun : (fun p => (ENNReal.ofReal (k p)).toReal • Real.log (k p)) =
      fun p => k p * Real.log (k p) := by
    funext p
    rw [ENNReal.toReal_ofReal (hpos p).le, smul_eq_mul]
  rw [hfun]

variable {I : Set ℝ} {F : _root_.Bamler.MetricFlow.{u} I}

attribute [local instance] borelOf

/-- **The core: `𝒩_z(τ)` read in one admissible chart.** Let `I` be order-connected, `τ > 0`,
`s = 𝔱(z) - τ ∈ I` a left-accumulation time, and `φ` a regular chart, admissible at `s`, whose
slice map at `s` is onto `𝒳_s`, on a compact chart manifold. If `φ_s^* ν_{z;s} = k dg'_s` with
`k` positive and continuous, then
`𝒩_z(τ) = -∫ k log k dg'_s - (n/2) log(4πτ) - n/2`. -/
theorem limitPointedNash_eq_of_regularChart (hI : I.OrdConnected) (n : ℕ) (z : F.SpaceTime)
    {τ : ℝ} (hτ : 0 < τ) (hs : (z.time : ℝ) - τ ∈ I)
    (hacc : IsLeftAccumulationTime I ((z.time : ℝ) - τ)) (φ : F.RegularChart)
    (hsφ : (z.time : ℝ) - τ ∈ φ.openTimes)
    (hsurj : Function.Surjective (φ.slice ⟨_, hsφ.1⟩)) (hcpt : CompactSpace φ.Carrier)
    {k : φ.Carrier → ℝ} (hk : Continuous k) (hpos : ∀ p, 0 < k p)
    (hdens : Measure.comap (φ.slice ⟨_, hsφ.1⟩)
        (F.kernel ⟨_, hs⟩ z.time (sub_le_self _ hτ.le) z.point) =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric ((z.time : ℝ) - τ))).withDensity
        fun p => ENNReal.ofReal (k p)) :
    limitPointedNash F n z τ =
      -(∫ p, k p * Real.log (k p) ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier
          (φ.metric ((z.time : ℝ) - τ))) -
        (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) - (n : ℝ) / 2 := by
  have := hcpt
  have hlt : (z.time : ℝ) - τ < z.time := sub_lt_self _ hτ
  rw [limitPointedNash, dite_eq_left_of_eq_true (eq_true ⟨hτ, hs⟩)]
  have hR : regularSlice F ⟨_, hs⟩ = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨p, rfl⟩ := hsurj y
    exact φ.isRegularPoint (p, ⟨_, hsφ.1⟩) hsφ.2
  rw [hR, Measure.restrict_univ]
  set ν := F.kernel ⟨_, hs⟩ z.time (sub_le_self _ hτ.le) z.point with hνdef
  have hE : MeasurableEmbedding (φ.slice ⟨_, hsφ.1⟩) :=
    φ.measurableEmbedding_slice_of_leftAccumulation ⟨_, hsφ.1⟩ hacc
  have hmap : ν = (Measure.comap (φ.slice ⟨_, hsφ.1⟩) ν).map (φ.slice ⟨_, hsφ.1⟩) := by
    rw [hE.map_comap, hsurj.range_eq, Measure.restrict_univ]
  have hprob : IsProbabilityMeasure (Measure.comap (φ.slice ⟨_, hsφ.1⟩) ν) := by
    constructor
    have h1 : ν univ = 1 := measure_univ
    rw [hmap, Measure.map_apply hE.measurable MeasurableSet.univ, preimage_univ] at h1
    exact h1
  have hker : ∀ p, F.regularPartHeatKernel z (φ.toSpaceTime (p, ⟨_, hsφ.1⟩)) = k p := fun p =>
    (eq_regularPartHeatKernel_of_comap_eq_withDensity_of_leftAccumulation hI φ z hsφ hlt hacc
      hk (fun p => (hpos p).le) hdens p).symm
  rw [hmap, hE.integral_map]
  have hcongr : (fun p => -Real.log (F.regularPartHeatKernel z
        ⟨⟨_, hs⟩, φ.slice ⟨_, hsφ.1⟩ p⟩) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)) =
      fun p => -Real.log (k p) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) := by
    funext p
    rw [← hker p]
    rfl
  rw [hcongr, integral_neg_log_sub_of_withDensity'
    (borelSpace_borelOf φ.Carrier).opensMeasurable _ _ hprob hk hpos
    hdens]

end RicciFlow.Bamler.Structure

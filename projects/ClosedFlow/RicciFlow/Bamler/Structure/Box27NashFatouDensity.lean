/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelTwoVariable

/-! # The reproduction integral is the density of a conjugate heat flow, chartwise

Bamler II (Inventiones 2023), Theorem 9.12 (d), (f), and the reproduction formula
`μ_s = ∫ ν_{y;s} dμ_t(y)` (journal Definition 3.13), as used in Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, l.646–648 (`dμ_{∞,t} = K(x_∞; ·) dg_t` read through the reproduction formula).

`integral_regularPartHeatKernel_ae_eq_nonterminalDensity`: for a metric flow `F` over a
left-open interval, a conjugate heat flow `μ`, a regular chart `φ`, a non-terminal time
`s ∈ φ.openTimes` and a later time `t`, for `dg'_s`-a.e. `p`,
`∫ K(y; φ(p, s)) dμ_t(y) = v(φ(p, s))`, with `v = nonterminalDensity` the continuous density of
`μ`.

Proof. Write `w(p) = ∫ K(y; φ(p, s)) dμ_t(y)`. The function `(p, y) ↦ K(y; φ(p, s))` is continuous
in `p` (`isChartDensityBefore_regularPartHeatKernel`) and measurable in `y`
(`measurable_regularPartHeatKernel_left`), hence jointly measurable, and bounded in `y`
(`exists_bound_regularPartHeatKernel_left`). For measurable `B`, the reproduction formula, the
kernel densities `φ_s^* ν_{y;s} = K(y; φ(·, s)) dg'_s`
(`comap_kernel_eq_withDensity_regularPartHeatKernel`) and Tonelli give
`μ_s(φ_s(B)) = ∫_B w dg'_s`, so `φ_s^* μ_s = w dg'_s`. Also `φ_s^* μ_s = v(φ(·, s)) dg'_s`
(`comap_eq_withDensity_nonterminalDensity`), and densities against the σ-finite `dg'_s` agree
a.e.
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

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **The reproduction integral is the density, chartwise a.e.** See the module docstring. -/
theorem integral_regularPartHeatKernel_ae_eq_nonterminalDensity (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (μ : F.ConjugateHeatFlow) (φ : F.RegularChart) {s : ℝ}
    (hs : s ∈ φ.openTimes) (hsm : ¬ IsGreatest I s) (t : I) (hst : s < t) :
    ∀ᵐ p ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s),
      ∫ y, F.regularPartHeatKernel ⟨t, y⟩ (φ.toSpaceTime (p, ⟨s, hs.1⟩))
          ∂(μ.probability t : Measure (F.Slice t)) =
        nonterminalDensity hI μ (φ.toSpaceTime (p, ⟨s, hs.1⟩)) := by
  have := borelSpace_borelOf φ.Carrier
  have : LocallyCompactSpace φ.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) φ.Carrier
  have : TopologicalSpace.MetrizableSpace φ.Carrier :=
    Manifold.metrizableSpace (𝓡 φ.dim) φ.Carrier
  have : SecondCountableTopology φ.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin φ.dim)) φ.Carrier
  set vol := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s) with hvol
  have : IsLocallyFiniteMeasure vol := riemannianVolumeMeasure_isLocallyFiniteMeasure _
  have hsI : s ∈ I := φ.times_subset hs.1
  set S : I := ⟨s, hsI⟩ with hSdef
  have hST : S ≤ t := hst.le
  have hacc := isLeftAccumulationTime_of_leftOpen hI hIl hsI
  have hemb := φ.measurableEmbedding_slice_of_leftAccumulation ⟨s, hs.1⟩ hacc
  set k : φ.Carrier → F.Slice t → ℝ := fun p y =>
    F.regularPartHeatKernel ⟨t, y⟩ (φ.toSpaceTime (p, ⟨s, hs.1⟩)) with hk
  have hkc : ∀ y, Continuous fun p => k p y := fun y =>
    (isChartDensityBefore_regularPartHeatKernel hI hIl ⟨t, y⟩ φ s hs hst).1
  have hreg : ∀ p, φ.toSpaceTime (p, ⟨s, hs.1⟩) ∈ F.regularPart :=
    fun p => ⟨φ, hs.2, _, rfl⟩
  have hkm : ∀ p, Measurable (k p) := fun p =>
    measurable_regularPartHeatKernel_left hI hIl (hreg p) t hst
  have hk0 : ∀ p y, 0 ≤ k p y := fun p y =>
    regularPartHeatKernel_nonneg hI hIl (hreg p) hst
  have hjm : Measurable (Function.uncurry k) :=
    measurable_uncurry_of_continuous_of_measurable hkc hkm
  have hint : ∀ p, Integrable (k p) (μ.probability t : Measure (F.Slice t)) := fun p => by
    obtain ⟨B, hB⟩ := exists_bound_regularPartHeatKernel_left hI hIl (hreg p) (τ := t) hst
    exact Integrable.of_bound (hkm p).aestronglyMeasurable B
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hB ⟨t, y⟩ le_rfl)
  set w : φ.Carrier → ℝ := fun p => ∫ y, k p y ∂(μ.probability t : Measure (F.Slice t))
    with hw
  have hwe : ∀ p, ENNReal.ofReal (w p) =
      ∫⁻ y, ENNReal.ofReal (k p y) ∂(μ.probability t : Measure (F.Slice t)) := fun p =>
    ofReal_integral_eq_lintegral_ofReal (hint p) (ae_of_all _ (hk0 p))
  have hwm : Measurable fun p => ENNReal.ofReal (w p) := by
    simp only [hwe]
    exact (hjm.ennreal_ofReal).lintegral_prod_right'
  -- `φ_s^* μ_s = w dg'_s`
  have hcomap : Measure.comap (φ.slice ⟨s, hs.1⟩) (μ.probability S : Measure (F.Slice S)) =
      vol.withDensity fun p => ENNReal.ofReal (w p) := by
    ext B hB
    rw [hemb.comap_apply, μ.reproduction S t hST,
      Measure.bind_apply (hemb.measurableSet_image' hB)
        (ProbabilityTheory.Kernel.measurable _).aemeasurable, withDensity_apply _ hB]
    have h1 : ∀ y : F.Slice t, F.kernel S t hST y (φ.slice ⟨s, hs.1⟩ '' B) =
        ∫⁻ p in B, ENNReal.ofReal (k p y) ∂vol := fun y => by
      rw [← hemb.comap_apply]
      have hc := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl φ ⟨t, y⟩ hs hst
      exact (congrArg (fun m : Measure φ.Carrier => m B) hc).trans (withDensity_apply _ hB)
    simp only [h1, hwe]
    exact lintegral_lintegral_swap
      ((hjm.ennreal_ofReal.comp measurable_swap).aemeasurable)
  have hc2 := comap_eq_withDensity_nonterminalDensity hI μ φ hs hsm
  have heq : vol.withDensity (fun p => ENNReal.ofReal (w p)) =
      vol.withDensity fun p => ENNReal.ofReal (nonterminalDensity hI μ
        (φ.toSpaceTime (p, ⟨s, hs.1⟩))) := hcomap.symm.trans hc2
  have hvm : Measurable fun p => ENNReal.ofReal (nonterminalDensity hI μ
      (φ.toSpaceTime (p, ⟨s, hs.1⟩))) :=
    (continuous_nonterminalDensity hI μ φ hs hsm).measurable.ennreal_ofReal
  have hae := (withDensity_eq_iff_of_sigmaFinite hwm.aemeasurable hvm.aemeasurable).1 heq
  filter_upwards [hae] with p hp
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (hk0 p))
    (nonterminalDensity_nonneg hI μ _)).1 hp

end RicciFlow.Bamler.Structure

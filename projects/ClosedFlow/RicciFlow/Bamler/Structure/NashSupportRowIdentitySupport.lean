/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashSupportRowIdentityCore
import RicciFlow.Bamler.MetricFlow.ConjugateSupportFlowIsometry
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift

/-! # The intrinsic pointed Nash entropy on a support pair, read in an ambient chart

For a metric flow `F₀` over `D`, a conjugate heat flow `μ` of `F₀` and a time set `X ⊆ D`, the
flow of the support pair of `μ` restricted to `X` carries every regular chart `c` of `F₀` over a
time set `J' ⊆ X` (open in `X`, left-open) at whose times `μ` has full support: carry `c` through
the support identification (`ofConjugateHeatFlowSupportFlowIsometry`) and lift it from `J'` to
`X` (`liftTimeRestrictionOfLeftAccumulation`). A density of `ν_{x;s}` in `c` is a density of the
support row in the lifted chart, so the core `limitPointedNash_eq_of_regularChart` applies.

* `limitPointedNash_restrictSupport_eq_of_regularChart`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal
universe u

namespace RicciFlow.Bamler.Structure

variable {D X J : Set ℝ} {F₀ : _root_.Bamler.MetricFlow.{u} D}

attribute [local instance] borelOf

/-- **`𝒩_z(τ)` on a support pair through an ambient chart.** Let `μ` be a conjugate heat flow of
`F₀` over `D`, `X ⊆ D` order-connected, and `J ⊆ X` open in `X` and left-open, with
`supp μ_t = 𝒳_t` for `t ∈ J`. Let `c` be a regular chart of `F₀` over `J`, admissible in `X` at
`s = 𝔱(z) - τ` (a left-accumulation time of `X`), whose slice map at `s` is onto, on a compact
chart manifold, with `c_s^* ν_{z;s} = k dg'_s`, `k` positive and continuous. Then `𝒩_z(τ)` of
the support pair restricted to `X` is `-∫ k log k dg'_s - (n/2) log(4πτ) - n/2`. -/
theorem limitPointedNash_restrictSupport_eq_of_regularChart (μ : F₀.ConjugateHeatFlow)
    (hX : X ⊆ D) (hXo : X.OrdConnected) (hJX : J ⊆ X)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set X))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t)
    (hfull : ∀ t : J, (μ.probability ⟨t, hX (hJX t.2)⟩ :
      Measure (F₀.Slice ⟨t, hX (hJX t.2)⟩)).support = univ)
    (c : (F₀.restrict (hJX.trans hX)).RegularChart) (n : ℕ)
    (z : ((ofConjugateHeatFlowSupport μ).flow.restrict hX).SpaceTime) {τ : ℝ} (hτ : 0 < τ)
    (hs : (z.time : ℝ) - τ ∈ X) (hacc : IsLeftAccumulationTime X ((z.time : ℝ) - τ))
    (hsc : (z.time : ℝ) - τ ∈ c.times) (hcn : c.times ∈ 𝓝[X] ((z.time : ℝ) - τ))
    (hsurj : Function.Surjective (c.slice ⟨_, hsc⟩)) (hcpt : CompactSpace c.Carrier)
    {k : c.Carrier → ℝ} (hk : Continuous k) (hpos : ∀ p, 0 < k p)
    (hdens : Measure.comap (c.slice ⟨_, hsc⟩)
        (F₀.kernel ⟨_, hX hs⟩ ⟨z.time, hX z.time.2⟩ (sub_le_self _ hτ.le) z.point.val) =
      (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric ((z.time : ℝ) - τ))).withDensity
        fun p => ENNReal.ofReal (k p)) :
    limitPointedNash ((ofConjugateHeatFlowSupport μ).flow.restrict hX) n z τ =
      -(∫ p, k p * Real.log (k p) ∂riemannianVolumeMeasure (𝓡 c.dim) c.Carrier
          (c.metric ((z.time : ℝ) - τ))) -
        (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) - (n : ℝ) / 2 := by
  let iso := ofConjugateHeatFlowSupportFlowIsometry μ (hJX.trans hX) hfull
  let c' : (((ofConjugateHeatFlowSupport μ).flow.restrict hX).restrict hJX).RegularChart :=
    c.mapFlowIsometry iso.symm
  let ψ : ((ofConjugateHeatFlowSupport μ).flow.restrict hX).RegularChart :=
    c'.liftTimeRestrictionOfLeftAccumulation hopen hleft
  have hsψ : (z.time : ℝ) - τ ∈ ψ.openTimes := ⟨hsc, hcn⟩
  let e := (iso.symm.slice ⟨_, c.times_subset hsc⟩).toHomeomorph.toMeasurableEquiv
  have hsurjψ : Function.Surjective (ψ.slice ⟨_, hsψ.1⟩) :=
    (iso.symm.slice ⟨_, c.times_subset hsc⟩).surjective.comp hsurj
  refine limitPointedNash_eq_of_regularChart hXo n z hτ hs hacc ψ hsψ hsurjψ hcpt hk hpos ?_
  have hmapk := μ.restrictSupport_map_kernel ⟨_, hX hs⟩ ⟨z.time, hX z.time.2⟩
    (sub_le_self _ hτ.le) z.point
  have hcomp := Measure.comap_comap
    (fun A hA => (c.measurableEmbedding_slice_of_sigmaCompact hsc).measurableSet_image.mpr hA)
    e.injective (fun A hA => e.measurableSet_image.mpr hA)
    (((ofConjugateHeatFlowSupport μ).flow.restrict hX).kernel ⟨_, hs⟩ z.time
      (sub_le_self _ hτ.le) z.point)
  refine hcomp.symm.trans ?_
  refine (congrArg (Measure.comap (c.slice ⟨_, hsc⟩)) (MeasurableEquiv.map_symm e).symm).trans ?_
  exact (congrArg (Measure.comap (c.slice ⟨_, hsc⟩)) hmapk).trans hdens

end RicciFlow.Bamler.Structure

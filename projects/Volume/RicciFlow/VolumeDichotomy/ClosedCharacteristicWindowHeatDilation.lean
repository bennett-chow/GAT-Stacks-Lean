/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicFiniteKernelDilation
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketPotentialRestriction
import RicciFlow.VolumeDichotomy.ClosedLimitHeatDensityRestriction

/-! # Ordinary heat dilation in the literal original strict-past charts

A common finite window is supplied on a late closed presentation. Its
limit charts lift through the actual time restriction without changing
carrier, metric or slice maps. Both the potential and the ordinary kernel
are read from the original strict past; the same positive multiplier acts
on both negative physical clocks.
-/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- The prescribed finite-window regular chart, as an original strict-past
chart. Its carrier, times, metric and spatial slice maps are literal. -/
abbrev closedWindowRegularChartLift {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} {a b : ℝ}
    (top : b ≤ 0)
    (times : (Q.restrict (inter_subset_left : Iic (0 : ℝ) ∩ Ioo a b ⊆ Iic 0)).times = Ioo a b)
    (φ : (Q.restrict (inter_subset_left : Iic (0 : ℝ) ∩ Ioo a b ⊆ Iic 0)).flow.RegularChart) :
    (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow.RegularChart := by
  let R := Q.restrict (inter_subset_left : Iic (0 : ℝ) ∩ Ioo a b ⊆ Iic 0)
  let O := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
  let incl : R.times ⊆ O.times := fun _ hs => ⟨(times.le hs).2.trans_le top, hs.2⟩
  have op : IsOpen R.times := times.symm ▸ isOpen_Ioo
  exact φ.liftTimeRestrictionOfLeftAccumulation (hJI := incl)
    (op.preimage continuous_subtype_val)
    (fun t => isLeftAccumulationTime_of_isOpen op t.property)

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option backward.isDefEq.respectTransparency false in
private theorem window_pull_density_eq_lifted_original
    (full : Q.times = Iic 0) {a b : ℝ} (top : b ≤ 0)
    (times : (restrictFamily P.poleRows (Ioo a b) none).times = Ioo a b)
    (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) {q : ℝ} (hq : q ∈ interior K.lim.times) (x : K.lim.Carrier) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hR : R.times.OrdConnected := times.symm ▸ ordConnected_Ioo
    let O := P.originalOpenPairs none
    let hO : O.times.OrdConnected := ordConnected_Iio.inter (full.symm ▸ ordConnected_Iic)
    pullFun K.lim id (nonterminalDensity hR R.conjugate) (q,x) =
      pullFun (closedWindowRegularChartLift top times K.lim) id
        (nonterminalDensity hO O.conjugate) (q,x) := by
  intro R hR O hO
  have eqn := P.original_window_distinguished_density_eq_strictPast full top times σ K hq x
  simp only [SmoothConvergence.pullFun, closedWindowRegularChartLift,
    RegularChart.liftTimeRestrictionOfLeftAccumulation, id_eq]
  rw [dite_eq_left (interior_subset hq), dite_eq_left (interior_subset hq)]
  exact eqn

set_option backward.isDefEq.respectTransparency false in
/-- Simultaneously multiplying the two negative clocks by any admissible
positive parameter gives the inverse-square ordinary heat weight in dimension
four, for the ORIGINAL strict-past density and kernel on the literal lifted
comparison charts. The finite common window must be obtained on a late tail;
no full-window condition on early original rows is inferred here. -/
theorem original_window_kernel_dilation_on_native_characteristics {ε : ℕ → ℝ}
    (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    {a b : ℝ} (top : b ≤ 0)
    (times : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (strict : StrictMono σ)
    (A B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (W₀ : Opens A.lim.Carrier) (W₁ : Opens B.lim.Carrier)
    (γ : ℝ → W₀) (η : ℝ → W₁) (W : ℝ)
    {U V J : Set ℝ} (openU : IsOpen U) (openV : IsOpen V)
    (openJ : IsOpen J) (connected : IsPreconnected J)
    (source : U ⊆ interior A.lim.times) (target : V ⊆ interior B.lim.times)
    (smoothγ : ContMDiffOn 𝓘(ℝ) (𝓡 A.lim.dim) 1 γ U)
    {s t : ℝ} (prior : s < t)
    (admissible : ∀ r ∈ J, 0 < r ∧ r * s ∈ U ∧ r * t ∈ V) :
    let O := P.originalOpenPairs none
    let hO : O.times.OrdConnected := ordConnected_Iio.inter (full.symm ▸ ordConnected_Iic)
    let φ₀ := closedWindowRegularChartLift top (times none) A.lim
    let φ₁ := closedWindowRegularChartLift top (times none) B.lim
    let f₀ (q : ℝ) (y : W₀) := -Real.log
      (pullFun φ₀ id (nonterminalDensity hO O.conjugate) (q,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W
    let f₁ (q : ℝ) (x : W₁) := -Real.log
      (pullFun φ₁ id (nonterminalDensity hO O.conjugate) (q,x.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W
    (∀ q ∈ U, HasMFDerivAt 𝓘(ℝ) (𝓡 A.lim.dim) γ q
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (-gradientFun ((A.lim.metric q).restrictOpen W₀) (f₀ q) (γ q)))) →
    (∀ q ∈ V, HasMFDerivAt 𝓘(ℝ) (𝓡 B.lim.dim) η q
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (-gradientFun ((B.lim.metric q).restrictOpen W₁) (f₁ q) (η q)))) →
    let k (r : ℝ) := φ₁.chartValue (fun z => φ₀.chartValue (O.flow.regularPartHeatKernel z)
      (r*s) (γ (r*s)).val) (r*t) (η (r*t)).val
    ∀ m ∈ J, ∀ n ∈ J, m^2 * k m = n^2 * k n := by
  intro O hO φ₀ φ₁ f₀ f₁ velocity₀ velocity₁ k m hm n hn
  let R := restrictFamily P.poleRows (Ioo a b) none
  let hR : R.times.OrdConnected := (times none).symm ▸ ordConnected_Ioo
  let raw (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) (D : Opens K.lim.Carrier) (q : ℝ) (y : D) :=
    -Real.log (pullFun K.lim id (nonterminalDensity hR R.conjugate) (q,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q))
  have gradients (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) (D : Opens K.lim.Carrier) {q : ℝ}
      (hq : q ∈ interior K.lim.times) (y : D) :
      gradientFun ((K.lim.metric q).restrictOpen D)
        (fun z : D => -Real.log (pullFun (closedWindowRegularChartLift top (times none) K.lim)
          id (nonterminalDensity hO O.conjugate) (q,z.val)) -
          (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W) y =
        gradientFun ((K.lim.metric q).restrictOpen D) (raw K D q) y := by
    let : SigmaCompactSpace D := RegularChart.sigmaCompactSpace_opens K.lim D
    have smooth :=
      (P.tangent_regular_chart_gradient_soliton vanish good top times σ strict K D hq).1
    have equal : (fun z : D => -Real.log
        (pullFun (closedWindowRegularChartLift top (times none) K.lim) id
          (nonterminalDensity hO O.conjugate) (q,z.val)) -
        (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W) =
        fun z => raw K D q z - W := by
      funext z
      rw [← P.window_pull_density_eq_lifted_original full top (times none) σ K hq z.val]
    rw [equal, gradientFun_sub _ (smooth.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      gradientFun_const, sub_zero]
  have first (q : ℝ) (hq : q ∈ U) : HasMFDerivAt 𝓘(ℝ) (𝓡 A.lim.dim) γ q
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (-gradientFun ((A.lim.metric q).restrictOpen W₀) (raw A W₀ q) (γ q))) := by
    have eqn := velocity₀ q hq
    change HasMFDerivAt 𝓘(ℝ) (𝓡 A.lim.dim) γ q
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun ((A.lim.metric q).restrictOpen W₀)
        (f₀ q) (γ q))) at eqn
    rwa [gradients A W₀ (source hq) (γ q)] at eqn
  have second (q : ℝ) (hq : q ∈ V) : HasMFDerivAt 𝓘(ℝ) (𝓡 B.lim.dim) η q
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (-gradientFun ((B.lim.metric q).restrictOpen W₁) (raw B W₁ q) (η q))) := by
    have eqn := velocity₁ q hq
    change HasMFDerivAt 𝓘(ℝ) (𝓡 B.lim.dim) η q
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun ((B.lim.metric q).restrictOpen W₁)
        (f₁ q) (η q))) at eqn
    rwa [gradients B W₁ (target hq) (η q)] at eqn
  have old := P.tangent_regular_ordinary_kernel_finite_characteristic_dilation vanish good dim top
    times σ strict A B W₀ W₁ γ η openU openV openJ connected source target smoothγ prior
    admissible first second m hm n hn
  let includeTime : R.times ⊆ O.times := fun _ hs => ⟨((times none).le hs).2.trans_le top, hs.2⟩
  have pastO (q : ℝ) (hq : q ∈ O.times) : ∃ u ∈ O.times, u < q := by
    change q < 0 ∧ q ∈ Q.times at hq
    refine ⟨q-1, ?_, by linarith⟩
    change q-1 < 0 ∧ q-1 ∈ Q.times
    exact ⟨by linarith [hq.1],full.ge (by change q-1 ≤ 0; linarith [hq.1])⟩
  have pastR (q : ℝ) (hq : q ∈ R.times) : ∃ u ∈ R.times, u < q := by
    have band := (times none).le hq
    obtain ⟨u, left, right⟩ := exists_between band.1
    exact ⟨u,(times none).ge ⟨left,right.trans band.2⟩,right⟩
  have openR : IsOpen R.times := (times none).symm ▸ isOpen_Ioo
  let windowKernel (r : ℝ) := B.lim.chartValue
    (fun z => A.lim.chartValue (R.flow.regularPartHeatKernel z) (r*s) (γ (r*s)).val)
      (r*t) (η (r*t)).val
  have sameKernel (r : ℝ) (hr : r ∈ J) : windowKernel r = k r := by
    have hs := source (admissible r hr).2.1
    have ht := target (admissible r hr).2.2
    have hsOpen : r*s ∈ A.lim.openTimes :=
      ⟨interior_subset hs, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs)⟩
    have restriction := regularPartHeatKernel_restrict_chart (F := O.flow) hO pastO
      includeTime hR (openR.preimage continuous_subtype_val) pastR
      (B.lim.toSpaceTime ((η (r*t)).val,⟨r*t,interior_subset ht⟩)) A.lim hsOpen
      (mul_lt_mul_of_pos_left prior (admissible r hr).1) (γ (r*s)).val
    simp only [windowKernel, k, φ₀, φ₁, closedWindowRegularChartLift,
      RegularChart.liftTimeRestrictionOfLeftAccumulation, RegularChart.chartValue]
    rw [dite_eq_left (interior_subset ht), dite_eq_left (interior_subset hs),
      dite_eq_left (interior_subset ht), dite_eq_left (interior_subset hs)]
    exact restriction
  rw [← sameKernel m hm, ← sameKernel n hn]
  exact old

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy

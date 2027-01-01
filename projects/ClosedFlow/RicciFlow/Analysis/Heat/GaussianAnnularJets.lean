/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.GaussianLocalJets
import RicciFlow.Analysis.Integration.GaussianAnnularBound

/-!
# Actual finite spatial jets of annular Gaussian averages

Vanishing of the actual amplitude throughout an inner fiber ball, on the open
observation domain, gives vanishing of every spatial jet there by locality.
The normalized annular integral bound then gives exponential decay without
loss of spatial derivatives.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace DifferentialGeometry.Analysis
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Actual spatial jets inherit an inner zero region of a scalar amplitude.
Only the original open observation domain is used. -/
theorem iteratedFDeriv_eq_zero_of_inner_fiber_zero
    {U : Set E} (hU : IsOpen U) {L : Set V} {ρ : ℝ} {f : E → V → ℝ}
    (hzero : ∀ x ∈ U, ∀ v ∈ L, ‖v‖ < ρ → f x v = 0)
    {x : E} (hx : x ∈ U) {v : V} (hv : v ∈ L) (hr : ‖v‖ < ρ) (q : ℕ) :
    iteratedFDeriv ℝ q (fun y => f y v) x = 0 := by
  have hz : (fun y => f y v) =ᶠ[𝓝 x] (0 : E → ℝ) := by
    filter_upwards [hU.mem_nhds hx] with y hy using hzero y hy v hv hr
  simpa only [iteratedFDeriv_zero, Pi.zero_apply] using
    (hz.iteratedFDeriv ℝ q).eq_of_nhds

/-- A finite spatial input-jet bound and an actual inner zero region produce
an exponentially small bound for the actual Gaussian output jet. -/
theorem norm_gaussianSpatialAverage_indicator_jet_le_of_inner_zero
    {L : Set V} (hL : IsCompact L) {U : Set E} (hU : IsOpen U)
    {m : ℕ} (f : E → V → ℝ)
    (hf : ∀ v ∈ L, ContDiffOn ℝ m (fun x => f x v) U)
    (hjets : ∀ q ≤ m, ContinuousOn
      (fun z : E × V => iteratedFDeriv ℝ q (fun x => f x z.2) z.1) (U ×ˢ L))
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hzero : ∀ x ∈ U, ∀ v ∈ L, ‖v‖ < ρ → f x v = 0)
    {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : q ≤ m) {x : E} (hx : x ∈ U)
    {B : ℝ} (hBn : 0 ≤ B)
    (hB : ∀ v ∈ L, ‖iteratedFDeriv ℝ q (fun y => f y v) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ q (fun x => gaussianSpatialAverage h (L.indicator (f x))) x‖ ≤
      (2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-ρ ^ 2 / (8 * h)) * B := by
  rw [(gaussianSpatialAverage_indicator_contDiffOn_and_jets hL hU f hf hjets hh).2
    q hq x hx |>.2]
  have hc : ContinuousOn (fun v => iteratedFDeriv ℝ q (fun y => f y v) x) L :=
    (hjets q hq).comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hv => ⟨hx, hv⟩)
  exact GaussianFourier.norm_normalized_gaussian_setIntegral_le_of_annular_support
    hh hρ hBn (hc.aestronglyMeasurable hL.measurableSet)
    ((ae_restrict_mem hL.measurableSet).mono hB)
    ((ae_restrict_mem hL.measurableSet).mono (fun v hv hr =>
      iteratedFDeriv_eq_zero_of_inner_fiber_zero hU hzero hx hv hr q))

end DifferentialGeometry.Analysis

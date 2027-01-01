/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeZeroExtension
import RicciFlow.Analysis.Sobolev.RelaxedSlopeRestriction
import RicciFlow.Analysis.Sobolev.RelaxedSlopeLevelSets
import RicciFlow.Analysis.Estimates.MetricTestRecovery
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

/-!
# Exact open-set restriction of the canonical relaxed slope

Supported Lipschitz multiplication and actual zero extension recover the reverse
restriction inequality locally. A countable open cover then identifies the local
canonical slope with the restriction of the global one. No finite total measure
or quadraticity assumption is needed. The energy identity follows for every
finite-energy class on a proper metric Borel space.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

private theorem minimalRelaxedSlope_le_restricted_of_cutoff {μ : Measure X} {s : Set X}
    (hs : MeasurableSet s) (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞)
    {H : Lp ℝ 2 (μ.restrict s)} (hH : IsRelaxedSlope (μ.restrict s) (Lp.restrictL2 μ s u) H)
    (ψ : X →ᵇ ℝ) {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (hsupp : tsupport (ψ : X → ℝ) ⊆ s) {A : Set X}
    (hA : IsOpen A) (hAs : A ⊆ s) (hone : ∀ x ∈ A, ψ x = 1) :
    ∀ᵐ x ∂μ, x ∈ A → minimalRelaxedSlope u hu x ≤ H x := by
  obtain ⟨w, R, hR, hw, hrepr⟩ := hH.exists_lipschitz_mul_zeroExtend hs ψ hψ hsupp
  let v := Lp.zeroExtend hs w
  have hv : cheegerEnergy μ v ≠ ∞ := hR.cheegerEnergy_ne_top
  have hloc := minimalRelaxedSlope_locality u v hu hv
  have hmin := (Lp.coeFn_le _ _).mpr (minimalRelaxedSlope_le v hv hR)
  filter_upwards [hloc, hmin, Lp.coeFn_zeroExtend hs w, Lp.coeFn_zeroExtend hs R,
    (ae_restrict_iff' hs).mp hw, (ae_restrict_iff' hs).mp hrepr,
    (ae_restrict_iff' hs).mp (Lp.coeFn_restrictL2 μ s u)] with x hx hmx hwx hRx hwx' hRx' hux
  intro hxA
  have hxs := hAs hxA
  have hvx : v x = u x := by
    rw [show v x = s.indicator w x from hwx, indicator_of_mem hxs, hwx' hxs,
      hone x hxA, one_mul, hux hxs]
  have hnear : (ψ : X → ℝ) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [hA.mem_nhds hxA] with y hy
    exact hone y hy
  have hslope : asymptoticLipschitz ψ x = 0 := by
    rw [asymptoticLipschitz_congr hnear, asymptoticLipschitz_const]
  have hRval : Lp.zeroExtend hs R x = H x := by
    rw [hRx, indicator_of_mem hxs, hRx' hxs, hone x hxA, abs_one, one_mul,
      hslope, ENNReal.toReal_zero, zero_mul, add_zero]
  exact (hx hvx.symm).le.trans (hmx.trans_eq hRval)

end MeasureTheory

namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

/-- The canonical relaxed slope is unchanged by restriction to an open set. -/
theorem minimalRelaxedSlope_open_restrict {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) {s : Set X} (hs : IsOpen s) :
    minimalRelaxedSlope (Lp.restrictL2 μ s u) (cheegerEnergy_restrict_ne_top u hu s) =
      Lp.restrictL2 μ s (minimalRelaxedSlope u hu) := by
  classical
  let H := minimalRelaxedSlope (Lp.restrictL2 μ s u) (cheegerEnergy_restrict_ne_top u hu s)
  have hH := (minimalRelaxedSlope_spec (Lp.restrictL2 μ s u)
    (cheegerEnergy_restrict_ne_top u hu s)).1
  have hlocal (z : s) : ∃ A : Set X, IsOpen A ∧ z.val ∈ A ∧ A ⊆ s ∧
      ∀ᵐ x ∂μ, x ∈ A → minimalRelaxedSlope u hu x ≤ H x := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs z.val z.property
    obtain ⟨χ, hχ, hχc, hχsupp, _, hχone⟩ :=
      RicciFlow.Analysis.Estimates.exists_lipschitz_radial_cutoff z.val
        (show ε / 4 < ε / 2 by linarith) (isCompact_closedBall z.val (ε / 2))
    let ψ : X →ᵇ ℝ := ofCompactSupport χ hχ.continuous hχc
    have hsup : tsupport (ψ : X → ℝ) ⊆ s :=
      hχsupp.trans ((closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hball)
    have hAs : ball z.val (ε / 4) ⊆ s :=
      (ball_subset_ball (by linarith : ε / 4 ≤ ε)).trans hball
    refine ⟨ball z.val (ε / 4), isOpen_ball, mem_ball_self (by positivity), hAs, ?_⟩
    exact minimalRelaxedSlope_le_restricted_of_cutoff hs.measurableSet u hu hH ψ hχ hsup
      isOpen_ball hAs (fun x hx => hχone x (ball_subset_closedBall hx))
  choose A hAo hAz hAs hAe using hlocal
  have hcover : s ⊆ ⋃ z : s, A z := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hAz ⟨x, hx⟩⟩
  obtain ⟨c, hc, hcov⟩ :=
    (HereditarilyLindelofSpace.isLindelof s).elim_countable_subcover A hAo hcover
  have hall : ∀ᵐ x ∂μ, ∀ z ∈ c, x ∈ A z → minimalRelaxedSlope u hu x ≤ H x :=
    (ae_ball_iff hc).mpr (fun z hz => hAe z)
  have hlo : ∀ᵐ x ∂μ.restrict s, minimalRelaxedSlope u hu x ≤ H x := by
    apply (ae_restrict_iff' hs.measurableSet).mpr
    filter_upwards [hall] with x hx hxs
    obtain ⟨z, hz, hxa⟩ := mem_iUnion₂.mp (hcov hxs)
    exact hx z hz hxa
  apply le_antisymm (minimalRelaxedSlope_restrict_le u hu s)
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [hlo, Lp.coeFn_restrictL2 μ s (minimalRelaxedSlope u hu)] with x hx hy
  exact hy.le.trans hx


/-- Open restriction has exactly the energy carried by the global canonical slope. -/
theorem cheegerEnergy_open_restrict_eq {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) {s : Set X} (hs : IsOpen s) :
    cheegerEnergy (μ.restrict s) (Lp.restrictL2 μ s u) =
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∫ x in s, minimalRelaxedSlope u hu x ^ 2 ∂μ) := by
  rw [(minimalRelaxedSlope_spec (Lp.restrictL2 μ s u)
    (cheegerEnergy_restrict_ne_top u hu s)).2,
    minimalRelaxedSlope_open_restrict u hu hs, Lp.restrictL2_norm_sq]

end MeasureTheory

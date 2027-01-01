/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNativeClockDerivativeOffOriginalZeroRadius
import RicciFlow.VolumeDichotomy.Closing.OriginalNativeClockDense

/-! # Monotonicity of the physical clock potential on the entire native regular set -/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- On every native strict-past regular chart the age-weighted distinguished potential
has nonpositive derivative on every physical clock line, including over points in the
original zero-radius locus. -/
theorem native_clock_derivative_nonpositive_everywhere
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) :
    let R := P.originalOpenPairs none
    let ord := (P.original_strict_past_setting full (hdim.symm ▸ conc)).ordConnected_times none
    ∀ (φ : R.flow.RegularChart) (q : ℝ) (y : φ.Carrier), q ∈ interior φ.times →
      ∃ d ≤ 0, HasDerivAt (fun r => ageWeightedClockPotentialValue (Module.finrank ℝ E) W r
        (pullFun φ id (nonterminalDensity ord R.conjugate) (r, y))) d q := by
  intro R ord φ q y hq
  let v := nonterminalDensity ord R.conjugate
  let trace (p : φ.Carrier) (s : ℝ) := ageWeightedClockPotentialValue (Module.finrank ℝ E) W s
    (pullFun φ id v (s,p))
  have off := P.native_clock_derivative_off_original_zero_radius full (hdim.symm ▸ conc)
    pole hε good W anchor φ q hq
  have sign : deriv (trace y) q ≤ 0 :=
    P.native_clock_derivative_nonpos_of_off_original_zero_radius hdim full pole conc h17 hthree
      φ W hq (fun p hp => by
        obtain ⟨d,nonpos,atPoint⟩ := off p hp
        exact atPoint.deriv.trans_le nonpos) y
  exact ⟨_,sign,(Closing.native_age_weighted_clock_differentiableAt R ord inter_subset_left
    φ (Module.finrank ℝ E) W hq y).hasDerivAt⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

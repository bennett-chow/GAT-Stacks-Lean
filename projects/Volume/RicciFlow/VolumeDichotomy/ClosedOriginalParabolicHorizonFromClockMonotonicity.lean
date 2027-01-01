/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedParabolicNeighborhoodOnOriginalTail
import RicciFlow.VolumeDichotomy.ClosedDistinguishedDensityOnUnscathedClockBall

/-! # Full short forward horizons from the distinguished physical clock inequality -/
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

set_option maxHeartbeats 1400000 in
-- The unscathed neighborhood and the density are read on the same original strict past.
/-- Monotonicity on the physical clock lines excludes the early-disappearance alternative
of Bamler II, Theorem 9.24, and gives every prescribed short forward horizon. -/
theorem strict_past_full_parabolic_horizon_of_native_clock_derivative
    (full : Q.times = Iic 0) (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (pole : Q.HasSingletonSlice 0) (W : ℝ)
    (clock : let R := P.originalOpenPairs none
      let ord := (P.original_strict_past_setting full conc).ordConnected_times none
      ∀ (φ : R.flow.RegularChart) (q : ℝ) (y : φ.Carrier), q ∈ interior φ.times →
        ∃ d ≤ 0, HasDerivAt (fun r => ageWeightedClockPotentialValue (Module.finrank ℝ E) W r
          (pullFun φ id (nonterminalDensity ord R.conjugate) (r, y))) d q)
    (X : ∀ o, (P.originalOpenPairs o).flow.SpaceTime)
    (conv : P.originalOpenComparison.PointConvergesWithin (fun o => (X o).time)
      (fun o => (X o).point) ∅) {l : ℝ} (pos : 0 < l)
    (radius : ∀ᶠ i in atTop, ENNReal.ofReal l ≤ P.rowCurvatureRadius i
      (P.originalOpenPoint (some i) (X (some i)))) :
    let A := P.original_strict_past_setting full conc
    let I := A.ordConnected_times
    let N := P.originalOpenPairs_nontrivial full
    let C := A.regularPartsCompatible'
    let S := regularSpacetime I N C none
    let z := X none
    ∃ r : ℝ, 0 < r ∧ ∀ δ ∈ Ioc (0 : ℝ) (r ^ 2), (z.time : ℝ) + δ ≤ 0 →
      ∃ reg : z ∈ (P.originalOpenPairs none).flow.regularPart,
        let p := (⟨z,reg⟩ : (P.originalOpenPairs none).flow.regularPart)
        Subtype.val '' S.openParabolicNbhd p r (r ^ 2) δ ⊆
          smoothSet P.originalOpenComparison ∅ I N C ∧
        S.IsOpenUnscathed p r (r ^ 2) δ ∧
        S.RmBoundedOn (S.openParabolicNbhd p r (r ^ 2) δ) (r ^ 2)⁻¹ := by
  intro A I N C S z
  obtain ⟨r,rp,tubes⟩ := P.strict_past_parabolic_neighborhood_at_positive_original_radius
    full conc pole X conv pos radius
  refine ⟨r,rp,?_⟩
  intro δ dI cap
  obtain ⟨reg,T,hT,cover,safe,curv,early⟩ := tubes δ dI cap
  refine ⟨reg,?_⟩
  by_cases eq : T = δ
  · subst δ
    exact ⟨cover,safe,curv⟩
  have short := lt_of_le_of_ne hT.2 eq
  let p := (⟨z,reg⟩ : (P.originalOpenPairs none).flow.regularPart)
  let R := P.originalOpenPairs none
  have neg : (z.time : ℝ) + T < 0 := (add_lt_add_right short _).trans_le cap
  have times : R.times = Iio (0 : ℝ) := P.originalOpenPairs_times full none
  exact False.elim ((distinguished_density_cannot_disappear_on_unscathed_ball R times
    (I none) (N none) (C none) (Module.finrank ℝ E) W clock p rp (sq_pos_of_pos rp) hT.1
    (half_pos rp) neg safe) (early short (r/2) (half_lt_self rp)))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalGermOnAnOpenChartInterval
import RicciFlow.VolumeDichotomy.ClosedCharacteristicWindowHeatDilation
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNativeChartGerms
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNativeSmoothCurves

/-! # Reading an original calibrated trajectory on a prescribed comparison window -/

noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal

universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option backward.isDefEq.respectTransparency false in
/-- A path in the comparison window whose image follows an original calibrated
characteristic has the original-row physical germ. It suffices that a prescribed
comparison chart contains the point at the reference time. The local coordinate
curve is constructed afresh using that chart and agrees with the given path. -/
theorem original_native_velocity_gives_prescribed_window_germ
    {H : ℝ≥0} (conc : Q.flow.IsHConcentrated H) (full : Q.times = Iic 0)
    {a b : ℝ} (hb : b ≤ 0)
    (times : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (W : ℝ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    {q : ℝ} (hq : q ∈ interior K.lim.times) (p : K.lim.Carrier) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let O := P.originalOpenPairs none
    let inc : R.times ⊆ O.times := fun _ ht => ⟨((times none).le ht).2.trans_le hb,ht.2⟩
    let embed (z : R.flow.SpaceTime) := (O.flow.restrictSpaceTimeEquiv inc z).val
    let ord : O.times.OrdConnected := (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
    ∀ (c : ℝ → R.flow.regularPart), (c q).val = K.lim.toSpaceTime (p,⟨q,interior_subset hq⟩) →
      ∀ (φ : O.flow.RegularChart) (U : Opens φ.Carrier) (γ : ℝ → U)
        (_ : q ∈ interior φ.times),
      let f (s : ℝ) (y : U) := -Real.log
        (pullFun φ id (nonterminalDensity ord O.conjugate) (s,y.val)) -
        (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-s)) - W
      (∀ᶠ s in 𝓝 q, HasMFDerivAt 𝓘(ℝ) (𝓡 φ.dim) γ s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun ((φ.metric s).restrictOpen U) (f s) (γ s)))) →
      (∀ᶠ s in 𝓝 q, ∃ hs : s ∈ interior φ.times,
        embed (c s).val = φ.toSpaceTime ((γ s).val,⟨s,interior_subset hs⟩)) →
      P.HasPhysicalCharacteristicAt times σ W c q := by
  intro R O inc embed ord c atPoint φ U γ inner f vel rep
  let B := closedWindowRegularChartLift (Q := Q) hb (times none) K.lim
  let V : Opens B.Carrier := ⊤
  let n := Module.finrank ℝ E
  let y : V := ⟨p,mem_univ _⟩
  have past : O.times ⊆ Iio (0 : ℝ) := fun _ ht => ht.1
  obtain ⟨l,r,η,mid,sub,_,start,ode⟩ := closedNativeChart_exists_smooth_calibrated_characteristic
    O ord past n W B V q hq y
  have same : φ.toSpaceTime ((γ q).val,⟨q,interior_subset inner⟩) =
      B.toSpaceTime ((η q).val,⟨q,interior_subset hq⟩) := by
    rw [start,← rep.self_of_nhds.choose_spec,atPoint]
    rfl
  have localODE := Filter.Eventually.mono (isOpen_Ioo.mem_nhds mid) (fun s hs => ode s hs)
  have germ := closedNativeChart_calibrated_characteristic_germs_agree O ord
    (IsHConcentrated.restrict Q.flow conc inter_subset_right) past n W φ B U V
    inner hq γ η same vel localODE
  refine ⟨K,V,η,hq,?_,?_⟩
  · filter_upwards [localODE,isOpen_interior.mem_nhds hq] with s hs live
    let hR : R.times.OrdConnected := (times none).symm ▸ ordConnected_Ioo
    have value (z : V) :
        pullFun K.lim id (nonterminalDensity hR R.conjugate) (s,z.val) =
          pullFun B id (nonterminalDensity ord O.conjugate) (s,z.val) := by
      have den := P.original_window_distinguished_density_eq_strictPast full hb (times none) σ
        K live z.val
      simp only [SmoothConvergence.pullFun,B,closedWindowRegularChartLift,
        RegularChart.liftTimeRestrictionOfLeftAccumulation,id_eq]
      rw [dite_eq_left (interior_subset live),dite_eq_left (interior_subset live)]
      exact den
    have eqf : (fun z : V => -Real.log (pullFun K.lim id (nonterminalDensity hR R.conjugate)
        (s,z.val)) - (n : ℝ)/2 * Real.log (4*Real.pi*(0-s)) - W) =
        (fun z : V => -Real.log (pullFun B id (nonterminalDensity ord O.conjugate)
          (s,z.val)) - (n : ℝ)/2 * Real.log (4*Real.pi*(0-s)) - W) :=
      funext fun z => by rw [value]
    change HasMFDerivAt 𝓘(ℝ) (𝓡 B.dim) η s ((1 : ℝ →L[ℝ] ℝ).smulRight
      (-gradientFun ((B.metric s).restrictOpen V) (fun z : V =>
        -Real.log (pullFun K.lim id (nonterminalDensity hR R.conjugate) (s,z.val)) -
          (n : ℝ)/2 * Real.log (4*Real.pi*(0-s)) - W) (η s)))
    rw [eqf]
    exact hs
  · have cast : Tendsto (Subtype.val : ↥(univ : Set ℝ) → ℝ) (𝓝 ⟨q,mem_univ q⟩) (𝓝 q) :=
      continuous_subtype_val.continuousAt
    filter_upwards [cast.eventually rep,cast.eventually germ] with s represented equal
    obtain ⟨hr,original⟩ := represented
    obtain ⟨_,hs,hit⟩ := equal
    refine ⟨hs,?_⟩
    apply (O.flow.restrictSpaceTimeEquiv inc).injective
    apply Subtype.ext
    exact original.trans hit

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

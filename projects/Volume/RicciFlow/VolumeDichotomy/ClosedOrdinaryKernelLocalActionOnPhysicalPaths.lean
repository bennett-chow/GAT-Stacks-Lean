/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOffDiagonalActionOnCalibratedCharacteristic
import RicciFlow.VolumeDichotomy.ClosedPhysicalGermInAnyPrescribedChart

/-! # A fixed-pole ordinary-kernel comparison near a chart-changing physical trajectory -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option maxHeartbeats 850000 in
-- The chart for the earlier moving point can be chosen after the fixed later pole.
/-- Near any strictly positive age the physical weighted two-point kernel is monotone.
The local velocity and kinetic-energy estimates are consequences of the trajectory germ
and the soliton identities. The fixed pole and its comparison chart do not move. -/
theorem physical_characteristic_local_fixed_pole_action
    {H : ℝ≥0} (conc : Q.flow.IsHConcentrated H) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (A B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) (pair : HeatKernelPairTendsto A B)
    (p : A.lim.Carrier) {T : ℝ} (ht : T ∈ A.lim.times)
    {r : ℝ} (pos : 0 < r) (hy : T - r ∈ interior B.lim.times) (y : B.lim.Carrier) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let n := (Module.finrank ℝ E : ℝ)
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := nonterminalDensity hI R.conjugate
    let z := A.lim.toSpaceTime (p,⟨T,ht⟩)
    ∀ c : ℝ → R.flow.regularPart, P.HasPhysicalCharacteristicAt htimes σ W c (T - r) →
      (c (T - r)).val = B.lim.toSpaceTime (y,⟨T - r,interior_subset hy⟩) →
      ∀ C : ℝ, (-Real.log (v (c (T - r)).val) -
        n / 2 * Real.log (4 * Real.pi * (0 - (T - r))) - W) / (0 - T) ≤ C →
      ∃ O : Set ℝ, IsOpen O ∧ r ∈ O ∧ MonotoneOn (fun s =>
        closedOrdinaryKernelActionWeight n C s
          (R.flow.regularPartHeatKernel z (c (T - s)).val)) O := by
  intro R n hI v z c germ hit C cap
  let U : Opens B.lim.Carrier := ⊤
  let x : U := ⟨y,trivial⟩
  let : SigmaCompactSpace U := RegularChart.sigmaCompactSpace_opens B.lim U
  obtain ⟨γ,_,localData⟩ := P.physical_characteristic_chart_coordinates_at conc hb htimes σ hσ W
    B U hy x c germ hit
  obtain ⟨l,u,mid,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp localData
  let J := Ioo l u
  have inside (q : ℝ) (hq : q ∈ J) : q ∈ interior B.lim.times := (sub hq).choose
  have eq (q : ℝ) (hq : q ∈ J) : (c q).val =
      B.lim.toSpaceTime ((γ q).val,⟨q,interior_subset (inside q hq)⟩) := (sub hq).choose_spec.1
  have vel (q : ℝ) (hq : q ∈ J) := (sub hq).choose_spec.2
  let O := Ioi 0 ∩ ((fun s : ℝ => T - s) ⁻¹' J)
  refine ⟨O,isOpen_Ioi.inter (isOpen_Ioo.preimage (continuous_const.sub continuous_id)),
    ⟨pos,mid⟩,?_⟩
  intro i hi j hj le
  rcases le.eq_or_lt with rfl | lt
  · rfl
  have ord : T - j ≤ T - i := sub_le_sub_left lt.le T
  have band : Icc (T - j) (T - i) ⊆ J :=
    fun q hq => ⟨hj.2.1.trans_le hq.1,hq.2.trans_lt hi.2.2⟩
  have result := P.tangent_fixed_pole_action_on_calibrated_segment hε good hb htimes σ hσ A B
    pair p ht U W anchor γ isOpen_Ioo isPreconnected_Ioo inside
    (fun q hq => (vel q hq).mdifferentiableAt) hi.1 lt band
    (fun q hq => by rw [(vel q hq).mfderiv]; exact one_smul ℝ _) (T - r) mid C
  have value := cap
  rw [eq _ mid] at value
  have localCap := result (by
    simpa only [SmoothConvergence.pullFun,dite_eq_left (interior_subset (inside _ mid)),id_eq]
      using value)
  change closedOrdinaryKernelActionWeight n C i (R.flow.regularPartHeatKernel z (c (T - i)).val) ≤
    closedOrdinaryKernelActionWeight n C j (R.flow.regularPartHeatKernel z (c (T - j)).val)
  rw [eq _ hi.2,eq _ hj.2]
  exact localCap

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

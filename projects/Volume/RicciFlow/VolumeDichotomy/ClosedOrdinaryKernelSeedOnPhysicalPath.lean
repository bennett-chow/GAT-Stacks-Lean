/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalGermInAnyPrescribedChart
import RicciFlow.VolumeDichotomy.ClosedRegularCharacteristicKernelLower

/-! # The ordinary kernel lower bound near the pole of a chart-changing trajectory -/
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

set_option maxHeartbeats 750000 in
-- Recover the pole and the earlier kernel point on the same prescribed comparison chart.
/-- Arbitrarily small positive ages on the actual geometric path satisfy the calibrated
lower bound with its original pole. The cost is the actual normalized density at that pole. -/
theorem ordinary_kernel_near_physical_characteristic_pole
    {H : ℝ≥0} (conc : Q.flow.IsHConcentrated H) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (A : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) (pair : HeatKernelPairTendsto A A)
    (p : A.lim.Carrier) {T : ℝ} (ht : T ∈ interior A.lim.times) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let n := (Module.finrank ℝ E : ℝ)
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := nonterminalDensity hI R.conjugate
    ∀ c : ℝ → R.flow.regularPart, P.HasPhysicalCharacteristicAt htimes σ W c T →
      (c T).val = A.lim.toSpaceTime (p,⟨T,interior_subset ht⟩) →
      let C := (-Real.log (v (c T).val) - n / 2 * Real.log (4 * Real.pi * (0 - T)) - W) /
        (0 - T)
      ∃ δ > 0, ∀ r ∈ Ioo 0 δ, Real.exp (-(C * r / 3) - n / 2 * Real.log (4 * Real.pi * r)) ≤
        R.flow.regularPartHeatKernel (c T).val (c (T - r)).val := by
  intro R n hI v c germ hit C
  let U : Opens A.lim.Carrier := ⊤
  let x : U := ⟨p,trivial⟩
  let : SigmaCompactSpace U := RegularChart.sigmaCompactSpace_opens A.lim U
  obtain ⟨γ,_,rep⟩ := P.physical_characteristic_chart_coordinates_at conc hb htimes σ hσ W A U
    ht x c germ hit
  obtain ⟨l,u,mid,localData⟩ := mem_nhds_iff_exists_Ioo_subset.mp rep
  have inside (q : ℝ) (hq : q ∈ Ioo l u) : q ∈ interior A.lim.times := (localData hq).choose
  have eq (q : ℝ) (hq : q ∈ Ioo l u) : (c q).val =
      A.lim.toSpaceTime ((γ q).val,⟨q,interior_subset (inside q hq)⟩) :=
    (localData hq).choose_spec.1
  have vel (q : ℝ) (hq : q ∈ Ioo l u) := (localData hq).choose_spec.2
  refine ⟨T - l,sub_pos.mpr mid.1,?_⟩
  intro r hr
  have htr : T - r < T := sub_lt_self T hr.1
  have prior : l < T - r := by linarith only [hr.2]
  have early : T - r ∈ Ioo l u := ⟨prior,htr.trans mid.2⟩
  have seed := P.tangent_regular_characteristic_kernel_lower hε good hb htimes σ hσ A pair U W
    anchor γ prior htr mid.2 inside (fun q hq => (vel q hq).mdifferentiableAt)
    (fun q hq => by rw [(vel q hq).mfderiv]; exact one_smul ℝ _)
  dsimp only [C]
  rw [eq _ mid,eq _ early]
  simpa only [SmoothConvergence.pullFun,dite_eq_left (interior_subset ht),id_eq,
    sub_sub_cancel] using seed

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

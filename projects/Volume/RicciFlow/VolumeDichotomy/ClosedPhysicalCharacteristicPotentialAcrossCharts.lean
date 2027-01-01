/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalGermOnAnOpenChartInterval

/-! # Conservation of the original calibrated potential through changes of chart -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
  {a b : ℝ} (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
  (σ : ℕ → ℕ) (W : ℝ)
local notation "R" => restrictFamily P.poleRows (Ioo a b) none

/-- On its regular domain, physical time on the trajectory is exactly its parameter. -/
theorem physical_characteristicAt_time (c : ℝ → (R).flow.regularPart) (q : ℝ)
    (germ : P.HasPhysicalCharacteristicAt htimes σ W c q) : ((c q).val.time : ℝ) = q := by
  obtain ⟨K,U,γ,ht,der,rep⟩ := germ
  obtain ⟨_,eq⟩ := rep.self_of_nhds
  exact congrArg (fun z : (R).flow.SpaceTime => (z.time : ℝ)) eq

/-- Along the physical regular trajectory, the calibrated potential is locally constant.
The chart representing the velocity is used only in a neighborhood of the given time. -/
theorem physical_characteristicAt_potential_constant {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (hb : b ≤ 0) (hσ : StrictMono σ) (c : ℝ → (R).flow.regularPart) (q : ℝ)
    (germ : P.HasPhysicalCharacteristicAt htimes σ W c q) :
    let hI : (R).times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := nonterminalDensity hI (R).conjugate
    let F (r : ℝ) := -Real.log (v (c r).val) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-r)) - W
    ∀ᶠ r in 𝓝 q, F r = F q := by
  intro hI v F
  obtain ⟨K,U,γ,ht,der,rep⟩ := germ
  let : SigmaCompactSpace U := RegularChart.sigmaCompactSpace_opens K.lim U
  have lift : Continuous (fun z : ℝ => (⟨z,mem_univ z⟩ : (univ : Set ℝ))) :=
    Continuous.subtype_mk continuous_id _
  have codes : ∀ᶠ r in 𝓝 q, ∃ hr : r ∈ K.lim.times,
      (c r).val = K.lim.toSpaceTime ((γ r).val,⟨r,hr⟩) := (lift.tendsto q) rep
  obtain ⟨l,u,qi,hood⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (Filter.inter_mem (isOpen_interior.mem_nhds ht) (der.and codes))
  have inside (r : ℝ) (hr : r ∈ Ioo l u) := (hood hr).1
  have vel (r : ℝ) (hr : r ∈ Ioo l u) := (hood hr).2.1
  have constant := P.tangent_regular_chart_calibrated_potential_on_characteristic hε good hb
    htimes σ hσ K U W γ isOpen_Ioo isPreconnected_Ioo inside
    (fun r hr => (vel r hr).mdifferentiableAt)
    (fun r hr => by rw [(vel r hr).mfderiv]; exact one_smul ℝ _)
  have identify (r : ℝ) (hr : r ∈ Ioo l u) : F r =
      -Real.log (pullFun K.lim id v (r,(γ r).val)) -
        (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-r)) - W := by
    obtain ⟨had,coord⟩ := (hood hr).2.2
    simp only [F, SmoothConvergence.pullFun, dite_eq_left had, id_eq, coord]
  filter_upwards [isOpen_Ioo.mem_nhds qi] with r hr
  exact (identify r hr).trans ((constant r hr q qi).trans (identify q qi).symm)

/-- The same normalized density potential is conserved over the entire connected
regular lifetime. This includes paths without a single chart covering their image. -/
theorem physical_characteristic_potential_equal_on_connected_set {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (hb : b ≤ 0) (hσ : StrictMono σ) (c : ℝ → (R).flow.regularPart)
    {J : Set ℝ} (pre : IsPreconnected J)
    (path : ∀ q ∈ J, P.HasPhysicalCharacteristicAt htimes σ W c q)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    let hI : (R).times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := nonterminalDensity hI (R).conjugate
    let F (r : ℝ) := -Real.log (v (c r).val) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-r)) - W
    F s = F t := by
  intro hI v F
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp pre
  have lc : IsLocallyConstant (fun r : J => F r.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro q
    exact continuous_subtype_val.continuousAt (x := q)
      (P.physical_characteristicAt_potential_constant htimes σ W hε good hb hσ c q (path q q.2))
  exact lc.apply_eq_of_preconnectedSpace ⟨s,hs⟩ ⟨t,ht⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

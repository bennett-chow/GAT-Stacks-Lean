/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalGermOnAnOpenChartInterval

/-! # Representing a physical soliton trajectory in any prescribed chart containing its point -/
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

/-- A member of the heat-comparison atlas can be specified after the geometric trajectory
has been chosen. The solution of its physical ODE represents that same spacetime trajectory
on a full neighborhood, including its derivative and the original time coordinate. -/
theorem physical_characteristic_chart_coordinates_at
    {H : ℝ≥0} (conc : Q.flow.IsHConcentrated H) {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (W : ℝ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (U : Opens K.lim.Carrier) {t : ℝ} (ht : t ∈ interior K.lim.times) (x : U) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI R.conjugate)
    let f (r : ℝ) (y : U) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (0 - r)) - W
    ∀ c : ℝ → R.flow.regularPart, P.HasPhysicalCharacteristicAt htimes σ W c t →
      (c t).val = K.lim.toSpaceTime (x.val,⟨t,interior_subset ht⟩) →
      ∃ γ : ℝ → U, γ t = x ∧ ∀ᶠ r in 𝓝 t, ∃ hr : r ∈ interior K.lim.times,
        (c r).val = K.lim.toSpaceTime ((γ r).val,⟨r,interior_subset hr⟩) ∧
        HasMFDerivAt 𝓘(ℝ) (𝓡 K.lim.dim) γ r ((1 : ℝ →L[ℝ] ℝ).smulRight
          (-gradientFun ((K.lim.metric r).restrictOpen U) (f r) (γ r))) := by
  intro R hI v f c germ atPoint
  let Z (r : ℝ) (y : U) := -gradientFun ((K.lim.metric r).restrictOpen U) (f r) y
  have smooth := P.tangent_regular_chart_characteristic_field_smooth hb htimes σ hσ K U W
  have hood : interior K.lim.times ×ˢ (univ : Set U) ∈ 𝓝 (t,x) :=
    (isOpen_interior.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩
  obtain ⟨l,u,η,mid,start,der⟩ := exists_local_time_dependent_regular_characteristic Z t x
    ((smooth.contMDiffAt hood).of_le (by simp))
  obtain ⟨B,V,γ,hB,dγ,codes⟩ := germ
  have rep := (Continuous.subtype_mk continuous_id (fun r : ℝ => mem_univ r)).tendsto t
  have coords : ∀ᶠ r in 𝓝 t, ∃ hr : r ∈ B.lim.times,
      (c r).val = B.lim.toSpaceTime ((γ r).val,⟨r,hr⟩) := rep codes
  obtain ⟨_,hit⟩ := coords.self_of_nhds
  have de : ∀ᶠ r in 𝓝 t, HasMFDerivAt 𝓘(ℝ) (𝓡 K.lim.dim) η r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Z r (η r))) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds mid) der
  have same := P.tangent_regular_characteristics_agree_on_chart_overlap conc hb htimes σ hσ
    B K V U hB ht γ η W (by rw [start]; exact hit.symm.trans atPoint) dγ de
  refine ⟨η,start,?_⟩
  filter_upwards [coords,same,isOpen_interior.mem_nhds ht,de] with r co eq hr vel
  exact ⟨hr,co.choose_spec.trans eq.choose_spec.choose_spec,vel⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

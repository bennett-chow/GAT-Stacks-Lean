/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCalibratedGermRestriction
import RicciFlow.VolumeDichotomy.ClosedTangentLocalRegularCharacteristics

/-! # An actual physical characteristic interval through a specified regular chart point -/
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

/-- An ambiently parameterized path has the prescribed calibrated velocity germ
at the indicated time. Only values near this time enter this condition. -/
abbrev HasPhysicalCharacteristicAt (c : ℝ → (R).flow.regularPart) (t : ℝ) : Prop :=
  P.HasCalibratedCharacteristicGerm htimes σ W
    (fun q : (univ : Set ℝ) => c q.val) ⟨t,mem_univ t⟩

/-- Through any prescribed interior chart point one obtains a physical regular path
on an open interval. No behavior at a finite end of a maximal interval is assumed. -/
theorem exists_open_physical_characteristic_interval (hb : b ≤ 0) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (U : Opens K.lim.Carrier) {t : ℝ} (ht : t ∈ interior K.lim.times) (x : U) :
    let t' : K.lim.openTimes := ⟨t,interior_subset ht,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩
    ∃ (J : Set ℝ) (c : ℝ → (R).flow.regularPart), IsOpen J ∧ IsPreconnected J ∧ t ∈ J ∧
      c t = K.lim.toRegularPartChart (x.val,t') ∧
      ∀ q ∈ J, P.HasPhysicalCharacteristicAt htimes σ W c q := by
  classical
  intro t'
  let hI : (R).times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
  let v := pullFun K.lim id (nonterminalDensity hI (R).conjugate)
  let f (r : ℝ) (y : U) := -Real.log (v (r,y.val)) -
    (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-r)) - W
  let Z (r : ℝ) (y : U) := -gradientFun ((K.lim.metric r).restrictOpen U) (f r) y
  have smooth := P.tangent_regular_chart_characteristic_field_smooth hb htimes σ hσ K U W
  have near : interior K.lim.times ×ˢ (univ : Set U) ∈ 𝓝 (t,x) :=
    (isOpen_interior.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩
  obtain ⟨l,u,γ,tu,initial,velocity⟩ := exists_local_time_dependent_regular_characteristic Z t x
    ((smooth.contMDiffAt near).of_le (by simp))
  obtain ⟨p,r,inner,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds ht)
  let J := Ioo (max l p) (min u r)
  have tJ : t ∈ J := ⟨max_lt tu.1 inner.1,lt_min tu.2 inner.2⟩
  have reg (q : ℝ) (hq : q ∈ J) : q ∈ interior K.lim.times :=
    sub ⟨(le_max_right l p).trans_lt hq.1,hq.2.trans_le (min_le_right u r)⟩
  have ot (q : ℝ) (hq : q ∈ J) : q ∈ K.lim.openTimes :=
    ⟨interior_subset (reg q hq),mem_nhdsWithin_of_mem_nhds
      (mem_interior_iff_mem_nhds.mp (reg q hq))⟩
  let c (q : ℝ) := if hq : q ∈ J then K.lim.toRegularPartChart ((γ q).val,⟨q,ot q hq⟩)
    else K.lim.toRegularPartChart (x.val,t')
  refine ⟨J,c,isOpen_Ioo,isPreconnected_Ioo,tJ,?_,?_⟩
  · simp only [c,dite_eq_left tJ,initial]
    rfl
  · intro q hq
    refine ⟨K,U,γ,reg q hq,?_,?_⟩
    · filter_upwards [isOpen_Ioo.mem_nhds hq] with s hs
      exact velocity s ⟨(le_max_left l p).trans_lt hs.1,hs.2.trans_le (min_le_left u r)⟩
    · have win : ∀ᶠ z : (univ : Set ℝ) in 𝓝 ⟨q,mem_univ q⟩, z.val ∈ J :=
        continuous_subtype_val.continuousAt (isOpen_Ioo.mem_nhds hq)
      filter_upwards [win] with z hz
      exact ⟨interior_subset (reg _ hz),by simp only [c,dite_eq_left hz]; rfl⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

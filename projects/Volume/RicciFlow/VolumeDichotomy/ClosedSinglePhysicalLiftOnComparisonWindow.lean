/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalGermIntoPhysicalWindow

/-! # A single physical lift of a native trajectory across the comparison charts -/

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
/-- Pointwise coverage by the prescribed finite-window charts gives one lift of the
entire original trajectory across chart changes. Every time inside the open strip
has its own calibrated physical germ, even when the row chart changes there. -/
theorem original_single_physical_lift_across_window_charts
    {H : ℝ≥0} (conc : Q.flow.IsHConcentrated H) (full : Q.times = Iic 0)
    {a b : ℝ} (hb : b ≤ 0)
    (times : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (W : ℝ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) {J : Set ℝ} (openJ : IsOpen J) (nonempty : J.Nonempty) :
    let O := P.originalOpenPairs none
    let R := restrictFamily P.poleRows (Ioo a b) none
    let inc : R.times ⊆ O.times := fun _ ht => ⟨((times none).le ht).2.trans_le hb,ht.2⟩
    let embed (p : R.flow.SpaceTime) := (O.flow.restrictSpaceTimeEquiv inc p).val
    let ord : O.times.OrdConnected := (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
    ∀ z : ℝ → O.flow.SpaceTime,
      (∀ q ∈ J, ∃ i, ∃ y : (K i).lim.Carrier, ∃ hq : q ∈ interior (K i).lim.times,
        (closedWindowRegularChartLift hb (times none) (K i).lim).toSpaceTime
          (y,⟨q,interior_subset hq⟩) = z q) →
      (∀ q ∈ J, ∃ (φ : O.flow.RegularChart) (U : Opens φ.Carrier) (γ : ℝ → U)
        (_ : q ∈ interior φ.times),
        let f (s : ℝ) (y : U) := -Real.log
          (pullFun φ id (nonterminalDensity ord O.conjugate) (s,y.val)) -
          (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-s)) - W
        (∀ᶠ s in 𝓝 q, HasMFDerivAt 𝓘(ℝ) (𝓡 φ.dim) γ s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun ((φ.metric s).restrictOpen U) (f s) (γ s)))) ∧
        (∀ᶠ s in 𝓝 q, ∃ hs : s ∈ interior φ.times,
          z s = φ.toSpaceTime ((γ s).val,⟨s,interior_subset hs⟩))) →
      ∃ c : ℝ → R.flow.regularPart, ∀ q ∈ J, embed (c q).val = z q ∧
        P.HasPhysicalCharacteristicAt times σ W c q ∧
        ∃ i, ∃ y : (K i).lim.Carrier, ∃ hq : q ∈ interior (K i).lim.times,
          (c q).val = (K i).lim.toSpaceTime (y,⟨q,interior_subset hq⟩) := by
  classical
  intro O R inc embed ord z cover native
  choose i y time hit using fun q : J => cover q.val q.2
  let inChart (q : J) : R.flow.regularPart :=
    (K (i q)).lim.toRegularPartChart (y q,⟨q,interior_subset (time q),
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (time q))⟩)
  let start : J := ⟨nonempty.choose,nonempty.choose_spec⟩
  let c (r : ℝ) := if hr : r ∈ J then inChart ⟨r,hr⟩ else inChart start
  have repr (q : J) : (c q).val = (K (i q)).lim.toSpaceTime
      (y q,⟨q,interior_subset (time q)⟩) := by
    simp only [c,dite_eq_left q.2]
    rfl
  have physical (q : J) : embed (c q).val = z q := by
    rw [repr q]
    exact hit q
  refine ⟨c,?_⟩
  intro r hr
  let q : J := ⟨r,hr⟩
  refine ⟨physical q,?_,i q,y q,time q,repr q⟩
  obtain ⟨φ,U,γ,live,velocity,represented⟩ := native r hr
  apply P.original_native_velocity_gives_prescribed_window_germ conc full hb times σ W
    (K (i q)) (time q) (y q) c (repr q) φ U γ live velocity
  filter_upwards [openJ.mem_nhds hr,represented] with s hs data
  obtain ⟨hφ,eq⟩ := data
  exact ⟨hφ,(physical ⟨s,hs⟩).trans eq⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

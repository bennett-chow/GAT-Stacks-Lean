/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCalibratedTrajectoryReferenceSliceLength
import RicciFlow.VolumeDichotomy.ClosedRegularChartTransportOfReferenceDisplacement
import RicciFlow.VolumeDichotomy.ClosedUnitPotentialGradientOnWindowChartImage
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus

/-! # Track a calibrated chart segment in the original strict-past transported ball -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option maxHeartbeats 1600000 in
-- The source and target witnesses live on the original strict-past pair.
/-- When the curvature and initial energy make the reference displacement smaller
than the test radius, the actual chart endpoint is reached by a worldline from that
ball in the original spacetime. The spatial witness uses the original prescribed chart. -/
theorem calibrated_chart_segment_in_original_transported_ball (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E))) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V]
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) (γ : ℝ → V) {J : Set ℝ}
    (hJ : IsOpen J) (hc : IsPreconnected J)
    (hinside : J ⊆ interior K.lim.times)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 K.lim.dim) 1 γ J)
    {s t C radius : ℝ} (st : s < t) (seg : Icc s t ⊆ J)
    (curv : ∀ q ∈ Icc s t, ∀ r ∈ Icc s t,
      CheegerGromovCompactness.curvDerivNorm 0 (K.lim.metric r) (γ q).val ≤ C) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g (r : ℝ) := (K.lim.metric r).restrictOpen V
    let F (r : ℝ) (y : V) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-r)) - W
    (∀ t ∈ J, mfderiv 𝓘(ℝ) (𝓡 K.lim.dim) γ t (1 : ℝ) =
      -gradientFun (g t) (F t) (γ t)) →
    ENNReal.ofReal (Real.sqrt (Real.exp (2 * ((K.lim.dim : ℝ) ^ 2 * C) * (t - s)) *
      (F s (γ s) / (0-t)))) * ENNReal.ofReal (t-s) < ENNReal.ofReal radius →
    let S := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let inc : A.times ⊆ S.times := fun _ hr => ⟨((htimes none).le hr).2.trans_le hb,hr.2⟩
    let B := P.original_strict_past_setting full conc
    let M := regularSpacetime B.ordConnected_times (P.originalOpenPairs_nontrivial full)
      B.regularPartsCompatible' none
    let atTime (r : ℝ) (hr : r ∈ J) :=
      K.lim.toSpaceTime ((γ r).val,⟨r,interior_subset (hinside hr)⟩)
    ∃ x : S.flow.regularPart,
      x.val = (S.flow.restrictSpaceTimeEquiv inc (atTime s (seg (left_mem_Icc.mpr st.le)))).val ∧
      ∃ y ∈ M.sliceBall x radius, ∃ z : S.flow.regularPart, M.SurvivesTo y t z ∧
        z.val = (S.flow.restrictSpaceTimeEquiv inc
          (atTime t (seg (right_mem_Icc.mpr st.le)))).val := by
  intro A hI v g F path small S inc B M atTime
  have op : IsOpen A.times := (htimes none).symm ▸ isOpen_Ioo
  let Φ := K.lim.liftTimeRestrictionOfLeftAccumulation (F := S.flow) (hJI := inc)
    (op.preimage continuous_subtype_val) (fun u => isLeftAccumulationTime_of_isOpen op u.2)
  have cover : uIcc s t ⊆ Φ.openTimes := by
    rw [uIcc_of_le st.le]
    intro u hu
    have time := hinside (seg hu)
    exact ⟨interior_subset time,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp time)⟩
  have dist := P.calibrated_trajectory_reference_slice_displacement hε hgood hb htimes σ hσ K
    V W anchor γ hJ hc hinside hγ st seg curv path
  obtain ⟨y,hy,transport⟩ := regular_chart_transport_from_reference_displacement
    (B.ordConnected_times none) (P.originalOpenPairs_nontrivial full none)
    (B.regularPartsCompatible' none) Φ V (γ s) (γ t) cover (dist.trans_lt small)
  refine ⟨Φ.toRegularPartChart ((γ s).val,⟨s,cover left_mem_uIcc⟩),rfl,y,hy,
    Φ.toRegularPartChart ((γ t).val,⟨t,cover right_mem_uIcc⟩),transport,rfl⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

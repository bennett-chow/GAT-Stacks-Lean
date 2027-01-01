/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSignedSlice
import RicciFlow.VolumeDichotomy.ClosedLineIntrinsicTrajectoryComparison

/-! # Transporting chartwise identities along the actual pole curve

The observable can take values in an arbitrary type, including the type of
density laws. On each original physical chart its restriction is constant
along the local signed flow. Uniqueness lifts each short part of the actual
trajectory, and connectedness identifies the observable on the whole interval.
-/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Every observable which is locally invariant along the signed flow in the
physical charts is constant on an intrinsic trajectory in their union. -/
theorem original_chart_law_on_signed_trajectory
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : (P.originalOpenPairs none).times) (n : ℕ) {Z : Type*} :
    let F := (P.originalOpenPairs none).flow
    let U := P.originalAtlasSliceDomain σ K t n
    let e (x : U) := SliceManifold.toSlice (F := F) t.2 x.val
    let g := (SliceManifold.metric F t n).restrictOpen U
    ∀ (u : F.SpaceTime → ℝ) (H : F.Slice t → Z),
      let w (x : U) := u (x.val : F.regularPart)
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ w →
      (∀ i (ht : (t : ℝ) ∈ interior (K i).lim.times), (K i).lim.dim = n →
        let φ := (K i).lim
        let d : φ.times := ⟨t,interior_subset ht⟩
        let V : Opens φ.Carrier := ⊤
        let f (y : V) := u (φ.toSpaceTime (y.val,d))
        ∀ (η : ℝ → V) (q : ℝ), IsMIntegralCurveAt η (gradientFun ((φ.metric d).restrictOpen
        V) f) q →
          ∀ᶠ z in 𝓝 q, H (φ.slice d (η z).val) = H (φ.slice d (η q).val)) →
      ∀ (γ : ℝ → U) (J : Set ℝ), IsOpen J → IsPreconnected J →
        IsMIntegralCurveOn γ (gradientFun g w) J → ∀ a ∈ J, ∀ b ∈ J, H (e (γ a)) = H (e (γ b)) := by
  intro F U e g u H w sw chart γ J oJ conn curve
  let obs (q : J) := H (e (γ q))
  have lc : IsLocallyConstant obs := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro q
    obtain ⟨i,hi⟩ := mem_iUnion.mp (γ q).property
    obtain ⟨ht,hi⟩ := mem_iUnion.mp hi
    obtain ⟨dim,p,hit⟩ := mem_iUnion.mp hi
    let φ := (K i).lim
    let d : φ.times := ⟨t,interior_subset ht⟩
    let tm : (t : ℝ) ∈ φ.openTimes := ⟨d.2,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩
    let V : Opens φ.Carrier := ⊤
    have inside (y : φ.Carrier) : φ.toSliceManifold tm dim y ∈ U :=
      mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨ht,mem_iUnion.mpr ⟨dim,y,rfl⟩⟩⟩
    let j (y : V) : U := ⟨φ.toSliceManifold tm dim y.val,inside y.val⟩
    let y : V := ⟨p, mem_univ _⟩
    obtain ⟨hj,metric⟩ := closedRegularChart_pullback_to_open_slice φ tm dim U inside
    have base : j y = γ q := Subtype.ext hit
    obtain ⟨η,start,sol,agree⟩ := closedLine_lift_gradient_trajectory_near_chart_time
      g w sw j hj γ (curve.isMIntegralCurveAt (oJ.mem_nhds q.property)) y base
    change localPullMetric g j hj = (φ.metric d).restrictOpen V at metric
    rw [metric] at sol
    have near := chart i ht dim η q.val sol
    have image (r : ℝ) : e (j (η r)) = φ.slice d (η r).val :=
      SliceManifold.toSlice_toSliceManifold t.2 φ tm dim _
    have center : j (η q) = γ q := (congrArg j start).trans base
    have same : ∀ᶠ z : ℝ in 𝓝 (q : ℝ), H (e (γ z)) = H (e (γ q)) := by
      filter_upwards [agree,near] with z hz eq
      rw [hz,comp_apply,image,← center,image]
      exact eq
    exact (continuous_subtype_val.continuousAt.tendsto :
      Tendsto ((↑) : J → ℝ) (𝓝 q) (𝓝 q.val)).eventually same
  let : PreconnectedSpace J := Subtype.preconnectedSpace conn
  exact fun a ha b hb => lc.apply_eq_of_preconnectedSpace ⟨a,ha⟩ ⟨b,hb⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

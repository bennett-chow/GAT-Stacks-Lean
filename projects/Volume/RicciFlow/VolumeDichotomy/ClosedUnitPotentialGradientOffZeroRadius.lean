/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedUnitPotentialGradientFromPositiveRadius
import RicciFlow.VolumeDichotomy.ClosedOriginalZeroRadiusSliceMass

/-! # Native potential control away from the original zero-radius locus -/
noncomputable section
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- A point outside the original vanishing-radius locus has a genuine smooth lift
with the intrinsic gradient estimate. The point-dependent extraction is used only
to prove the bound for a potential and metric already fixed on the original limit. -/
theorem unit_potential_gradient_off_zero_radius
    (full : Q.times = Iic 0) (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (pole : Q.HasSingletonSlice 0) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) :
    let τ : Iio (0 : ℝ) := ⟨-1,by norm_num⟩
    let S := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let s : S.times := ⟨-1,by norm_num,full.ge (by norm_num)⟩
    let n := Module.finrank ℝ E
    let f (x : SliceManifold S.flow (-1) n) :=
      distinguishedUnitPotential n full (SliceManifold.toSlice (F := S.flow) s.2 x) - W
    ∀ y : (closedLimitStrictPast Q full).Slice τ,
      (⟨τ,y⟩ : (closedLimitStrictPast Q full).SpaceTime) ∉ P.originalZeroRadiusLocus full →
      ∃ x : SliceManifold S.flow (-1) n, SliceManifold.toSlice (F := S.flow) s.2 x = y ∧
        normGradSqFun (SliceManifold.metric S.flow (-1) n) f x ≤ f x := by
  intro τ S s n f y hy
  let z : (closedLimitStrictPast Q full).SpaceTime := ⟨τ,y⟩
  obtain ⟨X,hit,conv,_⟩ := P.exists_row_point_at_same_time conc (closedPastOriginalPoint Q full z)
  let r i := P.rowCurvatureRadius i (X (some i))
  have pos : 0 < limsup r atTop := pos_iff_ne_zero.mpr fun zero => hy ⟨X,hit,conv,zero⟩
  obtain ⟨κ,mono,limit⟩ := (MapClusterPt.limsup (u := r) (f := atTop)).tendsto_subseq
  obtain ⟨l,_,lp,small⟩ := ENNReal.lt_iff_exists_real_btwn.mp pos
  have high := limit.eventually (Ioi_mem_nhds small)
  let D := P.subsequence κ mono.tendsto_atTop
  let rows i := closedPoleHeatPair (le_refl 0) (P.depth i) (P.metric i) (P.ricciFlow i) (P.pole i)
  obtain ⟨Y,agree,selected,stage⟩ := original_selected_representative_on_varying_rows rows Q
    P.comparison κ mono X conv
  apply D.unit_potential_gradient_of_original_radius_tail full conc pole
    (hε.comp mono.tendsto_atTop) (mono.tendsto_atTop.eventually good) W
    (anchor.comp mono.tendsto_atTop) y Y (agree.trans hit) selected (ENNReal.ofReal_pos.mp lp)
  filter_upwards [high] with i hi
  exact (le_of_lt hi).trans_eq ((congrArg (P.rowCurvatureRadius (κ i)) (stage i)).symm)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

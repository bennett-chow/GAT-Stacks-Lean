/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOffDiagonalKernelActionWeight
import RicciFlow.VolumeDichotomy.ClosedOriginalKernelLowerFromCurveAction

/-! # Comparing the same closed kernel along a curve segment away from its pole time -/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A curve segment can be tested against any fixed later pole, even one outside
the chart containing the segment. The same pole and normalization are used at both
ends, so that the conclusion can be chained across successive charts. -/
theorem original_kernel_action_weight_between_positive_ages (i : ℕ)
    {T a b C : ℝ} (ha : 0 < a) (ab : a ≤ b) (start : -((P.depth i : ℝ) + 1) ≤ T - b)
    (last : T ≤ h) (p : N) (γ : ℝ → N) (cont : ContinuousOn γ (Icc a b))
    (v : (r : ℝ) → TangentSpace 𝓘(ℝ, E) (γ r))
    (ode : ∀ r ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E) γ r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v r)))
    (energy : ∀ r ∈ Ioo a b, metricScalarAt (P.metric i (T - r)) (γ r) +
      (P.metric i (T - r)).inner (γ r) (v r) (v r) ≤ C) :
    let n := (Module.finrank ℝ E : ℝ)
    closedOrdinaryKernelActionWeight n C a (P.originalKernel i p T (γ a) (T - a)) ≤
      closedOrdinaryKernelActionWeight n C b (P.originalKernel i p T (γ b) (T - b)) := by
  intro n
  let q := -((P.depth i : ℝ) + 1)
  have earlier : q < T := by dsimp only [q]; linarith only [ha,ab,start]
  have past := earlier.trans_le last
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab (P.depth i) h hh) :=
    {base.metric := P.metric i}
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn past (P.ricciFlow i)
  have flow : Ioo q T ⊆ (closedPoleSlab (P.depth i) h hh).regular :=
    fun _ hr => ⟨hr.1,hr.2.trans_le last⟩
  have reg := (P.ricciFlow i).locallySmooth q (left_mem_Icc.mpr past.le) h
    (right_mem_Icc.mpr past.le) past.le
  have K := P.originalKernel_on_slab i
  let f (r : ℝ) := kernelPotential (P.metric i) (P.originalKernel i) (T - r) T p (γ r)
  have source (r : ℝ) (hr : r ∈ Icc a b) : T - r ∈ Ico q T :=
    ⟨start.trans (sub_le_sub_left hr.2 T),sub_lt_self _ (ha.trans_le hr.1)⟩
  have interiorTime (r : ℝ) (hr : r ∈ Ioo a b) : T - r ∈ Ioo q T :=
    ⟨start.trans_lt (sub_lt_sub_left hr.2 T),sub_lt_self _ (ha.trans hr.1)⟩
  have sm := kernelPotential_contMDiffOn_earlier K last p
  have cf : ContinuousOn f (Icc a b) := sm.continuousOn.comp
    ((continuous_const.sub continuous_id).continuousOn.prodMk cont)
    (fun r hr => ⟨source r hr,mem_univ _⟩)
  have df (r : ℝ) (hr : r ∈ Ioo a b) : DifferentiableAt ℝ f r := by
    have src := interiorTime r hr
    have on : Ico q T ×ˢ (univ : Set N) ∈ 𝓝 (T - r,γ r) :=
      mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨src,mem_univ _⟩)
        (fun _ hz => ⟨⟨hz.1.1.le,hz.1.2⟩,hz.2⟩)
    have outer := (sm (T - r,γ r) ⟨⟨src.1.le,src.2⟩,mem_univ _⟩).contMDiffAt on
    have clock := ((hasDerivAt_id r).const_sub T).differentiableAt.mdifferentiableAt
    exact ((outer.mdifferentiableAt (by norm_num)).comp r
      (clock.prodMk (ode r hr).mdifferentiableAt)).differentiableAt
  have mono := closedPositiveAge_sqrt_action_antitone ha f cf df (C := C) (by
    intro r hr
    exact (kernelPotential_backward_curve_action_inequality S hS flow reg K (interiorTime r hr)
      last p γ (v r) (ode r hr)).trans (by
        simpa only [mul_comm C r] using mul_le_mul_of_nonneg_left (energy r hr) (ha.trans hr.1).le))
  have bound := mono (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
  have value (r : ℝ) (hr : r ∈ Icc a b) :
      closedOrdinaryKernelActionWeight n C r (P.originalKernel i p T (γ r) (T - r)) =
        Real.exp (-(Real.sqrt r * (f r - C*r/3))) := by
    rw [closedOrdinaryKernelActionWeight_eq_exp _ _ _
      (K.positive _ _ (source r hr).1 (source r hr).2 last p (γ r))]
    simp only [f,kernelPotential,sub_sub_cancel,n]
  rw [value a (left_mem_Icc.mpr ab),value b (right_mem_Icc.mpr ab)]
  exact Real.exp_le_exp.mpr (neg_le_neg bound)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

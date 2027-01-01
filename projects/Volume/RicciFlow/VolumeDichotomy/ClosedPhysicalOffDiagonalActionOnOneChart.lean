/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalKernelActionBetweenPositiveAges
import RicciFlow.VolumeDichotomy.ClosedOriginalChartPairKernelValues
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowCurveKernelLower

/-! # Passing the fixed-pole action inequality along a prescribed earlier chart to the limit -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

set_option maxHeartbeats 650000 in
-- Pullbacks at both ends of the curve use physical points in dependent chart slices.
/-- The later pole can be in a different chart. The earlier curve segment supplies its
actual closed comparison curves through the prescribed fixed physical embeddings.
Its scalar-plus-speed energy bound passes to the limit with the exact coefficient. -/
theorem original_window_off_diagonal_action_on_regular_segment
    {l u : ℝ} (hu : u ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo l u) o).times = Ioo l u)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (A B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo l u) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo l u)).reindex
        (Option.map σ)) ∅)
    (pair : HeatKernelPairTendsto A B) (p : A.lim.Carrier)
    {T a b C V : ℝ} (ht : T ∈ A.lim.times) (pos : 0 < a) (ab : a < b)
    (band : Icc (T - b) (T - a) ⊆ interior B.lim.times)
    (U : Opens B.lim.Carrier) [SigmaCompactSpace U] (γ : ℝ → U)
    (cont : ContinuousOn γ (Icc a b)) (v : (r : ℝ) → TangentSpace (𝓡 B.lim.dim) (γ r))
    (ode : ∀ r ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ) (𝓡 B.lim.dim) γ r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v r)))
    (energy : ∀ r ∈ Ioo a b, let g := (B.lim.metric (T - r)).restrictOpen U
      g.inner (γ r) (v r) (v r) ≤ V ∧ metricScalarAt g (γ r) + g.inner (γ r) (v r) (v r) ≤ C) :
    let R := restrictFamily P.poleRows (Ioo l u) none
    let n := (Module.finrank ℝ E : ℝ)
    let source := A.lim.toSpaceTime (p,⟨T,ht⟩)
    let k (r : ℝ) (hr : T - r ∈ B.lim.times) :=
      R.flow.regularPartHeatKernel source (B.lim.toSpaceTime ((γ r).val,⟨T - r,hr⟩))
    let st := sub_le_sub_left ab.le T
    closedOrdinaryKernelActionWeight n C a (k a (interior_subset (band (right_mem_Icc.mpr st)))) ≤
      closedOrdinaryKernelActionWeight n C b
        (k b (interior_subset (band (left_mem_Icc.mpr st)))) := by
  intro R n source k st
  have da := band (right_mem_Icc.mpr st)
  have db := band (left_mem_Icc.mpr st)
  let ka := k a (interior_subset da)
  let kb := k b (interior_subset db)
  have cs := P.original_chart_pair_kernel_value_tendsto σ hu htimes hσ A B pair p (γ a).val
    (sub_lt_self T pos) ht da
  have ct := P.original_chart_pair_kernel_value_tendsto σ hu htimes hσ A B pair p (γ b).val
    (sub_lt_self T (pos.trans ab)) ht db
  let : Nonempty U := ⟨γ a⟩
  have comp := isCompact_Icc.image_of_continuousOn cont
  have deep := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (P.depth_tendsto.comp hσ.tendsto_atTop)).eventually_ge_atTop (-(T - b))
  have close (ε : ℝ) (ePos : 0 < ε) :
      closedOrdinaryKernelActionWeight n (C + ε) a ka ≤
        closedOrdinaryKernelActionWeight n (C + ε) b kb := by
    apply le_of_tendsto_of_tendsto
      (((continuous_closedOrdinaryKernelActionWeight n (C + ε) a).tendsto ka).comp cs)
      (((continuous_closedOrdinaryKernelActionWeight n (C + ε) b).tendsto kb).comp ct)
    filter_upwards [A.eventually_embedding,deep,
      P.original_window_fixed_physical_maps_on_band hu htimes σ hσ B st band,
      closedChart_eventually_scalar_kinetic_energy_le B (sub_lt_sub_left ab T)
        (band.trans interior_subset) U comp V ePos] with i embed di mapData pointwise
    obtain ⟨admit,_,fixed,geom⟩ := mapData
    obtain ⟨d,_,metric⟩ := geom U
    let e (y : U) : N := ((B.chart i).slice ⟨T - b,admit (left_mem_Icc.mpr st)⟩
      (B.toCarrier i y.val)).val
    have hd : IsLocalDiffeomorph (𝓡 B.lim.dim) 𝓘(ℝ, E) ∞ e := d
    let pole := ((A.chart i).slice ⟨T,embed.1 ht⟩ (A.toCarrier i p)).val
    let speed (r : ℝ) := mfderiv (𝓡 B.lim.dim) 𝓘(ℝ, E) e (γ r) (v r)
    have estimate := P.original_kernel_action_weight_between_positive_ages (σ i) pos ab.le
      (show -((P.depth (σ i) : ℝ)+1) ≤ T - b by
        linarith only [show -(T - b) ≤ (P.depth (σ i) : ℝ) from di])
      (((htimes none).le (A.lim.times_subset ht)).2.trans_le hu).le pole (e ∘ γ)
      (hd.contMDiff.continuous.comp_continuousOn cont) speed (by
        intro r hr
        apply ((hd.mdifferentiable (by simp) (γ r)).hasMFDerivAt.comp r (ode r hr)).congr_mfderiv
        apply ContinuousLinearMap.ext
        intro z
        change mfderiv (𝓡 B.lim.dim) 𝓘(ℝ, E) e (γ r) ((show ℝ from z) • v r) = _
        exact map_smul _ (show ℝ from z) (v r)) (C := C + ε) (by
        intro r hr
        have clock : T - r ∈ Icc (T - b) (T - a) :=
          ⟨sub_le_sub_left hr.2.le T,sub_le_sub_left hr.1.le T⟩
        obtain ⟨_,test⟩ := pointwise
        have bound := test (T - r) clock (γ r) ⟨r,⟨hr.1.le,hr.2.le⟩,rfl⟩ (v r) (energy r hr).1
        have pull := metric (T - r) clock
        change localPullMetric (P.metric (σ i) (T - r)) e hd = _ at pull
        rw [← pull,metricScalarAt_localPull,localPullMetric_inner] at bound
        exact bound.trans (add_le_add_left (energy r hr).2 ε))
    simp only [Function.comp_apply,originalChartPairKernelValue,dite_eq_left (embed.1 ht),
      dite_eq_left (admit (right_mem_Icc.mpr st)),dite_eq_left (admit (left_mem_Icc.mpr st))]
    rw [fixed ⟨T - a,right_mem_Icc.mpr st⟩ (γ a).val]
    exact estimate
  have contC (r k : ℝ) :
      Continuous (fun ε : ℝ => closedOrdinaryKernelActionWeight n (C + ε) r k) := by
    unfold closedOrdinaryKernelActionWeight
    fun_prop
  have tend (r k : ℝ) := ((contC r k).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa only [add_zero] using le_of_tendsto_of_tendsto (tend a ka) (tend b kb)
    (Filter.mem_of_superset self_mem_nhdsWithin (fun ε he => close ε he))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

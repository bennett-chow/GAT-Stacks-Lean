/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalKernelLowerFromCurveAction
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowFixedBandMap
import RicciFlow.VolumeDichotomy.ClosedChartCurveActionConvergence
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # A lower bound for the actual limit kernel from a single path in its regular chart -/
noncomputable section
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature RicciFlow.Bamler.Entropy RicciFlow.Geometry
open Set Filter TopologicalSpace DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A backward curve in the limit chart supplies its own physical comparison curves.
The lower estimate has the same scalar-plus-kinetic constant as on the limiting curve. -/
theorem original_window_kernel_lower_along_regular_curve
    {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (hpair : HeatKernelPairTendsto K K)
    (W : Opens K.lim.Carrier) [SigmaCompactSpace W] {s t B C : ℝ} (hts : t < s)
    (band : Icc t s ⊆ interior K.lim.times) (γ : ℝ → W) (cont : Continuous γ)
    (v : (r : ℝ) → TangentSpace (𝓡 K.lim.dim) (γ r))
    (ode : ∀ r ∈ Ico 0 (s - t), HasMFDerivAt 𝓘(ℝ) (𝓡 K.lim.dim) γ r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v r)))
    (energy : ∀ r ∈ Ioo 0 (s - t), let g := (K.lim.metric (s - r)).restrictOpen W
      g.inner (γ r) (v r) (v r) ≤ B ∧
      metricScalarAt g (γ r) + g.inner (γ r) (v r) (v r) ≤ C) :
    let T := restrictFamily P.poleRows (Ioo a b) none
    let k := T.flow.regularPartHeatKernel
      (K.lim.toSpaceTime ((γ 0).val, ⟨s, interior_subset (band (right_mem_Icc.mpr hts.le))⟩))
      (K.lim.toSpaceTime ((γ (s - t)).val, ⟨t, interior_subset (band (left_mem_Icc.mpr hts.le))⟩))
    Real.exp (-(C*(s - t)/3) - (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(s - t))) ≤ k := by
  intro T k
  let lower (c : ℝ) := Real.exp (-(c*(s - t)/3) -
    (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(s - t)))
  have hleft := band (left_mem_Icc.mpr hts.le)
  have hright := band (right_mem_Icc.mpr hts.le)
  let D := γ '' Icc 0 (s - t)
  have compact : IsCompact D := isCompact_Icc.image cont
  let : Nonempty W := ⟨γ 0⟩
  have approx (ε : ℝ) (pos : 0 < ε) : lower (C+ε) ≤ k := by
    apply P.original_window_kernel_lower_of_lifted_curve_energy hbh htimes σ hσ K K hpair
      (γ 0).val (γ (s - t)).val hts (interior_subset hright) hleft
    filter_upwards [P.original_window_fixed_physical_maps_on_band hbh htimes σ hσ K hts.le band,
      closedChart_eventually_scalar_kinetic_energy_le K hts (band.trans interior_subset) W
        compact B pos] with i geo near
    obtain ⟨admit,he,fixed,geom⟩ := geo
    obtain ⟨d,_,metric⟩ := geom W
    let e (x : W) : N := ((K.chart i).slice ⟨t,admit (left_mem_Icc.mpr hts.le)⟩
      (K.toCarrier i x.val)).val
    have hd : IsLocalDiffeomorph (𝓡 K.lim.dim) 𝓘(ℝ, E) ∞ e := d
    intro hs' ht'
    refine ⟨e ∘ γ,fun r => mfderiv (𝓡 K.lim.dim) 𝓘(ℝ, E) e (γ r) (v r),
      hd.contMDiff.continuous.comp cont,(fixed ⟨s,right_mem_Icc.mpr hts.le⟩ (γ 0).val).symm,
      rfl,?_,?_⟩
    · intro r hr
      apply ((hd.mdifferentiable (by simp) (γ r)).hasMFDerivAt.comp r (ode r hr)).congr_mfderiv
      apply ContinuousLinearMap.ext
      intro z
      change mfderiv (𝓡 K.lim.dim) 𝓘(ℝ, E) e (γ r) ((show ℝ from z) • v r) = _
      exact map_smul _ (show ℝ from z) (v r)
    · intro r hr
      have time : s-r ∈ Icc t s := ⟨by linarith only [hr.2],by linarith only [hr.1]⟩
      obtain ⟨_,estimate⟩ := near
      have point := estimate (s - r) time (γ r) ⟨r,⟨hr.1.le,hr.2.le⟩,rfl⟩ (v r) (energy r hr).1
      have pull := metric (s - r) time
      change localPullMetric (P.metric (σ i) (s - r)) e hd = _ at pull
      rw [← pull,metricScalarAt_localPull,localPullMetric_inner] at point
      exact point.trans (add_le_add_left (energy r hr).2 ε)
  have hlim : Tendsto (fun ε => lower (C+ε)) (𝓝[>] 0) (𝓝 (lower C)) := by
    have hcont : Continuous lower := by unfold lower; fun_prop
    have aux : Continuous (fun ε : ℝ => lower (C+ε)) :=
      hcont.comp (continuous_const.add continuous_id)
    simpa only [add_zero] using
      (aux.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  exact le_of_tendsto hlim (mem_of_superset self_mem_nhdsWithin (fun ε hε => approx ε hε))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

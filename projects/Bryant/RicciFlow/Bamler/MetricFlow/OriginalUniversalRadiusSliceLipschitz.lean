/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalUniversalRadiusChartLimits
import RicciFlow.Bamler.MetricFlow.OriginalRadiusSliceGlobalization

/-!
# Global slice estimates from universal original-radius convergence

Universal original supported-source convergence supplies the limits in every given
convergence chart. The actual intrinsic limit geometry then globalizes the same radius
with coefficient one in the original slice metric. Infinity propagates before the
finite-anchor real Lipschitz representative is formed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u v w
namespace Bamler.SmoothFlow
open MetricFlow.SmoothConvergence

private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- Universal original-source limits yield the coefficient-one comparison on every
strict-past actual slice. Only nonzero points need interior chart coverage. Infinity
propagates on the whole slice; any finite anchor gives the genuine real Lipschitz bound. -/
theorem original_radius_slice_lipschitz_of_universal_convergence
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    (hTInf : IsGreatest Iinf T) (hsingle : Pinf.HasSingletonSlice T)
    (hfuture : Pinf.flow.IsFutureContinuous) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ {A J : Set ℝ} (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
      (_ : Setting P C J (bamlerHn n))
      {ι : Type w} (Q : ι → ConvergenceChart P C J) (R : Pinf.flow.SpaceTime → ℝ≥0∞),
      (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
        ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
          C.PointConvergesWithin
            (fun o => (MetricFlow.SmoothConvergence.extend z xs o).time)
            (fun o => (MetricFlow.SmoothConvergence.extend z xs o).point) ∅ →
          Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
            atTop (𝓝 (R z))) →
      ∀ U : Set Pinf.flow.SpaceTime,
        ContinuousOn R {z | (z.time : ℝ) < T} →
        (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T → z ∉ U → R z = 0) →
        (∀ z ∈ U, (z.time : ℝ) < T →
          ∃ a : ι, ∃ p : (Q a).lim.Carrier, ∃ t : (Q a).lim.times,
            (t : ℝ) ∈ interior (Q a).lim.times ∧
              (Q a).lim.toSpaceTime (p, t) = z) →
        ∀ t : Pinf.times, (t : ℝ) < T →
          let r : Pinf.flow.Slice t → ℝ≥0∞ :=
            fun x => R (⟨t, x⟩ : Pinf.flow.SpaceTime)
          (∀ x y : Pinf.flow.Slice t,
            r x ≤ r y + edist x y ∧ r y ≤ r x + edist y x) ∧
          (∀ x y : Pinf.flow.Slice t, r x = ⊤ ↔ r y = ⊤) ∧
          (∀ x₀ : Pinf.flow.Slice t, r x₀ ≠ ⊤ →
            (∀ x : Pinf.flow.Slice t, r x ≠ ⊤) ∧
            LipschitzWith 1 (fun x : Pinf.flow.Slice t => (r x).toReal) ∧
            ∀ x y : Pinf.flow.Slice t,
              |(r x).toReal - (r y).toReal| ≤ dist x y) := by
  classical
  intro sources domains P A J C hS ι Q R hdata U hR hzero hcover t ht r
  obtain ⟨N, hadm, hlim⟩ := exists_original_atlas_radius_limits_of_universal_convergence
    S hi hleft hreg hf hK hT pole Pinf C Q R hdata
  have hTmem : T ∈ Pinf.times := hS.fullyDefined none hTInf.1
  let tT : Pinf.times := ⟨T, hTmem⟩
  let _ : Subsingleton (Pinf.flow.Slice tT) := hsingle.choose_spec
  have hgreatest : ∀ s : Pinf.times, s ≤ tT := fun s => hTInf.2 (Pinf.subset s.2)
  have hsource (k : ℕ) : (sources k).flow.IsIntrinsic :=
    isIntrinsic_superRicciFlowHeatKernelPair (hi k) _ _ _ (hT k) (pole k)
  have hint : Pinf.flow.IsIntrinsic :=
    RicciFlow.Bamler.Structure.limit_isIntrinsic_of_futureContinuous hS.converges
      (hS.ordConnected none) (hS.ordConnected_times none) hS.hConcentrated
      (fun k => (hsource k).isAlmostAlwaysIntrinsic) hfuture tT hgreatest
  have hleftInf : ∀ s ∈ Pinf.times, ∃ q ∈ Pinf.times, q < s := by
    intro s hs
    obtain ⟨q, hq, hqs⟩ := hS.leftOpen none s (Pinf.subset hs)
    exact ⟨q, hS.fullyDefined none hq, hqs⟩
  have hacc : MetricFlow.IsLeftAccumulationTime Pinf.times t :=
    MetricFlow.isLeftAccumulationTime_of_leftOpen (hS.ordConnected_times none) hleftInf t.2
  have hr : Continuous r := hR.comp_continuous
    (Pinf.flow.continuous_sliceInclusion t hacc) (fun _ => ht)
  have hcmp : ∀ x y : Pinf.flow.Slice t, r x ≤ r y + edist x y := by
    apply MetricFlow.ennreal_le_add_edist_of_regularCharts Pinf.flow t hacc (hint t) r hr
    intro x hx
    have hxU : (⟨t, x⟩ : Pinf.flow.SpaceTime) ∈ U := by
      by_contra hnot
      exact hx (hzero ⟨t, x⟩ ht hnot)
    obtain ⟨a, p, s, hs, hps⟩ := hcover ⟨t, x⟩ hxU ht
    have hst : (s : ℝ) = (t : ℝ) :=
      congrArg (fun z : Pinf.flow.SpaceTime => (z.time : ℝ)) hps
    have htChart : (t : ℝ) ∈ (Q a).lim.times := hst ▸ s.2
    have hti : (t : ℝ) ∈ interior (Q a).lim.times := hst ▸ hs
    have hp : (Q a).lim.slice ⟨t, htChart⟩ p = x :=
      ((Q a).lim.eq_slice_of_toSpaceTime_eq (t := ⟨t, htChart⟩) hps).2
    refine ⟨(Q a).lim, htChart, p, hp, ?_⟩
    intro x y
    exact (original_convergence_chart_radius_limit_spatial S hi hf hK hT pole
      Pinf C (Q a) (N a) (hadm a)
      (fun z => R ((Q a).lim.toSpaceTime (z.2, ⟨z.1, interior_subset z.1.2.1⟩)))
      (hlim a).2.1).1 ⟨t, hti, ht⟩ x y
  have hprop (x y : Pinf.flow.Slice t) (hx : r x = ⊤) : r y = ⊤ := by
    by_contra hy
    have hh := hcmp x y
    rw [hx] at hh
    exact (ENNReal.add_ne_top.mpr ⟨hy, edist_ne_top x y⟩) (top_le_iff.mp hh)
  have htop (x y : Pinf.flow.Slice t) : r x = ⊤ ↔ r y = ⊤ :=
    ⟨hprop x y, hprop y x⟩
  refine ⟨fun x y => ⟨hcmp x y, hcmp y x⟩, htop, ?_⟩
  intro x₀ hx₀
  have hfinite (x : Pinf.flow.Slice t) : r x ≠ ⊤ := fun hx => hx₀ ((htop x₀ x).mpr hx)
  have hreal (x y : Pinf.flow.Slice t) :
      (r x).toReal ≤ (r y).toReal + dist x y := by
    have hh := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hfinite y, edist_ne_top x y⟩) (hcmp x y)
    simpa only [ENNReal.toReal_add (hfinite y) (edist_ne_top x y), ← dist_edist] using hh
  have hinc (x y : Pinf.flow.Slice t) :
      |(r x).toReal - (r y).toReal| ≤ dist x y := by
    have hxy := hreal x y
    have hyx := hreal y x
    rw [dist_comm y x] at hyx
    exact abs_sub_le_iff.mpr ⟨by linarith only [hxy], by linarith only [hyx]⟩
  refine ⟨hfinite, ?_, hinc⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hinc x y

end Bamler.SmoothFlow

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedDensityLawAtLimit
import RicciFlow.VolumeDichotomy.ClosedRegularSliceDensityLaw
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelContinuity

/-! # Preserving the actual density law at an uncharted limiting pole

The earlier atlas and its volume are fixed. Joint heat-kernel continuity at
positive age applies there even when the later pole tends to a singular point.
Full transition mass on the earlier atlas at the endpoint controls the tails.
-/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] borelOf
private local instance {X : Type*} [TopologicalSpace X] (V : Opens X) :
    MeasurableSpace V := borel V
private local instance {X : Type*} [TopologicalSpace X] (V : Opens X) : BorelSpace V := ⟨rfl⟩

set_option maxHeartbeats 700000 in
-- Spacetime carries the natural topology of this exact metric flow.
private theorem kernel_tendsto_at_fixed_regular_point
    {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (p w : F.SpaceTime) {n : ℕ} (hn : 0 < n) (dim : F.HasLocalDimension w n)
    (prior : (w.time : ℝ) < p.time) (ps : ℕ → F.SpaceTime) (cv : Tendsto ps atTop (𝓝 p)) :
    Tendsto (fun j => F.regularPartHeatKernel (ps j) w) atTop
      (𝓝 (F.regularPartHeatKernel p w)) := by
  let k (z : F.SpaceTime × F.SpaceTime) := F.regularPartHeatKernel z.1 z.2
  have cont : ContinuousAt k (p,w) :=
    continuousAt_regularPartHeatKernel (F := F) (x₀ := p) (y₀ := w) hI hIl hn dim prior
  have points : Tendsto (fun i => (ps i,w)) atTop (𝓝 (p,w)) :=
    cv.prodMk_nhds tendsto_const_nhds
  change Tendsto (k ∘ (fun i => (ps i,w))) atTop (𝓝 (k (p,w)))
  exact Filter.Tendsto.comp cont points

/-- Every bounded continuous profile of the actual two-point density converges
in expectation against the moving transition measure. Only the limiting pole
needs to give the entire earlier chart image mass one. -/
theorem closedRegularSlice_density_profiles_at_endpoint
    {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (t : I) {n : ℕ} (hn : 0 < n)
    (V : Opens (SliceManifold F t n)) [SigmaCompactSpace V]
    (p : F.SpaceTime) (before : (t : ℝ) < p.time) (ps : ℕ → F.SpaceTime)
    (hs : ∀ j, (t : ℝ) < (ps j).time) (limit : Tendsto ps atTop (𝓝 p)) :
    let e := SliceManifold.toSlice (F := F) (n := n) t.2 ∘ (Subtype.val : V → _)
    let k (z : F.SpaceTime) (x : V) := F.regularPartHeatKernel z (x.val : F.regularPart)
    let μ (z : F.SpaceTime) (hz : (t : ℝ) < z.time) := F.kernel t z.time hz.le z.point
    μ p before (range e) = 1 → ∀ (G : ℝ → ℝ) (B : ℝ), Continuous G → 0 ≤ B → (∀ a, |G a| ≤ B) →
      Tendsto (fun j => ∫ x, G (k (ps j) x) ∂(μ (ps j) (hs j)).comap e) atTop
        (𝓝 (∫ x, G (k p x) ∂(μ p before).comap e)) := by
  intro e k μ full G B cont hB bound
  let g := (SliceManifold.metric F t n).restrictOpen V
  let m := riemannianVolumeMeasure (𝓡 n) V g
  have mass (z : F.SpaceTime) (hz : (t : ℝ) < z.time) :=
    closedRegularSlice_density_mass_of_open_image hI hIn hIl z t hz n V
  have cv (x : V) : Tendsto (fun j => k (ps j) x) atTop (𝓝 (k p x)) := by
    let w := ((x.val : F.regularPart) : F.SpaceTime)
    have dim : F.HasLocalDimension w n := by
      obtain ⟨φ, eq, ⟨⟨y, s⟩, hit⟩⟩ := SliceManifold.exists_mem_range x.val
      have same := congrArg (Subtype.val : F.regularPart → F.SpaceTime) hit
      change φ.toSpaceTime (y, ⟨s, s.2.1⟩) = w at same
      refine ⟨φ, eq, ?_, ⟨_, same⟩⟩
      rw [← same]
      exact s.2.2
    have prior : (w.time : ℝ) < p.time := x.val.property.1.trans_lt before
    exact kernel_tendsto_at_fixed_regular_point hI hIl p w hn dim prior ps limit
  have total : (∫ x, k p x ∂m) = 1 := (mass p before).2.2.1.trans
    (by rw [measureReal_def, full, ENNReal.toReal_one])
  have cvInt := closedKernel_density_profile_tendsto_at_full_mass m (fun j => k (ps j)) (k p)
    (fun j => (mass _ (hs j)).2.1) (mass _ before).2.1
    (fun j => (mass _ (hs j)).1) (mass _ before).1
    (fun j => (mass _ (hs j)).2.2.2.trans_eq total.symm) (.of_forall cv) G cont hB bound
  have eq (z : F.SpaceTime) (hz : (t : ℝ) < z.time) :
      (∫ x, G (k z x) ∂(μ z hz).comap e) = ∫ x, k z x * G (k z x) ∂m :=
    (closedRegularSlice_open_kernel_integral hI hIn hIl z t hz n V (fun x => G (k z x))).2
  rw [eq p before]
  exact cvInt.congr fun j => (eq (ps j) (hs j)).symm

/-- If the signed trajectory has a fixed density law before its endpoint,
then the limiting pole has that same law. -/
theorem closedRegularSlice_density_law_closed_at_endpoint
    {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (t : I) {n : ℕ} (hn : 0 < n)
    (V : Opens (SliceManifold F t n)) [SigmaCompactSpace V] (q p : F.SpaceTime)
    (hq : (t : ℝ) < q.time) (hp : (t : ℝ) < p.time) (ps : ℕ → F.SpaceTime)
    (hs : ∀ j, (t : ℝ) < (ps j).time) (limit : Tendsto ps atTop (𝓝 p)) :
    let e := SliceManifold.toSlice (F := F) (n := n) t.2 ∘ (Subtype.val : V → _)
    let k (z : F.SpaceTime) (x : V) := F.regularPartHeatKernel z (x.val : F.regularPart)
    let μ (z : F.SpaceTime) (hz : (t : ℝ) < z.time) := F.kernel t z.time hz.le z.point
    let ν (z : F.SpaceTime) (hz : (t : ℝ) < z.time) := (μ z hz).comap e
    μ p hp (range e) = 1 → (∀ j, (ν (ps j) (hs j)).map (k (ps j)) = (ν q hq).map (k q)) →
      (ν p hp).map (k p) = (ν q hq).map (k q) := by
  intro e k μ ν full law
  let prob (z : F.SpaceTime) (hz : (t : ℝ) < z.time) : IsProbabilityMeasure (μ z hz) :=
    (F.kernelProbability t z.time hz.le z.point).property
  let fin (z : F.SpaceTime) (hz : (t : ℝ) < z.time) : IsFiniteMeasure (ν z hz) :=
    inferInstanceAs (IsFiniteMeasure ((μ z hz).comap e))
  have meas (z : F.SpaceTime) (hz : (t : ℝ) < z.time) : Measurable (k z) :=
    ((closedRegularSlice_actual_kernel_density hI hIn hIl z t hz n).1.comp
      continuous_subtype_val).measurable
  apply closedLine_density_law_of_compact_profile_integrals _ _ _ _ (meas p hp) (meas q hq)
  intro G smooth compact
  obtain ⟨B, _, hB, _, bound, _⟩ := closedLine_compact_profile_bounds G smooth compact
  have cv := closedRegularSlice_density_profiles_at_endpoint hI hIn hIl t hn V p hp ps hs limit
    full G B smooth.continuous hB bound
  have eq (j : ℕ) := (closedLine_integral_of_equal_density_laws _ _ _ _
    (meas _ (hs j)) (meas _ hq) (law j) G smooth.continuous.measurable).2
  exact tendsto_nhds_unique cv (tendsto_const_nhds.congr fun j => (eq j).symm)

end RicciFlow.VolumeDichotomy

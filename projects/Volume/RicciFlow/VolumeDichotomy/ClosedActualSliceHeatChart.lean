/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualSliceHeatReproduction

/-! # Pullback of a true closed-source heat solution on native regular charts

The comparison embeddings need not be stationary in ordinary manifold
coordinates. The metric-flow chart's heat clause applies because the
ordinary heat solution reproduces against the original two-point kernel.
-/
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow
open DifferentialGeometry.Analysis.Parabolic ProbabilityTheory
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
  (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
  (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier) (p : N)

open Classical in
/-- On every compact subinterval of the open overlap, the actual pullback is
a classical heat solution for the stage chart's metric. -/
theorem closedActualSlice_heat_pullback_on_chart
    (φ : (closedPoleHeatPair hh n g hg p).flow.RegularChart) {a b : ℝ} (hab : a ≤ b)
    (hφ : Ioo a b ⊆ φ.times) (u : ℝ → N → ℝ)
    (hu : IsHeatOn (RealTimeInterval.closed a b hab) (leviCivitaFamily g) u) :
    let v (t : ℝ) (y : φ.Carrier) := if ht : t ∈ φ.times then
      u t ((φ.slice ⟨t, ht⟩ y).val) else 0
    ∀ c ∈ Ioo a b, ∀ d ∈ Ioo a b, ∀ hcd : c ≤ d,
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily φ.metric) v := by
  classical
  intro v
  let F := (closedPoleHeatPair hh n g hg p).flow
  let J := Ioo a b
  let hj : J ⊆ (closedPoleSlab n h hh).carrier := hφ.trans φ.times_subset
  let G := F.restrict hj
  let q (t : J) : (closedPoleSlab n h hh).carrier := ⟨t, hj t.2⟩
  let V (t : J) (x : G.Slice t) := u t x.val
  have hcompact := (isCompact_Icc (a := a) (b := b)).prod
    (isCompact_univ : IsCompact (univ : Set N))
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hu.jointCont
  have hbound (t : J) (x : G.Slice t) : ‖V t x‖ ≤ C :=
    hC ((t : ℝ), x.val) ⟨Ioo_subset_Icc_self t.2, mem_univ _⟩
  have hmeas (t : J) : Measurable (V t) := by
    let met : MetricSpace (F.Slice (q t)) := F.metric (q t)
    let ms : MeasurableSpace (F.Slice (q t)) := F.measurableSpace (q t)
    let : BorelSpace (F.Slice (q t)) := F.borelSpace (q t)
    let : BorelSpace N := ⟨rfl⟩
    have hlate : (t : ℝ) < h := by
      obtain ⟨r, htr, hr⟩ := exists_between t.2.2
      exact htr.trans_le (hj ⟨t.2.1.trans htr, hr⟩).2
    let e : F.Slice (q t) ≃ᵢ RiemannianSlice (g t) :=
      closedPoleFullSliceIsometry hh n g hg p (q t) hlate
    exact (hu.sliceSmooth t (Ioo_subset_Icc_self t.2)).continuous.measurable.comp
      ((RiemannianSlice.homeomorph (g t)).symm.continuous.comp e.continuous).measurable
  let W : G.HeatFlow := {
    value := V
    integrable := by
      intro s t hst x
      let μ := G.kernel s t hst x
      let : IsProbabilityMeasure μ := (G.kernelProbability s t hst x).property
      exact Integrable.of_bound (μ := μ) (hmeas s).aestronglyMeasurable C (ae_of_all _ (hbound s))
    reproduction := by
      intro s t hst x
      rcases hst.eq_or_lt with rfl | hlt
      · rw [G.kernel_refl, Kernel.id_apply, integral_dirac]
      · have localHeat : IsHeatOn (RealTimeInterval.closed (s : ℝ) t hlt.le)
            (leviCivitaFamily g) u :=
          hu.mono (Icc_subset_Icc s.2.1.le t.2.2.le) (Ioo_subset_Ioo s.2.1.le t.2.2.le)
        exact closedActualSlice_heat_reproduction hh n g hg p (q s) (q t) hlt u localHeat x }
  apply φ.heat J hφ ordConnected_Ioo _ W _ v _
  · intro t ht
    obtain ⟨s, has, hst⟩ := exists_between ht.1
    exact ⟨s, ⟨has, hst.trans ht.2⟩, hst⟩
  · exact ⟨C, fun t x => hbound t x⟩
  · intro t ht y
    simp [v, hφ ht, V, W]

end RicciFlow.VolumeDichotomy

/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.CodimensionTwo.MetricAtlas.ModelChart
import RicciFlow.CheegerNaber2015.CodimensionTwo.DistanceCoordinates.Coordinates

/-! Smoothness tests using the actual ambient distances of a smooth model chart. -/
noncomputable section
open Metric Manifold Set Filter
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.RiemannianModelChart
open Geometry.Riemannian
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {X : Type*} [MetricSpace X] {p : X} (C : RiemannianModelChart n p)

/-- Squared distances to all sufficiently near landmarks are smooth functions in the
model coordinates. Distances are taken in the whole ambient metric space. -/
theorem eventually_contDiffAt_sq_dist :
    ∀ᶠ a in 𝓝 p, ContDiffAt ℝ ∞ (fun y => dist (C.chart.symm y) a ^ 2) (C.chart p) := by
  obtain ⟨U, hU, hpU, H⟩ := exists_open_contMDiff_riemannianEDistOf_sq C.modelMetric (C.chart p)
  filter_upwards [C.chart.open_source.mem_nhds C.mem_source,
    (C.chart.continuousAt C.mem_source).preimage_mem_nhds (hU.mem_nhds hpU)] with a ha haU
  change C.chart a ∈ U at haU
  have HH : ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞
      (fun y => (riemannianEDistOf C.modelMetric y (C.chart a)).toReal ^ 2) (C.chart p) :=
    (H.contMDiffAt ((hU.prod hU).mem_nhds ⟨hpU, haU⟩)).comp (C.chart p)
    (contMDiffAt_id.prodMk contMDiffAt_const)
  apply (contMDiffAt_iff_contDiffAt.mp HH).congr_of_eventuallyEq
  filter_upwards [C.chart.open_target.mem_nhds (C.chart.map_source C.mem_source)] with y hy
  have he := C.distance (C.chart.symm y) (C.chart.map_target hy) a ha
  rw [C.chart.right_inv hy] at he
  change dist (C.chart.symm y) a ^ 2 = (riemannianEDistOf C.modelMetric y (C.chart a)).toReal ^ 2
  rw [he, dist_edist]

/-- A continuous parametrization into the space is smooth in the chosen metric chart
once its squared distances to all nearby landmarks are smooth. -/
theorem contDiffAt_comp_of_sq_dist {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NeZero (Module.finrank ℝ (Euc n))] {f : F → X} {s : F} (hf : ContinuousAt f s)
    (hp : f s = p)
    (H : ∀ᶠ a in 𝓝 p, ContDiffAt ℝ ∞ (fun y => dist (f y) a ^ 2) s) :
    ContDiffAt ℝ ∞ (C.chart ∘ f) s := by
  have hfs : f s ∈ C.chart.source := by rw [hp]; exact C.mem_source
  have hmap : ContinuousAt (C.chart ∘ f) s := (C.chart.continuousAt hfs).comp hf
  have hsrc : ∀ᶠ y in 𝓝 s, f y ∈ C.chart.source :=
    hf.preimage_mem_nhds (C.chart.open_source.mem_nhds hfs)
  have htest : ∀ᶠ a in 𝓝 (C.chart p), ContDiffAt ℝ ∞
      (fun y => halfSquaredEDistOf C.modelMetric a
        (C.chart (f y))) s := by
    have H' := (C.chart.continuousAt_symm (C.chart.map_source C.mem_source)).tendsto
    rw [C.chart.left_inv C.mem_source] at H'
    filter_upwards [H' H, C.chart.open_target.mem_nhds (C.chart.map_source C.mem_source)]
      with a ha ha'
    change ContDiffAt ℝ ∞ (fun y => dist (f y) (C.chart.symm a) ^ 2) s at ha
    apply ((contDiffAt_const (c := (1 / 2 : ℝ))).mul ha).congr_of_eventuallyEq
    filter_upwards [hsrc] with y hy
    have he := C.distance (f y) hy (C.chart.symm a) (C.chart.map_target ha')
    rw [C.chart.right_inv ha'] at he
    simp only [halfSquaredEDistOf, he, ← dist_edist]
  obtain ⟨a, ha, P, hpP, hP⟩ := exists_distance_landmark_chart C.modelMetric (C.chart p) htest
  have hF : ContMDiffAt 𝓘(ℝ, F) (𝓡 n) ∞
      (fun y => euclideanTuple (fun i => halfSquaredEDistOf C.modelMetric (a i))
        (C.chart (f y))) s := by
    apply ContDiffAt.contMDiffAt
    apply (contDiffAt_piLp 2).2
    exact ha
  have hmem := hmap.preimage_mem_nhds (show P.source ∈ 𝓝 ((C.chart ∘ f) s) from
    by simpa only [Function.comp_apply, hp] using P.open_source.mem_nhds hpP)
  have hP' : ContMDiffAt 𝓘(ℝ, F) (𝓡 n) ∞ (P ∘ (C.chart ∘ f)) s := by
    apply hF.congr_of_eventuallyEq
    filter_upwards [hmem] with y hy using (hP hy).symm
  have h₀ : (C.chart ∘ f) s ∈ P.source := by simpa only [Function.comp_apply, hp] using hpP
  have hInv := (P.contMDiffOn_invFun.contMDiffAt
    (P.open_target.mem_nhds (P.map_source h₀))).comp s hP'
  apply (contMDiffAt_iff_contDiffAt.mp hInv).congr_of_eventuallyEq
  filter_upwards [hmem] with y hy using (P.left_inv hy).symm

end DifferentialGeometry.RiemannianModelChart

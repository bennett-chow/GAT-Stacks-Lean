/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted averaging on compact complex manifolds.
-/
import ChartPatch
import ChartLowerVolume
import BallProbability
import ChartLeviMean
import CoverPotentials
import SmoothMeansRestriction

/-! # A family of averages with a common density bound

Choose the local primitive before the neighborhood. Given the
neighborhood, one small radius works for every center close to p.
The bound on the density can depend on this radius. The test function
does not enter the choice of primitive, patch, radius or measure.
-/

noncomputable section
open Bundle Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent
open Set Metric MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- Normalized coordinate balls provide the test measures for any form
with a smooth local potential at every point. -/
theorem global_chart_means (h : SmoothRiemannianMetric II M) {H : Form E M 2}
    (pot : HasLocalPotentials H) :
    GlobalSmoothMeans (riemannianVolumeMeasure II M h) H := by
  let ν := riemannianVolumeMeasure II M h
  let : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  let ρ := (modelHaar : Measure E)
  intro p
  obtain ⟨q, hq⟩ := pot p
  refine ⟨q, q.contMDiff.continuous.continuousAt, ?_⟩
  intro O hO
  obtain ⟨O', sub, hO', hpO⟩ := mem_nhds_iff.mp hO
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source E p
  let D := c.target ∩ c.symm ⁻¹' {x | ∀ u v : TangentSpace II x,
    H x ![u, v] = manifoldDdc J q q.contMDiff x ![u, v]}
  have hD : D ∈ 𝓝 (c p) := by
    refine inter_mem (c.open_target.mem_nhds (c.map_source hp))
      ((c.continuousAt_symm (c.map_source hp)).preimage_mem_nhds ?_)
    rw [c.left_inv hp]
    exact hq
  have hd : D ⊆ c.target := inter_subset_left
  have hlevi := potential_chart_levi H c hc q hd (fun _ hz => hz.2)
  obtain ⟨W, hW, hsource, K, hK, hKD, hKO, r, hr, hfit⟩ :=
    chart_patch c hp (hO'.mem_nhds hpO) hD hd
  obtain ⟨a, ha, hdom⟩ := chart_lower_modelHaar h c hc hK (hKD.trans hd)
  have pos (y : E) : 0 < ρ.real (ball y r) :=
    ENNReal.toReal_pos (measure_ball_pos ρ y hr).ne' measure_ball_ne_top
  refine ⟨W, hW, a / ρ.real (ball (0 : E) r), div_pos ha (pos 0), ?_⟩
  intro x hx
  have hsub : ball (c x) r ⊆ K :=
    (ball_subset_ball (by linarith only [hr] : r ≤ 2 * r)).trans (hfit x hx)
  have hmeas : AEMeasurable c.symm (ρ.restrict (ball (c x) r)) :=
    (c.continuousOn_symm.mono (hsub.trans (hKD.trans hd))).aemeasurable measurableSet_ball
  obtain ⟨σ, hσ, hd', hOσ, integrals⟩ :=
    ball_probability ρ ν (c x) hr ha c.symm hmeas hO'.measurableSet
      (fun _ hz => hKO (hsub hz)) (hdom _ hsub)
  have hb (f : M → ℝ) (hf : Continuous f) :
      ∃ C : ℝ, ∀ z ∈ ball (c x) r, |f (c.symm z)| ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨C, fun z _ => by rw [← Real.norm_eq_abs]; exact hC (c.symm z) (mem_univ _)⟩
  have hqc := q.contMDiff.continuous
  refine ⟨σ, hσ, hd', hOσ.mono (fun _ hz => sub hz),
    (integrals q hqc.measurable (hb q hqc)).1, ?_⟩
  intro w hw
  have hc' : Continuous (fun z => w z + q z) := w.contMDiff.continuous.add hqc
  rw [(integrals _ hc'.measurable (hb _ hc')).2, le_div_iff₀ (pos (c x)), mul_comm]
  have hm := chart_levi_mean ρ H c D (⇑q ∘ c.symm) hc hd hlevi (c x) r hr
    ((hfit x hx).trans hKD) w hw
  simpa only [Function.comp_apply, c.left_inv (hsource hx)] using hm

end MMPCheck
end

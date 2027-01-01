/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.CompactVolumeDomination

/-! # Joint slice-volume ratios and uniform mutual domination -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual volume-density ratio is jointly continuous in both slice
times and the spatial point on the original locally smooth time set. -/
theorem LocallySmoothOn.joint_volume_density_continuousOn
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} (hg : LocallySmoothOn g J) :
    ContinuousOn (fun p : (ℝ × ℝ) × M => riemannianVolumeDensity (g p.1.1) (g p.1.2) p.2)
      ((J ×ˢ J) ×ˢ univ) := by
  let q := g 0
  have hc := riemannianVolumeDensity_family_continuousOn q g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g J hg.contMDiffOn α i j).continuousOn)
  have h₁ : ContinuousOn (fun p : (ℝ × ℝ) × M => riemannianVolumeDensity q (g p.1.1) p.2)
      ((J ×ˢ J) ×ˢ univ) :=
    hc.comp (f := fun p : (ℝ × ℝ) × M => (p.1.1, p.2))
      (continuous_fst.fst.prodMk continuous_snd).continuousOn
      (fun _ hp => ⟨hp.1.1, mem_univ _⟩)
  have h₂ : ContinuousOn (fun p : (ℝ × ℝ) × M => riemannianVolumeDensity q (g p.1.2) p.2)
      ((J ×ˢ J) ×ˢ univ) :=
    hc.comp (f := fun p : (ℝ × ℝ) × M => (p.1.2, p.2))
      (continuous_fst.snd.prodMk continuous_snd).continuousOn
      (fun _ hp => ⟨hp.1.2, mem_univ _⟩)
  apply (h₂.div h₁ (fun p _ => (riemannianVolumeDensity_pos q (g p.1.1) p.2).ne')).congr
  intro p _
  apply (eq_div_iff (riemannianVolumeDensity_pos q (g p.1.1) p.2).ne').mpr
  rw [mul_comm, riemannianVolumeDensity_mul]

/-- One numerical constant compares every pair of actual slice measures on
a compact locally smooth time set, including both outer faces. -/
theorem LocallySmoothOn.exists_mutual_volume_dominating_constant
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : LocallySmoothOn g J) (hJ : IsCompact J) :
    ∃ C ≥ 0, ∀ s ∈ J, ∀ t ∈ J, riemannianVolumeMeasure I M (g s) ≤
      ENNReal.ofReal C • riemannianVolumeMeasure I M (g t) := by
  obtain ⟨B, hB⟩ := ((hJ.prod hJ).prod isCompact_univ).exists_bound_of_continuousOn
    hg.joint_volume_density_continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro s hs t ht
  rw [riemannianVolumeMeasure_eq_withDensity (g t) (g s)]
  have hh : (fun x => ENNReal.ofReal (riemannianVolumeDensity (g t) (g s) x)) ≤
      fun _ => ENNReal.ofReal (max B 0) := by
    intro x
    apply ENNReal.ofReal_le_ofReal
    exact (le_abs_self _).trans ((hB ((t, s), x) ⟨⟨ht, hs⟩, mem_univ _⟩).trans
      (le_max_left _ _))
  simpa only [withDensity_const] using withDensity_mono (Eventually.of_forall hh)

/-- The total actual slice volume has one finite numerical bound on a
compact locally smooth time set, with no nonemptiness assumption. -/
theorem LocallySmoothOn.exists_total_volume_bound
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : LocallySmoothOn g J) (hJ : IsCompact J) :
    ∃ V ≥ 0, ∀ t ∈ J, (riemannianVolumeMeasure I M (g t) univ).toReal ≤ V := by
  obtain ⟨C, hC, hdom⟩ := hg.exists_volume_dominating_constant hJ (g 0)
  let μ := riemannianVolumeMeasure I M (g 0)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g 0)
  refine ⟨C * (μ univ).toReal, mul_nonneg hC ENNReal.toReal_nonneg, ?_⟩
  intro t ht
  have hm : riemannianVolumeMeasure I M (g t) univ ≤ ENNReal.ofReal C * μ univ :=
    (hdom t ht) univ
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ)) hm
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using h

end RicciFlow.Geometry.Metric.Family

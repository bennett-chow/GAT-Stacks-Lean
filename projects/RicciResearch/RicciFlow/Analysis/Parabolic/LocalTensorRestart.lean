/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.StrongTensorEvolution

/-! Uniform local restart near a fixed time. The principal perturbation
vanishes at the center, but need not vanish at the actual restart time. -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open scoped Manifold ContDiff Topology NNReal

namespace RicciFlow.Analysis.Parabolic

private theorem exists_restart_bounds
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {b c : ℝ} (hc : c ∈ Icc 0 b) (A : ℝ → X) (B : ℝ → Y)
    (hA : ContinuousOn A (Icc 0 b)) (hB : ContinuousOn B (Icc 0 b))
    (hAc : A c = 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ z T : ℝ, z ∈ Icc 0 b → dist z c < δ → 0 < T → T ≤ δ → z + T ≤ b →
        (∀ r ∈ Icc 0 T, ‖A (z + r)‖ ≤ (1 / 8 : ℝ)) ∧
        (∀ r ∈ Icc 0 T, ‖B (z + r)‖ ≤ ‖B c‖ + 1) ∧
        (1 / 8 : ℝ) * (1 + T) + (‖B c‖ + 1) * (2 * Real.sqrt T) < 1 := by
  have hAn : ∀ᶠ r in 𝓝[Icc 0 b] c, ‖A r‖ < (1 / 8 : ℝ) :=
    (hA c hc).norm.eventually_lt_const (by simp [hAc])
  have hBn : ∀ᶠ r in 𝓝[Icc 0 b] c, ‖B r‖ < ‖B c‖ + 1 :=
    (hB c hc).norm.eventually_lt_const (by linarith)
  obtain ⟨ε, hε, hbounds⟩ := Metric.mem_nhdsWithin_iff.mp (hAn.and hBn)
  have hcont : ContinuousAt
      (fun T : ℝ => (1 / 8 : ℝ) * (1 + T) + (‖B c‖ + 1) * (2 * Real.sqrt T)) 0 := by
    fun_prop
  have hsmall : ∀ᶠ T in 𝓝[≥] (0 : ℝ),
      (1 / 8 : ℝ) * (1 + T) + (‖B c‖ + 1) * (2 * Real.sqrt T) < 1 :=
    nhdsWithin_le_nhds (hcont.eventually_lt_const (by norm_num))
  obtain ⟨T₀, hT₀, hsmall₀⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hsmall
  let δ := min (ε / 3) (min T₀ 1)
  have hδ : 0 < δ := lt_min (by positivity) (lt_min hT₀ zero_lt_one)
  have hδε : δ ≤ ε / 3 := min_le_left _ _
  have hδT₀ : δ ≤ T₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro z T hz hzc hT hTδ hzT
  have hpoint (r : ℝ) (hr : r ∈ Icc 0 T) :
      ‖A (z + r)‖ < (1 / 8 : ℝ) ∧ ‖B (z + r)‖ < ‖B c‖ + 1 := by
    apply hbounds
    refine ⟨?_, ⟨by linarith [hz.1, hr.1], by linarith [hr.2]⟩⟩
    change dist (z + r) c < ε
    have hd : dist (z + r) c ≤ r + dist z c := by
      have h := dist_triangle (z + r) z c
      simpa only [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hr.1] using h
    linarith [hr.2]
  exact ⟨fun r hr => (hpoint r hr).1.le, fun r hr => (hpoint r hr).2.le,
    hsmall₀ ⟨hT.le, hTδ.trans hδT₀⟩⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- Near any center where the principal perturbation vanishes, one radius
works for every nearby restart time, every shorter interval in the time domain,
and every initial datum in the natural trace space. -/
theorem exists_local_tensor_restart_radius
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {b c : ℝ} (hc : c ∈ Icc 0 b)
    (A2 : ℝ → TensorHs g r s (a + 2) →L[ℝ] TensorHs g r s a)
    (A1 : ℝ → TensorHs g r s (a + 1) →L[ℝ] TensorHs g r s a)
    (hA2 : ContinuousOn A2 (Icc 0 b)) (hA1 : ContinuousOn A1 (Icc 0 b))
    (hA2c : A2 c = 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ z T : ℝ, z ∈ Icc 0 b → dist z c < δ → 0 < T → T ≤ δ → z + T ≤ b →
      ∀ u0 : TensorHs g r s (a + 1),
      ∃! p : timeH1 (TensorHs g r s a) T × timeL2 (TensorHs g r s (a + 2)) T,
        timeH1.trace0 _ T p.1 = tensorHsInclusion (show a ≤ a + 1 by linarith) u0 ∧
        timeL2Inclusion (show a ≤ a + 2 by linarith) p.2 = timeH1.toTimeL2 _ T p.1 ∧
        (timeH1.timeDeriv _ T p.1 : ℝ → TensorHs g r s a) =ᵐ[timeMeasure T]
          fun t => tensorScaleLaplacian a (p.2 t) + A2 (z + t) (p.2 t) +
            A1 (z + t) (tensorHsInclusion (show a + 1 ≤ a + 2 by linarith) (p.2 t)) := by
  obtain ⟨δ, hδ, hδ1, hbounds⟩ := exists_restart_bounds hc A2 A1 hA2 hA1 hA2c
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro z T hz hzc hT hTδ hzT u0
  obtain ⟨h2, h1, hsmall⟩ := hbounds z T hz hzc hT hTδ hzT
  have hmap : MapsTo (fun t : ℝ => z + t) (Icc 0 T) (Icc 0 b) := by
    intro t ht
    exact ⟨by linarith [hz.1, ht.1], by linarith [ht.2]⟩
  have hshift : ContinuousOn (fun t : ℝ => z + t) (Icc 0 T) := by fun_prop
  have hm2 : AEStronglyMeasurable (fun t => A2 (z + t)) (timeMeasure T) :=
    (hA2.comp hshift hmap).aestronglyMeasurable measurableSet_Icc
  have hm1 : AEStronglyMeasurable (fun t => A1 (z + t)) (timeMeasure T) :=
    (hA1.comp hshift hmap).aestronglyMeasurable measurableSet_Icc
  let C2 : ℝ≥0 := ⟨1 / 8, by positivity⟩
  let C1 : ℝ≥0 := ⟨‖A1 c‖ + 1, by positivity⟩
  have hb2 : ∀ᵐ t ∂timeMeasure T, ‖A2 (z + t)‖ ≤ (C2 : ℝ) :=
    (ae_restrict_mem measurableSet_Icc).mono (fun t ht => h2 t ht)
  have hb1 : ∀ᵐ t ∂timeMeasure T, ‖A1 (z + t)‖ ≤ (C1 : ℝ) :=
    (ae_restrict_mem measurableSet_Icc).mono (fun t ht => h1 t ht)
  exact exists_unique_tensor_strong_evolution hT (hTδ.trans hδ1) u0
    (fun t => A2 (z + t)) hm2 C2 hb2 (fun t => A1 (z + t)) hm1 C1 hb1 hsmall

end RicciFlow.Analysis.Parabolic

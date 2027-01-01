/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalKernelBuffer

/-! # Positive compact-band density for the actual shrinker kernel

The reference measure is the actual time-zero Riemannian volume of the
scaled canonical flow. The kernel and this density represent the same supplied
pole measures. No lower bound away from a fixed compact strict-past band is
asserted.
-/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On a compact strict-past band, the true minimal pole kernel has one
positive lower bound relative to the fixed time-zero volume. The returned
fundamental density represents the original transported kernel measures. -/
theorem exists_canonical_kernel_uniform_lower_bound
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M)
    (hmin : HasMinimalRescaledPoleKernels hn μ)
    {q h a b : ℝ} (hq : 0 < q) (hh : h < q) (hb : b < h)
    (p : M) {C : Set M} (hC : IsCompact C) :
    let G := localSignScaledMetric hn q hq
    let ν := transportedPoleMeasure hn μ q h p
    ∃ (l : ℝ) (k : ℝ → M → ℝ) (c : ℝ), l < a ∧ l < h ∧
      IsMinimalConjugateDensity G l h p ν k ∧ 0 < c ∧
      ∀ t ∈ Icc a b, ∀ y ∈ C,
        c ≤ k t y * riemannianVolumeDensity (G 0) (G t) y := by
  intro G ν
  let l := min a h - 1
  have hl : l < h := by dsimp only [l]; linarith only [min_le_right a h]
  have hla : l < a := by dsimp only [l]; linarith only [min_le_left a h]
  have hwin : Icc a b ⊆ Ioo l h := fun t ht =>
    ⟨hla.trans_le ht.1, ht.2.trans_lt hb⟩
  obtain ⟨k, hk⟩ := hmin q l h hq hl hh p
  have hsol := scalarBlowupMetric_isSolutionOn hn hq
    (RealTimeInterval.infiniteOpen q 0 hq) (fun _ ht => ht)
  have hmetric : tensor0SFamilyContinuousOnSet 2 (Icc a b)
      (fun t x => Tensor0SBundle.metricTensorField (I := 𝓘(ℝ, E)) (G t) x) :=
    hsol.smoothMetric.metricTensor_cont.mono (fun _ ht => ht.2.trans_lt (hb.trans hh))
  have hd := riemannianVolumeDensity_family_continuousOn (G 0) G
    hmetric.continuousOn_chartGram
  let D := fun t y => k t y * riemannianVolumeDensity (G 0) (G t) y
  have hc : ContinuousOn (uncurry D) (Icc a b ×ˢ univ) :=
    (hk.fundamental.smooth.continuousOn.mono (prod_mono hwin Subset.rfl)).mul hd
  have hpos (t : ℝ) (ht : t ∈ Icc a b) (y : M) : 0 < D t y :=
    mul_pos (hk.fundamental.positive t (hwin ht) y)
      (riemannianVolumeDensity_pos (G 0) (G t) y)
  by_cases hne : (Icc a b ×ˢ C).Nonempty
  · obtain ⟨z, hz, hm⟩ := (isCompact_Icc.prod hC).exists_isMinOn hne
      (hc.mono (prod_mono Subset.rfl (subset_univ C)))
    refine ⟨l, k, D z.1 z.2, hla, hl, hk, hpos _ hz.1 _, ?_⟩
    intro t ht y hy
    exact hm (show (t, y) ∈ Icc a b ×ˢ C from ⟨ht, hy⟩)
  · refine ⟨l, k, 1, hla, hl, hk, zero_lt_one, ?_⟩
    intro t ht y hy
    exact False.elim (hne ⟨(t, y), ht, hy⟩)

end RicciFlow.VolumeDichotomy

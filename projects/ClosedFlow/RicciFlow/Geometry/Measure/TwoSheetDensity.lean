/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.LocalIsometryDensity

/-! # Ordinary-volume densities on a two-sheet local isometry

The hypotheses concern the covering fibers and pushforward of measures. The
pointwise density sum is derived using one injectivity sheet and its disjoint
image under the free involution.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Measure

private theorem density_le_of_local_mass_eq
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {f g : X → ℝ≥0∞} (hf : Continuous f) (hg : Continuous g)
    (hmass : ∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ U : TopologicalSpace.Opens X, (U : Set X) ⊆ V →
        μ.withDensity f U = μ.withDensity g U) : ∀ x, f x ≤ g x := by
  intro x
  by_contra hbad
  obtain ⟨b, hgb, hbf⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_of_not_ge hbad)
  obtain ⟨a, hba, haf⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hbf
  obtain ⟨V, hV, hxV, hmassV⟩ := hmass x
  let U : TopologicalSpace.Opens X :=
    ⟨V ∩ {z | (a : ℝ≥0∞) < f z ∧ g z < (b : ℝ≥0∞)},
      hV.inter ((isOpen_lt continuous_const hf).inter (isOpen_lt hg continuous_const))⟩
  have hxU : x ∈ U := ⟨hxV, haf, hgb⟩
  have hpos : 0 < μ U := U.isOpen.measure_pos μ ⟨x, hxU⟩
  have hlower : (a : ℝ≥0∞) * μ U ≤ μ.withDensity f U := by
    rw [withDensity_apply _ U.isOpen.measurableSet, ← setLIntegral_const]
    exact setLIntegral_mono' U.isOpen.measurableSet (fun z hz => hz.2.1.le)
  have hupper : μ.withDensity g U ≤ (b : ℝ≥0∞) * μ U := by
    rw [withDensity_apply _ U.isOpen.measurableSet, ← setLIntegral_const]
    exact setLIntegral_mono' U.isOpen.measurableSet (fun z hz => hz.2.2.le)
  have heq := hmassV U (fun _ hz => hz.1)
  exact (not_le_of_gt (ENNReal.mul_lt_mul_left hpos.ne' (measure_ne_top μ U) hba))
    (hlower.trans (heq ▸ hupper))

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On one injectivity sheet a local isometry pushes restricted ordinary volume
onto the restricted base volume. -/
theorem map_restrict_volume_of_injOn_local_isometry
    (g : SmoothRiemannianMetric I M) (gLift : SmoothRiemannianMetric I N)
    {π : N → M} (hπ : IsLocalDiffeomorph I I ∞ π)
    (hmetric : ∀ y, ∀ v w : TangentSpace I y,
      gLift.inner y v w = g.inner (π y) (mfderiv I I π y v) (mfderiv I I π y w))
    (U : TopologicalSpace.Opens N) (hinj : InjOn π U) :
    Measure.map π ((riemannianVolumeMeasure I N gLift).restrict U) =
      (riemannianVolumeMeasure I M g).restrict (π '' (U : Set N)) := by
  have hp := hπ.contMDiff.continuous.measurable
  ext B hB
  rw [Measure.map_apply hp hB, Measure.restrict_apply (hp hB), Measure.restrict_apply hB]
  rw [DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injOn_local_isometry
    gLift g π U (hπ.isLocalDiffeomorphOn U) hinj (fun y _ => hmetric y)
    ((hp hB).inter U.isOpen.measurableSet) (inter_subset_right)]
  congr 1
  ext z
  simp only [mem_image, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨y, ⟨hyB, hyU⟩, rfl⟩
    exact ⟨hyB, y, hyU, rfl⟩
  · rintro ⟨hzB, y, hyU, rfl⟩
    exact ⟨y, ⟨hzB, hyU⟩, rfl⟩

/-- A free two-sheet local isometry converts the two deck-related weighted
measures into the exact sum of their continuous ordinary-volume densities. -/
theorem density_add_eq_comp_of_two_sheet_local_isometry
    (g : SmoothRiemannianMetric I M) (gLift : SmoothRiemannianMetric I N)
    {π : N → M} (hπ : IsLocalDiffeomorph I I ∞ π)
    (hmetric : ∀ y, ∀ v w : TangentSpace I y,
      gLift.inner y v w = g.inner (π y) (mfderiv I I π y v) (mfderiv I I π y w))
    (d : N ≃ₜ N) (hinv : Function.Involutive d) (hfree : ∀ y, d y ≠ y)
    (hproj : ∀ y, π (d y) = π y)
    (hfiber : ∀ x y, π x = π y → y = x ∨ y = d x)
    {ρ : M → ℝ≥0∞} {ρ₁ ρ₂ : N → ℝ≥0∞}
    (hρ : Continuous ρ) (hρ₁ : Continuous ρ₁) (hρ₂ : Continuous ρ₂)
    (hmap : Measure.map π ((riemannianVolumeMeasure I N gLift).withDensity ρ₁) =
      (riemannianVolumeMeasure I M g).withDensity ρ)
    (hdeck : Measure.map d ((riemannianVolumeMeasure I N gLift).withDensity ρ₁) =
      (riemannianVolumeMeasure I N gLift).withDensity ρ₂) :
    ∀ y, ρ₁ y + ρ₂ y = ρ (π y) := by
  let μ := riemannianVolumeMeasure I N gLift
  let ν := riemannianVolumeMeasure I M g
  let μ₁ := μ.withDensity ρ₁
  let μ₂ := μ.withDensity ρ₂
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure gLift
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace gLift
  have hlocal : ∀ y, ∃ V : Set N, IsOpen V ∧ y ∈ V ∧
      ∀ U : TopologicalSpace.Opens N, (U : Set N) ⊆ V →
        μ.withDensity (ρ₁ + ρ₂) U = μ.withDensity (ρ ∘ π) U := by
    intro y
    obtain ⟨Φ, hyΦ, hEq⟩ := hπ y
    refine ⟨Φ.source, Φ.open_source, hyΦ, ?_⟩
    intro U hU
    have hinj : InjOn π U := by
      intro x hx z hz hxz
      exact Φ.injOn (hU hx) (hU hz)
        ((hEq (hU hx)).symm.trans (hxz.trans (hEq (hU hz))))
    have himage : IsOpen (π '' (U : Set N)) := hπ.isOpenMap _ U.isOpen
    have hdimage : IsOpen (d '' (U : Set N)) := d.isOpenMap _ U.isOpen
    have hpre : π ⁻¹' (π '' (U : Set N)) = (U : Set N) ∪ d '' (U : Set N) := by
      ext z
      constructor
      · rintro ⟨x, hx, hxz⟩
        rcases hfiber x z hxz with h | h
        · exact Or.inl (h ▸ hx)
        · exact Or.inr ⟨x, hx, h.symm⟩
      · rintro (hz | ⟨x, hx, rfl⟩)
        · exact ⟨z, hz, rfl⟩
        · exact ⟨x, hx, (hproj x).symm⟩
    have hdisj : Disjoint (U : Set N) (d '' (U : Set N)) := by
      apply Set.disjoint_left.mpr
      rintro z hz ⟨x, hx, rfl⟩
      exact hfree x (hinj hz hx (hproj x))
    have hdpre : d ⁻¹' (U : Set N) = d '' (U : Set N) := by
      ext z
      constructor
      · intro hz
        exact ⟨d z, hz, hinv z⟩
      · rintro ⟨x, hx, rfl⟩
        change d (d x) ∈ (U : Set N)
        rw [hinv x]
        exact hx
    have hmass : μ₁ U + μ₂ U = ν.withDensity ρ (π '' (U : Set N)) := by
      rw [← hmap, Measure.map_apply hπ.contMDiff.continuous.measurable himage.measurableSet,
        hpre, measure_union hdisj hdimage.measurableSet]
      congr 1
      change ((riemannianVolumeMeasure I N gLift).withDensity ρ₂) U =
        ((riemannianVolumeMeasure I N gLift).withDensity ρ₁) (d '' (U : Set N))
      rw [← hdeck, Measure.map_apply d.continuous.measurable U.isOpen.measurableSet, hdpre]
    calc
      μ.withDensity (ρ₁ + ρ₂) U = μ₁ U + μ₂ U := by
        rw [withDensity_add_left hρ₁.measurable, Measure.add_apply]
      _ = ν.withDensity ρ (π '' (U : Set N)) := hmass
      _ = μ.withDensity (ρ ∘ π) U := by
        rw [withDensity_apply _ himage.measurableSet,
          withDensity_apply _ U.isOpen.measurableSet,
          ← map_restrict_volume_of_injOn_local_isometry g gLift hπ hmetric U hinj]
        exact lintegral_map hρ.measurable hπ.contMDiff.continuous.measurable
  intro y
  apply le_antisymm
  · exact density_le_of_local_mass_eq μ (hρ₁.add hρ₂)
      (hρ.comp hπ.contMDiff.continuous) hlocal y
  · apply density_le_of_local_mass_eq μ (hρ.comp hπ.contMDiff.continuous)
      (hρ₁.add hρ₂) ?_ y
    intro z
    obtain ⟨V, hV, hzV, hm⟩ := hlocal z
    exact ⟨V, hV, hzV, fun U hU => (hm U hU).symm⟩

end RicciFlow.Geometry.Measure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Measure.LocalIsometryOn
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Density domination on a local-isometry sheet

If a weighted ordinary Riemannian volume pushes forward to another such
measure, the continuous lifted density is no larger than the pulled-back base
density. Localization to one injectivity sheet needs no covering degree or
fiber-sum formula.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Geometry.Measure

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Pushforward of weighted ordinary volumes under a smooth local isometry
forces pointwise domination of their continuous densities. -/
theorem density_le_comp_of_map_withDensity_local_isometry
    (g : SmoothRiemannianMetric I M) (gLift : SmoothRiemannianMetric I N)
    {π : N → M} (hπ : IsLocalDiffeomorph I I ∞ π)
    (hmetric : ∀ y, ∀ v w : TangentSpace I y,
      gLift.inner y v w = g.inner (π y) (mfderiv I I π y v) (mfderiv I I π y w))
    {ρ : M → ℝ≥0∞} {ρLift : N → ℝ≥0∞}
    (hρ : Continuous ρ) (hρLift : Continuous ρLift)
    (hmap : Measure.map π ((riemannianVolumeMeasure I N gLift).withDensity ρLift) =
      (riemannianVolumeMeasure I M g).withDensity ρ) :
    ∀ y, ρLift y ≤ ρ (π y) := by
  intro y
  by_contra hbad
  obtain ⟨b, hρb, hbLift⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_of_not_ge hbad)
  obtain ⟨a, hba, haLift⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hbLift
  obtain ⟨Φ, hyΦ, hEq⟩ := hπ y
  let U : TopologicalSpace.Opens N :=
    ⟨Φ.source ∩ {x | (a : ℝ≥0∞) < ρLift x ∧ ρ (π x) < (b : ℝ≥0∞)},
      Φ.open_source.inter ((isOpen_lt continuous_const hρLift).inter
        (isOpen_lt (hρ.comp hπ.contMDiff.continuous) continuous_const))⟩
  have hyU : y ∈ U := ⟨hyΦ, haLift, hρb⟩
  have hinj : InjOn π U := by
    intro x hx z hz hxz
    exact Φ.injOn hx.1 hz.1 ((hEq hx.1).symm.trans (hxz.trans (hEq hz.1)))
  have hlocal : IsLocalDiffeomorphOn I I ∞ π U := fun x => hπ x.val
  have himage : IsOpen (π '' (U : Set N)) := hπ.isOpenMap U U.isOpen
  let volLift := riemannianVolumeMeasure I N gLift
  let volBase := riemannianVolumeMeasure I M g
  let : volLift.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure gLift
  let : IsFiniteMeasure volLift := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace gLift
  have hvol : volLift U = volBase (π '' (U : Set N)) :=
    DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injOn_local_isometry
      gLift g π U hlocal hinj (fun x _ => hmetric x) U.isOpen.measurableSet Subset.rfl
  have hpos : 0 < volLift U := U.isOpen.measure_pos volLift ⟨y, hyU⟩
  have hlower : (a : ℝ≥0∞) * volLift U ≤ volLift.withDensity ρLift U := by
    rw [MeasureTheory.withDensity_apply _ U.isOpen.measurableSet, ← setLIntegral_const]
    exact setLIntegral_mono' U.isOpen.measurableSet (fun x hx => hx.2.1.le)
  have hupper : volBase.withDensity ρ (π '' (U : Set N)) ≤
      (b : ℝ≥0∞) * volBase (π '' (U : Set N)) := by
    rw [MeasureTheory.withDensity_apply _ himage.measurableSet, ← setLIntegral_const]
    apply setLIntegral_mono' himage.measurableSet
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2.2.le
  have hmass : volLift.withDensity ρLift U ≤ volBase.withDensity ρ (π '' (U : Set N)) := by
    rw [← hmap, Measure.map_apply hπ.contMDiff.continuous.measurable himage.measurableSet]
    exact measure_mono (fun x hx => ⟨x, hx, rfl⟩)
  have hcycle : (a : ℝ≥0∞) * volLift U ≤ (b : ℝ≥0∞) * volLift U := by
    exact hlower.trans (hmass.trans (hupper.trans_eq (by rw [← hvol])))
  exact (not_le_of_gt (ENNReal.mul_lt_mul_left hpos.ne' (measure_ne_top volLift U) hba)) hcycle

end RicciFlow.Geometry.Measure

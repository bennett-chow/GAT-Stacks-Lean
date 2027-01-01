/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.TwoScalarEnergySelection
import RicciFlow.MeasureTheory.Measure.SuccessiveTimeSelection

/-! # An actual time and nonempty regular two-coordinate fiber

The time is selected from the macroscopic spatial energy. The two levels
are then selected by successive scalar coarea on the actual induced first
level. A small measurable spacetime bad image is avoided. Joint measurability
of two-level fiber energy is neither an input nor an intermediate assertion.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Integration.Measure
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Analysis.Manifold.Coarea
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 2))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (f : M → ℝ) (s : ℝ) : MeasurableSpace {x : M // f x = s} := borel _
private local instance (f : M → ℝ) (s : ℝ) : BorelSpace {x : M // f x = s} := ⟨rfl⟩

/-- Quantitative one-row slicing production from macroscopic energy and a
small projected bad image. Every chosen value has an actual preimage, the
first level is regular, and the second restriction is regular on that level.
The reciprocal original-Gram energy cutoff is uniform in all row geometry. -/
theorem exists_time_nonempty_regular_two_scalar_fiber_avoiding_with_energy
    (g : ℝ → SmoothRiemannianMetric I M) {f h : ℝ → M → ℝ}
    {w : ℝ → M → ℝ≥0∞} {T : ℝ}
    (hf : ∀ τ ∈ Ioo (T - 2) (T - 1), ContMDiff I 𝓘(ℝ, ℝ) ∞ (f τ))
    (hh : ∀ τ ∈ Ioo (T - 2) (T - 1), ContMDiff I 𝓘(ℝ, ℝ) ∞ (h τ))
    (hw : ∀ τ ∈ Ioo (T - 2) (T - 1), Measurable (w τ))
    (himage : ∀ τ ∈ Ioo (T - 2) (T - 1), ∀ s ∈ Ioo (-1 : ℝ) 1,
      ∀ t ∈ Ioo (-1 : ℝ) 1, ∃ x : M, f τ x = s ∧ h τ x = t)
    {B : Set (ℝ × (ℝ × ℝ))} (hB : MeasurableSet B)
    (hsmall : volume.prod (volume.prod volume) B < 1 / 2)
    (hE : AEMeasurable (fun τ => ∫⁻ x, w τ x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g τ))
        (volume.restrict (Ioo (T - 2) (T - 1))))
    {C : ℝ≥0} (henergy : (∫⁻ τ in Ioo (T - 2) (T - 1), ∫⁻ x, w τ x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g τ)) ≤ C) :
    ∃ (τ : ℝ) (hτ : τ ∈ Ioo (T - 2) (T - 1)), ∃ s ∈ Ioo (-1 : ℝ) 1,
      ∃ t ∈ Ioo (-1 : ℝ) 1,
      ∃ hreg : ∀ x, f τ x = s → mfderiv I 𝓘(ℝ, ℝ) (f τ) x ≠ 0,
      let _ := regularLevelChartedSpace (hf τ hτ) s hreg
      let _ := regularLevelIsManifold (hf τ hτ) s hreg
      let _ : CompactSpace {x : M // f τ x = s} :=
        isCompact_iff_compactSpace.mp (isClosed_eq (hf τ hτ).continuous continuous_const).isCompact
      let gL := regularLevelMetric (g τ) (hf τ hτ) s hreg
      (τ, (s, t)) ∉ B ∧ (∃ x : M, f τ x = s ∧ h τ x = t) ∧
      (∀ x : {x : M // f τ x = s}, h τ x.1 = t →
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ)
          (h τ ∘ Subtype.val) x ≠ 0) ∧
      (∫⁻ x in {x : {x : M // f τ x = s} | h τ x.1 = t},
        w τ x.1 / ENNReal.ofReal (Real.sqrt (spatialTwoScalarGram (g τ) (f τ) (h τ) x.1).det)
          ∂riemannianHausdorffMeasure gL n) < ((2 * (C + 1) : ℝ≥0) : ℝ≥0∞) + 2 := by
  obtain ⟨τ, hτ, hsection, hspatial⟩ :=
    RicciFlow.MeasureTheory.exists_time_with_small_bad_section_and_energy hB hsmall hE henergy
  obtain ⟨s, hs, t, ht, hreg, havoid, hne, htreg, hbound⟩ :=
    exists_nonempty_regular_two_scalar_fiber_avoiding_with_energy (g τ)
      (measurable_prodMk_left hB) hsection (hf τ hτ) (hh τ hτ)
      (himage τ hτ) (hw τ hτ) hspatial.le
  exact ⟨τ, hτ, s, hs, t, ht, hreg, havoid, hne, htreg, hbound⟩

end RicciFlow.Analysis.Manifold.Coarea

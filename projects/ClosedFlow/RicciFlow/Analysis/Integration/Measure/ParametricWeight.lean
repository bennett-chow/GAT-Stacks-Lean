/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianParametricArea
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # Compact continuous actual volume weights in a parameter chart -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis.Integration.Measure
variable {m n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Actual Gram-weighted chart observable, extended by zero outside the parameter domain. -/
def parametricWeight (g : SmoothRiemannianMetric I M)
    (c : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I
      (EuclideanSpace ℝ (Fin m)) M ∞) (W : M → ℝ) : EuclideanSpace ℝ (Fin m) → ℝ :=
  c.source.indicator (fun y => immersionDensity g c y * W (c y))

/-- A compactly supported continuous observable inside the chart gives a
continuous compactly supported actual coordinate-volume weight. Compact support
strictly inside the chart controls the zero extension at its boundary. -/
theorem continuous_hasCompactSupport_parametricWeight
    (g : SmoothRiemannianMetric I M)
    (c : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I
      (EuclideanSpace ℝ (Fin m)) M ∞)
    {W : M → ℝ} (hW : Continuous W) (hK : HasCompactSupport W)
    (hs : tsupport W ⊆ c.target) :
    Continuous (parametricWeight g c W) ∧ HasCompactSupport (parametricWeight g c W) := by
  classical
  let K := c.symm '' tsupport W
  have hKc : IsCompact K :=
    hK.image_of_continuousOn (c.symm.contMDiffOn.continuousOn.mono hs)
  have hKU : K ⊆ c.source := by
    rintro y ⟨x, hx, rfl⟩
    exact c.symm.map_source (hs hx)
  have hsup : Function.support (parametricWeight g c W) ⊆ K := by
    intro y hy
    have hyU : y ∈ c.source := by
      by_contra h
      exact hy (Set.indicator_of_notMem h _)
    have hp : immersionDensity g c y * W (c y) ≠ 0 := by
      simpa only [Function.mem_support, parametricWeight, Set.indicator_of_mem hyU] using hy
    have hw : W (c y) ≠ 0 := (mul_ne_zero_iff.mp hp).2
    exact ⟨c y, subset_tsupport W hw, c.left_inv hyU⟩
  have himm (y : EuclideanSpace ℝ (Fin m)) (hy : y ∈ c.source) :
      Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I c y) := by
    let L := (c.isLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ∞ hy)
      |>.mfderivToContinuousLinearEquiv (by simp)
    exact L.injective
  have hD := continuousOn_immersionDensity g ⟨c.source, c.open_source⟩ c
    c.contMDiffOn himm
  have hp := hD.mul (hW.comp_continuousOn c.contMDiffOn.continuousOn)
  constructor
  · rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ c.source
    · apply (hp.continuousAt (c.open_source.mem_nhds hy)).congr_of_eventuallyEq
      filter_upwards [c.open_source.mem_nhds hy] with z hz
      exact Set.indicator_of_mem hz _
    · have hyK : y ∉ K := fun h => hy (hKU h)
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hyK] with z hz
      by_contra h
      exact hz (hsup h)
  · exact hKc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hsup hKc.isClosed)

end RicciFlow.Analysis.Integration.Measure

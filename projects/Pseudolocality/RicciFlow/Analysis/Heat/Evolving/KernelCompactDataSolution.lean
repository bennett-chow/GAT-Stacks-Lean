/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelCompactDataEquation
import RicciFlow.Analysis.Heat.Evolving.ContinuousInitialTrace

/-! # A bounded actual heat evolution from the same compact-data kernel integral -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s D : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Intrinsic kernel regularity, its actual forward equation and the uniform
initial estimate produce a bounded classical heat solution with the exact
original compact datum, including joint continuity on the full closed slab. -/
theorem compactDataEvolution_isHeatSolution
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (hforward : ∀ t ∈ Ioo s b, ∀ x y, HasDerivWithinAt (fun r => K x r y s)
      (laplacian (LeviCivita (g t)) (g t) (fun z => K z t y s) x) (Icc s b) t)
    (has : a ≤ s) (hsb : s ≤ b) {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hD : 0 ≤ D)
    (herror : ∀ t, s < t → t ≤ b → ∀ x,
      |(∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (g s)) - f x| ≤ D * (t - s)) :
    IsHeatSolution g s b f (compactDataEvolution g K s f) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution g K s f t x| ≤ B := by
  have he (t : ℝ) (ht : t ∈ Icc s b) (x : M) :
      |compactDataEvolution g K s f t x - f x| ≤ D * (t - s) := by
    by_cases hts : t = s
    · simp [hts, compactDataEvolution]
    · simpa only [compactDataEvolution, ite_eq_right hts] using
        herror t (lt_of_le_of_ne ht.1 (Ne.symm hts)) ht.2 x
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact continuousOn_closed_of_affine_initial_error _ f hf
      (fun x => by simp [compactDataEvolution])
      (continuousOn_compactDataEvolution_positive hK has hf hc) he
  · intro t ht
    exact (contMDiff_compactDataEvolution_slice hK has ht.1 ht.2.le hf hc).of_le (by decide)
  · intro t ht x
    exact hasDerivAt_compactDataEvolution hK hforward has ht hf hc x
  · intro x
    simp [compactDataEvolution]
  · obtain ⟨B₀, hB₀⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
    let B := max B₀ 0
    have hB : 0 ≤ B := le_max_right _ _
    have hfb (x : M) : |f x| ≤ B := by
      by_cases hx : x ∈ tsupport f
      · exact (show |f x| ≤ B₀ by simpa only [Real.norm_eq_abs] using hB₀ x hx).trans
          (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
        exact hB
    refine ⟨D * (b - s) + B, add_nonneg (mul_nonneg hD (sub_nonneg.mpr hsb)) hB, ?_⟩
    intro t ht x
    calc
      |compactDataEvolution g K s f t x| ≤
          |compactDataEvolution g K s f t x - f x| + |f x| := by
        simpa only [sub_add_cancel] using
          abs_add_le (compactDataEvolution g K s f t x - f x) (f x)
      _ ≤ D * (t - s) + B := add_le_add (he t ht x) (hfb x)
      _ ≤ D * (b - s) + B := add_le_add
        (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 s) hD) le_rfl

end RicciFlow.Analysis.Heat.Evolving

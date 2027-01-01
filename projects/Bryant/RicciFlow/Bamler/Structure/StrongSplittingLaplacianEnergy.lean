/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingHessianEnergy
import RicciFlow.Geometry.Flow.RicciFlow.LaplacianEnergy

/-! # Small Laplacian moments of strong splitting coordinates

The canonical Hessian trace inequality and space-time Cauchy--Schwarz give
the small Laplacian term in the mean computation preceding Bamler III
`eq_nabq_nabyi_computation`. All regularity comes from the original closed band.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The coordinate Laplacian square has a scale-invariant small time integral,
including both epsilon-band faces, with no entropy or dimension-positivity premise. -/
theorem IsStrongSplittingMap.laplacian_energy_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ ≤ ε / 2) (hr : 0 < r)
    (i : Fin k) :
    let F := fun t => ∫ x,
      (laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (y i t) x) ^ 2
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        2 * (Module.finrank ℝ E : ℝ) * δ / ε := by
  have hδε' : δ ≤ ε := by linarith only [hδε, hε.1]
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε') (sq_nonneg r)) T
  have hend : splittingEnd T ε r ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε' (sq_nonneg r)) T
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have he := laplacian_sq_time_integrable_and_le S hS hK hg (ha.trans hstart)
    horder.1.le horder.2 hTb ((Icc_subset_Icc hstart hend).trans hcarrier) p (y i)
    ((hy.smooth i).mono (prod_mono (Icc_subset_Icc hstart hend) Subset.rfl))
  refine ⟨he.1, he.2.trans ?_⟩
  have hb := mul_le_mul_of_nonneg_left
    (hy.hessian_energy_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier hδ hε hδε hr i)
    (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
  calc
    _ ≤ (Module.finrank ℝ E : ℝ) * (2 * δ / ε) := hb
    _ = 2 * (Module.finrank ℝ E : ℝ) * δ / ε := by ring

/-- The actual absolute coordinate Laplacian has first moment of order
`r * sqrt δ`, with the radius and dimension retained explicitly. -/
theorem IsStrongSplittingMap.abs_laplacian_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ ≤ ε / 2) (hr : 0 < r)
    (i : Fin k) :
    let F := fun t => ∫ x,
      |laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (y i t) x|
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        r * Real.sqrt (2 * (Module.finrank ℝ E : ℝ) * δ) / ε := by
  have hδε' : δ ≤ ε := by linarith only [hδε, hε.1]
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε') (sq_nonneg r)) T
  have hend : splittingEnd T ε r ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε' (sq_nonneg r)) T
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have he := abs_laplacian_time_integrable_and_le S hS hK hg (ha.trans hstart)
    horder.1.le horder.2 hTb ((Icc_subset_Icc hstart hend).trans hcarrier) p (y i)
    ((hy.smooth i).mono (prod_mono (Icc_subset_Icc hstart hend) Subset.rfl))
  have hlen : splittingEnd T ε r - splittingStart T ε r ≤ r ^ 2 / ε := by
    dsimp only [splittingStart, splittingEnd]
    rw [div_eq_mul_inv]
    nlinarith only [mul_nonneg hε.1.le (sq_nonneg r)]
  have hH := mul_le_mul_of_nonneg_left
    (hy.hessian_energy_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier hδ hε hδε hr i)
    (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
  refine ⟨he.1, he.2.trans ?_⟩
  calc
    _ ≤ Real.sqrt (r ^ 2 / ε) *
        Real.sqrt ((Module.finrank ℝ E : ℝ) * (2 * δ / ε)) :=
      mul_le_mul (Real.sqrt_le_sqrt hlen) (Real.sqrt_le_sqrt hH)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = r * Real.sqrt (2 * (Module.finrank ℝ E : ℝ) * δ) / ε := by
      rw [show (Module.finrank ℝ E : ℝ) * (2 * δ / ε) =
        (2 * (Module.finrank ℝ E : ℝ) * δ) / ε by ring]
      rw [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le,
        Real.sqrt_div (by positivity)]
      rw [div_mul_div_comm, ← sq, Real.sq_sqrt hε.1.le]

end RicciFlow.Bamler.Structure

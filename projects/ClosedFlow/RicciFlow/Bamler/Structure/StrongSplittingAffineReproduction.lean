/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingSecondMoment
import RicciFlow.Analysis.Heat.Evolving.ConservedMean

/-! # Actual heat reproduction for a centered action of the original coordinates

The original tested heat equation supplies the entire reproduction law.
No caloric extension of arbitrary out-of-band values is assumed. A later
P-star pole may lie beyond the smaller transformed test band as long as it
remains inside the original test band.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The centered finite row action of the original splitting coordinates
is reproduced at any actual pole within their original tested band. -/
theorem IsStrongSplittingMap.centered_row_action_eq_integral
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b T δ r s d : ℝ} {p : M} {k ℓ : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap g K T δ r p y)
    (hK : IsEvolvingHeatKernel g a b K) (ha : a ≤ splittingStart T δ r)
    (hs : s ∈ Icc (splittingStart T δ r) (splittingEnd T δ r))
    (hd : d ∈ Icc (splittingStart T δ r) (splittingEnd T δ r))
    (hsd : s < d) (hdb : d ≤ b) (A : Matrix (Fin ℓ) (Fin k) ℝ)
    (c : Fin k → ℝ) (i : Fin ℓ) (q : M) :
    (∑ j, A i j * (y j d q - c j)) =
      ∫ x, (∑ j, A i j * (y j s x - c j)) ∂conjugateKernelMeasure g K d q s := by
  let ν := conjugateKernelMeasure g K d q s
  have has : a ≤ s := ha.trans hs.1
  let _ : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hsd.le hdb q
  have hsub : Icc s d ⊆ Icc (splittingStart T δ r) (splittingEnd T δ r) :=
    Icc_subset_Icc hs.1 hd.2
  have hc (j : Fin k) : Continuous (y j s) := by
    have hh := (hy.smooth j).continuousOn.uncurry_left s hs
    exact continuousOn_univ.mp hh
  have hi (j : Fin k) : Integrable (y j s) ν :=
    (hc j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm (j : Fin k) : (∫ x, y j s x ∂ν) = y j d q := by
    have hu := isHeatSolution_of_contMDiffOn g s d (y j)
      ((hy.smooth j).mono (prod_mono hsub Subset.rfl))
      (fun t ht x => (hy.heat j t (hsub ht) x).mono hsub)
    have hh := hK.eq_kernelEvolution_of_heat_solution_on_subinterval has hsd hdb hu
      d ⟨hsd.le, le_rfl⟩ q
    rw [hK.kernelEvolution_eq_integral has hsd.le hdb q (y j s)] at hh
    exact hh.symm
  change (∑ j, A i j * (y j d q - c j)) =
    ∫ x, (∑ j, A i j * (y j s x - c j)) ∂ν
  symm
  rw [integral_finsetSum Finset.univ
    (f := fun j x => A i j * (y j s x - c j))
    (fun j _ => ((hi j).sub (integrable_const (c j))).const_mul (A i j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, integral_sub (hi j) (integrable_const (c j)), hm j]
  simp only [integral_const, probReal_univ, one_smul]
end RicciFlow.Bamler.Structure

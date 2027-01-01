/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.Splitting
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction
import RicciFlow.Analysis.Heat.Evolving.ConservedMean

/-! # Canonical caloric representatives of the actual strong coordinates

The SAME supplied kernel evolves each
original initial slice. Uniqueness proves equality with the original map on
its ENTIRE tested closed band. No continuation of the original arbitrary
total-function values outside that band is assumed. The representative is
smooth and caloric through the terminal pole, is zero there at the basepoint,
and genuinely restarts at every tested time using the same kernel.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The actual original kernel selects a representative through the pole. -/
def strongSplittingKernelRepresentative
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (T δ : ℝ)
    {k : ℕ} (y : Fin k → ℝ → M → ℝ) : Fin k → ℝ → M → ℝ :=
  fun j => kernelEvolution g K (splittingStart T δ 1) (y j (splittingStart T δ 1))

/-- The canonical representative retains all original tested values and every
strong-splitting field, and supplies the actual caloric extension and restart.
This constructs the extension rather than asking the caller to provide it. -/
theorem IsStrongSplittingMap.kernelRepresentative_spec
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b T δ : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap g K T δ 1 p y)
    (hK : IsEvolvingHeatKernel g a b K) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) :
    IsStrongSplittingMap g K T δ 1 p (strongSplittingKernelRepresentative g K T δ y) ∧
    (∀ j t, t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1) → ∀ x,
      strongSplittingKernelRepresentative g K T δ y j t x = y j t x) ∧
    (∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (strongSplittingKernelRepresentative g K T δ y j))
      (Icc (splittingStart T δ 1) T ×ˢ univ)) ∧
    (∀ j, IsHeatSolution g (splittingStart T δ 1) T (y j (splittingStart T δ 1))
      (strongSplittingKernelRepresentative g K T δ y j)) ∧
    (∀ j, strongSplittingKernelRepresentative g K T δ y j T p = 0) ∧
    (∀ j s, s ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1) →
      IsHeatSolution g s T (strongSplittingKernelRepresentative g K T δ y j s)
        (strongSplittingKernelRepresentative g K T δ y j) ∧
      ∀ t ∈ Icc s T, ∀ x,
        strongSplittingKernelRepresentative g K T δ y j t x =
          kernelEvolution g K s (strongSplittingKernelRepresentative g K T δ y j s) t x) := by
  let A := splittingStart T δ 1
  let d := splittingEnd T δ 1
  let U := strongSplittingKernelRepresentative g K T δ y
  obtain ⟨hAd, hdT⟩ := splitting_time_order (T := T) hδ.1 hδ.2 (by norm_num : (0 : ℝ) < 1)
  have hAT : A < T := hAd.trans hdT
  have hAb : A < b := hAT.trans_le hTb
  have hφ (j : Fin k) : ContMDiff I 𝓘(ℝ) ∞ (y j A) :=
    splitting_component_contMDiff (hy.smooth j) ⟨le_rfl, hAd.le⟩
  have hheat (j : Fin k) : IsHeatSolution g A T (y j A) (U j) :=
    (hK.solvesContinuousData A ⟨ha, hAb⟩ (y j A) (hφ j).continuous).restrict_terminal hTb
  have hsmooth (j : Fin k) : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (U j)) (Icc A T ×ˢ univ) :=
    (hK.smoothInitial A ⟨ha, hAb⟩ (y j A) (hφ j)).mono
      (prod_mono (Icc_subset_Icc le_rfl hTb) Subset.rfl)
  have hEq (j : Fin k) (t : ℝ) (ht : t ∈ Icc A d) (x : M) : U j t x = y j t x := by
    have hold := isHeatSolution_of_contMDiffOn g A d (y j) (hy.smooth j) (hy.heat j)
    exact (hK.eq_kernelEvolution_of_heat_solution_on_subinterval ha hAd (hdT.le.trans hTb)
      hold t ht x).symm
  have hfun (j : Fin k) (t : ℝ) (ht : t ∈ Icc A d) : U j t = y j t :=
    funext (hEq j t ht)
  have hgram (i j : Fin k) : splittingGramError g K T δ 1 p U i j =
      splittingGramError g K T δ 1 p y i j := by
    unfold splittingGramError
    congr 1
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only
    rw [hfun i t ht, hfun j t ht]
  have hstrong : IsStrongSplittingMap g K T δ 1 p U := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      exact (hsmooth j).mono (prod_mono (Icc_subset_Icc le_rfl hdT.le) Subset.rfl)
    · intro j t ht x
      have hh := (hy.heat j t ht x).congr (fun r hr => hEq j r hr x) (hEq j t ht x)
      exact hh.congr_deriv (congrArg (fun f => sliceLaplacian g t f x) (hfun j t ht)).symm
    · intro i j
      rw [hgram]
      exact hy.gram i j
    · intro j t ht
      rw [hfun j t ht]
      exact hy.mean j t ht
  have hpole (j : Fin k) : U j T p = 0 := by
    change kernelEvolution g K A (y j A) T p = 0
    rw [hK.kernelEvolution_eq_integral ha hAT.le hTb]
    exact hy.mean j A ⟨le_rfl, hAd.le⟩
  have hrestart (j : Fin k) (s : ℝ) (hs : s ∈ Icc A d) :
      IsHeatSolution g s T (U j s) (U j) ∧ ∀ t ∈ Icc s T, ∀ x,
        U j t x = kernelEvolution g K s (U j s) t x := by
    have hu : IsHeatSolution g s T (U j s) (U j) :=
      { continuous := (hheat j).continuous.mono (prod_mono (Icc_subset_Icc hs.1 le_rfl) Subset.rfl)
        spatialC2 := fun t ht => (hheat j).spatialC2 t ⟨hs.1.trans_lt ht.1, ht.2⟩
        equation := fun t ht => (hheat j).equation t ⟨hs.1.trans_lt ht.1, ht.2⟩
        initial := fun _ => rfl }
    exact ⟨hu, hK.eq_kernelEvolution_of_heat_solution_on_subinterval (ha.trans hs.1)
      (hs.2.trans_lt hdT) hTb hu⟩
  exact ⟨hstrong, hEq, hsmooth, hheat, hpole, hrestart⟩
end RicciFlow.Bamler.Structure

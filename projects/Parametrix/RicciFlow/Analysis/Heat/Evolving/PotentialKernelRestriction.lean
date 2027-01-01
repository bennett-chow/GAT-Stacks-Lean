/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernel
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction

/-!
# Exact restriction of the same general-potential kernel

The original coefficients, density and measures are retained. Finite solution
uniqueness is applied on the smaller slab itself, with continuous potential.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Local scalar coefficient smoothness restricts to a smaller closed slab. -/
theorem PotentialLocallySmoothOn.mono
    {Q : ℝ → M → ℝ} {a b c d : ℝ}
    (hQ : PotentialLocallySmoothOn (I := I) Q a b) (hac : a ≤ c) (hdb : d ≤ b) :
    PotentialLocallySmoothOn (I := I) Q c d := by
  intro p hp
  obtain ⟨U, hU, l, hl, he⟩ := hQ p ⟨⟨hac.trans hp.1.1, hp.1.2.trans hdb⟩, hp.2⟩
  exact ⟨U, hU, l, hl, fun q hq hqc => he q hq
    ⟨⟨hac.trans hqc.1.1, hqc.1.2.trans hdb⟩, hqc.2⟩⟩

/-- Restricting the terminal time preserves the exact finite solution class. -/
theorem IsPotentialHeatSolution.restrict_terminal
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ}
    {s b d : ℝ} {φ : M → ℝ} {u : ℝ → M → ℝ}
    (hu : IsPotentialHeatSolution g Q s b φ u) (hdb : d ≤ b) :
    IsPotentialHeatSolution g Q s d φ u where
  continuous := hu.continuous.mono (Set.prod_mono (Icc_subset_Icc le_rfl hdb) Subset.rfl)
  spatialC2 := fun t ht => hu.spatialC2 t ⟨ht.1, ht.2.trans_le hdb⟩
  equation := fun t ht => hu.equation t ⟨ht.1, ht.2.trans_le hdb⟩
  initial := hu.initial

variable [T2Space M] [CompactSpace M]

/-- Local smooth scalar coefficients are genuinely continuous on the closed slab. -/
theorem PotentialLocallySmoothOn.continuousOn
    {Q : ℝ → M → ℝ} {a b : ℝ} (hQ : PotentialLocallySmoothOn (I := I) Q a b) :
    ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ univ) := by
  obtain ⟨Qext, hs, he⟩ := exists_contMDiff_potential_extension hQ
  exact hs.continuous.continuousOn.congr (fun p hp => congrFun (he hp.1) p.2 |>.symm)

variable [I.Boundaryless]

/-- The same actual classical core restricts to any smaller time slab.
Uniqueness is re-proved by compact comparison on that slab itself. -/
theorem IsClassicalPotentialKernelCore.restrict
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b c d : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a b K)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ univ)) (hac : a ≤ c) (hdb : d ≤ b) :
    IsClassicalPotentialKernelCore g Q c d K := by
  have hsol : ∀ s ∈ Ico c d, ∀ φ : M → ℝ, Continuous φ →
      IsPotentialHeatSolution g Q s d φ (kernelEvolution g K s φ) := by
    intro s hs φ hφ
    exact (hK.solvesContinuousData s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ).restrict_terminal hdb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hsol, ?_, ?_⟩
  · intro s t hcs hst htd
    exact hK.continuousPoles s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s t hcs hst htd
    exact hK.spatialSmooth s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s t hcs hst htd
    exact hK.nonnegative s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s t hcs hst htd x y
    exact (hK.forward s t (hac.trans hcs) hst (htd.trans hdb) x y).mono
      (Icc_subset_Icc le_rfl hdb)
  · intro s t hcs hst htd
    exact hK.integrableEarlier s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s t hcs hst htd
    exact hK.integrableLater s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s r t hcs hsr hrt htd
    exact hK.composition s r t (hac.trans hcs) hsr hrt (htd.trans hdb)
  · intro s hs φ hφ u hu
    exact hu.unique (hsol s hs φ hφ)
      (hQ.mono (Set.prod_mono (Icc_subset_Icc (hac.trans hs.1) hdb) Subset.rfl))
  · intro s hs φ hφ U hU
    exact Filter.Eventually.filter_mono (nhdsWithin_mono s (Ioc_subset_Ioc le_rfl hdb))
      (hK.uniformInitial s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ U hU)

end RicciFlow.Analysis.Heat.Evolving

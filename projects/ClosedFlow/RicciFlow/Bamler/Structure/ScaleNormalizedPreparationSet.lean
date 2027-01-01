/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingPreparationSet
import RicciFlow.Bamler.Structure.ScaleNormalizedStaticScaling
import RicciFlow.Bamler.Structure.SelfsimilarScaling
import RicciFlow.Bamler.Structure.SplittingScalingEquivalence
import RicciFlow.Analysis.Parabolic.SpacetimeRescaling

/-! # The preparation set with explicitly scale-normalized staticity -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The preparation set for the corrected scale-normalized variant.
Selfsimilarity and both signed weak-splitting conditions are unchanged. -/
def scaleNormalizedSplittingPreparationSet {J : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (δ ε r : ℝ) (k : ℕ) : Set (M × ℝ) :=
  {z | IsAlmostSelfsimilar S K z.2 δ r z.1 ∧
    ¬ IsWeaklySplit S.base.metric K z.2 ε r z.1 ((k : ℤ) + 1) ∧
    ¬ (IsScaleNormalizedAlmostStatic S K z.2 ε r z.1 ∧
      IsWeaklySplit S.base.metric K z.2 ε r z.1 ((k : ℤ) - 1))}

/-- The already verified literal unit preparation theorem applies
exactly to this unit-radius set. -/
theorem scaleNormalizedSplittingPreparationSet_one
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (δ ε : ℝ) (k : ℕ) :
    scaleNormalizedSplittingPreparationSet S K δ ε 1 k = splittingPreparationSet S K δ ε 1 k := by
  ext z
  simp only [scaleNormalizedSplittingPreparationSet, splittingPreparationSet,
    isScaleNormalizedAlmostStatic_one_iff]

/-- Transport a preparation point, including both nonsplitting
conditions. The original physical kernel band supplies the potential
identity; no rescaled analytic conclusions are supplied by the caller. -/
theorem mem_scaleNormalizedSplittingPreparationSet_rescaled
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ ε r : ℝ} {k : ℕ} {z : M × ℝ}
    (hz : z ∈ scaleNormalizedSplittingPreparationSet S K δ ε r k)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ splittingStart z.2 δ r) (hzb : z.2 ≤ b) (hε : ε ∈ Ioo (0 : ℝ) 1)
    {c : ℝ} (hc : 0 < c) (t₀ : ℝ) (ht₀ : t₀ ∈ J.carrier) :
    parabolicSpacetimeEquiv c hc t₀ z ∈
      scaleNormalizedSplittingPreparationSet (parabolicSolution S t₀ c hc ht₀)
        (rescaledKernel (Module.finrank ℝ E) K c t₀) δ ε (Real.sqrt c * r) k := by
  obtain ⟨hs, hw, hstatic⟩ := hz
  refine ⟨hs.rescaled hK ha hzb hc t₀ ht₀, ?_, ?_⟩
  · intro hh
    exact hw ((isWeaklySplit_rescaled_iff S.base.metric K z.2 z.1
      ((k : ℤ) + 1) hc t₀ hε hs.radius_pos).mp hh)
  · rintro ⟨ht, hh⟩
    exact hstatic ⟨(isScaleNormalizedAlmostStatic_rescaled_iff S K z.2 ε r z.1 hc t₀ ht₀).mp ht,
      (isWeaklySplit_rescaled_iff S.base.metric K z.2 z.1
        ((k : ℤ) - 1) hc t₀ hε hs.radius_pos).mp hh⟩

end RicciFlow.Bamler.Structure

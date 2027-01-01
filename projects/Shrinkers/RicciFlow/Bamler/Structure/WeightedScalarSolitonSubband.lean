/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedHeatSoliton

/-! # Weighted scalar-soliton error on a closed subinterval -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual weighted centered bracket error has a time integral bounded
by the interval length times the uniform scalar modulus. The interval may
be any closed subinterval of the inner selfsimilarity band. -/
theorem IsAlmostSelfsimilar.weighted_scalar_error_on_subband
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b s d T δ ε r α Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    let F := fun t => ∫ x,
      |perelmanDifferentialBracket (S.family.metric t) (T - t)
        (kernelPotential S.family.metric K t T p) x -
          pointedNashEntropy S.family.metric K (T - r ^ 2) T p| *
            Real.exp (α * kernelPotential S.family.metric K t T p x)
              ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc s d) ∧ (∫ t in s..d, F t) ≤
      (d - s) * weightedScalarSolitonError (Module.finrank ℝ E) Y δ := by
  dsimp only
  have hh := h.weighted_scalar_error_integrable_and_le hS hK hg ha hTb
    hflow hcarrier hε hsmall hα hanchor
  have hi := hh.1.mono_set hband
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
  calc
    _ ≤ ∫ _t in Icc s d, weightedScalarSolitonError (Module.finrank ℝ E) Y δ := by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact h.integral_exp_abs_bracket_sub_le hS hK hg ha hTb hflow hcarrier
        hε hsmall hα hanchor (hband ht)
    _ = _ := by rw [setIntegral_const, Real.volume_real_Icc_of_le hsd, smul_eq_mul]

end RicciFlow.Bamler.Structure

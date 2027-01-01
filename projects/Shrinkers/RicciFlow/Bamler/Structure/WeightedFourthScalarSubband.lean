/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedScalarTraceSoliton

/-! # The fourth scalar soliton identity on a closed subinterval

This is the integrand in Bamler III `eq_alm_ss_identity_4`, used at the
good time in `Cl_nabzizj_geq_la2`. It is not the fifth, bracket identity.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual fourth weighted scalar defect is integrable on every
closed subband, with the same scale-normalized small modulus as on the
whole band. All scales and singleton subbands are included. -/
theorem IsAlmostSelfsimilar.weighted_fourth_scalar_error_on_subband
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
      |-(T - t) * (normGradSqFun (S.family.metric t)
        (kernelPotential S.family.metric K t T p) x + metricScalarAt (S.family.metric t) x) +
        kernelPotential S.family.metric K t T p x -
          pointedNashEntropy S.family.metric K (T - r ^ 2) T p| *
        Real.exp (α * kernelPotential S.family.metric K t T p x)
          ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc s d) ∧ r⁻¹ ^ 2 * (∫ t in s..d, F t) ≤
      weightedScalarTraceSolitonError (Module.finrank ℝ E) Y ε δ := by
  dsimp only
  let F := fun t => ∫ x,
    |-(T - t) * (normGradSqFun (S.family.metric t)
      (kernelPotential S.family.metric K t T p) x + metricScalarAt (S.family.metric t) x) +
      kernelPotential S.family.metric K t T p x -
        pointedNashEntropy S.family.metric K (T - r ^ 2) T p| *
      Real.exp (α * kernelPotential S.family.metric K t T p x)
        ∂conjugateKernelMeasure S.family.metric K T p t
  have hh := h.weighted_scalar_trace_error_integrable_and_le hS hK hg ha hTb hflow hcarrier
    hε hsmall hα hanchor 2
  have he : F = (fun t => ∫ x,
      |perelmanDifferentialBracket (S.family.metric t) (T - t)
        (kernelPotential S.family.metric K t T p) x -
          pointedNashEntropy S.family.metric K (T - r ^ 2) T p -
            2 * kernelSolitonTrace S.family.metric K t T p x| *
        Real.exp (α * kernelPotential S.family.metric K t T p x)
          ∂conjugateKernelMeasure S.family.metric K T p t) := by
    funext t
    apply integral_congr_ae
    filter_upwards with x
    congr 2
    unfold perelmanDifferentialBracket kernelSolitonTrace
    ring
  change IntegrableOn F (Icc s d) ∧ _
  dsimp only at hh
  rw [← he] at hh
  refine ⟨hh.1.mono_set hband, ?_⟩
  have hm := setIntegral_mono_set hh.1
    (Filter.Eventually.of_forall (fun t => integral_nonneg (fun x =>
      mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)))
    (Filter.Eventually.of_forall hband)
  have hb := mul_le_mul_of_nonneg_left hm (sq_nonneg r⁻¹)
  rw [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
  have htwo : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
  exact hb.trans (by simpa only [weightedScalarTraceSolitonError, htwo] using hh.2)

end RicciFlow.Bamler.Structure

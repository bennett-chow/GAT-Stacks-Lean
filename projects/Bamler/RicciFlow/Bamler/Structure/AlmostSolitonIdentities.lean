/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedScalarTraceSoliton

/-! # All five weighted almost-soliton identities on one target band -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- One threshold for all five weighted almost-soliton estimates. It
depends only on dimension, the entropy bound, and the target tolerance. -/
def almostSolitonIdentitiesThreshold (n : ℕ) (Y ε : ℝ) : ℝ :=
  min (weightedTensorSolitonThreshold n Y ε)
    (min (weightedHeatSolitonThreshold n Y ε)
      (min (weightedScalarSolitonThreshold n Y ε) (weightedScalarTraceSolitonThreshold n Y ε)))

theorem almostSolitonIdentitiesThreshold_pos (n : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < almostSolitonIdentitiesThreshold n Y ε :=
  lt_min (weightedTensorSolitonThreshold_pos n Y hε)
    (lt_min (weightedHeatSolitonThreshold_pos n Y hε)
      (lt_min (weightedScalarSolitonThreshold_pos n Y hε)
        (weightedScalarTraceSolitonThreshold_pos n Y hε)))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- `Prop_almost_soliton_identities`, with all five exact source
integrands, one positive threshold, and the actual original Nash anchor.
The current domain is compact connected positive-dimensional boundaryless
flows and `0<ε<1`. No intermediate analytic estimates are hypotheses. -/
theorem IsAlmostSelfsimilar.almost_soliton_identities
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r α Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostSolitonIdentitiesThreshold (Module.finrank ℝ E) Y ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) :
    let f := fun t => kernelPotential S.family.metric K t T p
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let band := Icc (splittingStart T ε r) (splittingEnd T ε r)
    (∫ t in band, ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x *
      Real.exp (α * f t x) ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |(T - t) * (-normGradSqFun (S.family.metric t) (f t) x +
        laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (f t) x) +
          f t x - (Module.finrank ℝ E : ℝ) / 2 - W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |deriv (fun s => (T - s) * f s x) t -
        sliceLaplacian S.family.metric t (fun y => (T - t) * f t y) x +
          (Module.finrank ℝ E : ℝ) / 2 + W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |-(T - t) * (normGradSqFun (S.family.metric t) (f t) x +
        metricScalarAt (S.family.metric t) x) + f t x - W| * Real.exp (α * f t x)
          ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    ∀ t ∈ band, (∫ x,
      |(T - t) * (2 * laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (f t) x -
        normGradSqFun (S.family.metric t) (f t) x + metricScalarAt (S.family.metric t) x) +
          f t x - (Module.finrank ℝ E : ℝ) - W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε := by
  have hten := hsmall.trans (min_le_left _ _)
  have hrest := hsmall.trans (min_le_right _ _)
  have hheat := hrest.trans (min_le_left _ _)
  have hrest' := hrest.trans (min_le_right _ _)
  have hscalar := hrest'.trans (min_le_left _ _)
  have htrace := hrest'.trans (min_le_right _ _)
  have h24 := h.integral_exp_scalar_soliton_errors_le_of_le_threshold hS hK hg ha hTb
    hflow hcarrier hε htrace hα hanchor
  refine ⟨h.integral_exp_tensor_error_le_of_le_threshold hS hK hg ha hTb hflow hcarrier
    hε hten hα hanchor, h24.1,
    h.integral_exp_scaled_potential_heat_error_le_of_le_threshold hS hK hg ha hTb hflow hcarrier
      hε hheat hα hanchor, h24.2, ?_⟩
  intro t ht
  exact h.integral_exp_abs_bracket_sub_le_of_le_threshold hS hK hg ha hTb hflow hcarrier
    hε hscalar hα hanchor ht

end RicciFlow.Bamler.Structure

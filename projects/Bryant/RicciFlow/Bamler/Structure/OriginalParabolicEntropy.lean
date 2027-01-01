/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalTransportEntropy
import RicciFlow.Bamler.MetricFlow.OriginalKernelTransport

/-! # An original Nash budget from an actual original P-star neighborhood

A positive waiting-time margin and the original Nash anchor give one budget
for every smaller positive age. Original points, metric, kernel and times remain
unchanged; the past buffer is independent of the spatial P-star radius.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Bamler.Structure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The original P-star distance supplies the finite transport input for the waiting-time budget. -/
theorem pointedNashEntropy_ge_of_original_parabolicNeighborhood
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hJ : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    (T t : J.carrier) (A Tm δ : ℝ≥0) (hδ : 0 < δ)
    {a τ₀ ρ Y : ℝ} (hslab : Icc a (T : ℝ) ⊆ J.carrier)
    (hwait : a ≤ T - Tm - 2 * δ) (hτ : (δ : ℝ) ≤ τ₀) (hpast : a ≤ T - τ₀)
    (hρ : 0 < ρ) (hsmall : ρ ^ 2 ≤ δ) (p q : M)
    (hmem : (⟨t, q⟩ : (metricFlowOfRicciFlowOn hJ hf hK).SpaceTime) ∈
      (metricFlowOfRicciFlowOn hJ hf hK).parabolicNeighborhood ⟨T, p⟩ A Tm 0
        (hslab ⟨by linarith only [hwait, δ.coe_nonneg], sub_le_self _ Tm.coe_nonneg⟩))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - τ₀) T p) :
    -waitingTransportNashBudget (Module.finrank ℝ E) Y (A / NNReal.sqrt δ) (Tm / δ) ≤
      pointedNashEntropy S.base.metric K (t - ρ ^ 2) t q := by
  let F := metricFlowOfRicciFlowOn hJ hf hK
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have haT : a < T := by linarith only [hwait, hd, Tm.coe_nonneg]
  let r : J.carrier :=
    ⟨T - Tm, hslab ⟨by linarith only [hwait, δ.coe_nonneg], sub_le_self _ Tm.coe_nonneg⟩⟩
  obtain ⟨hrt, htT, hw⟩ := hmem
  have htT' : (t : ℝ) ≤ T := by simpa using htT
  have har : a ≤ r := by dsimp [r]; linarith only [hwait, hd]
  have hrT : r ≤ T := sub_le_self _ Tm.coe_nonneg
  have he := metricFlowOfRicciFlowOn_kernel_wassersteinOne_eq hJ hf hK haT hslab
    r T t har hrT hrt le_rfl htT' p q
  change wassersteinOnePrimal (F.kernelProbability r T hrT p)
    (F.kernelProbability r t hrt q) < (A : ℝ≥0∞) at hw
  rw [he] at hw
  have hwreal := (ENNReal.toReal_lt_toReal (ne_top_of_lt hw) ENNReal.coe_ne_top).mpr hw
  simp only [ENNReal.coe_toReal] at hwreal
  have hsqrt : Real.sqrt (δ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hbudget : ((A / NNReal.sqrt δ : ℝ≥0) : ℝ) * Real.sqrt δ = A := by
    simp only [NNReal.coe_div, Real.coe_sqrt]
    exact div_mul_cancel₀ _ hsqrt
  have htime : (T : ℝ) - r ≤ ((Tm / δ : ℝ≥0) : ℝ) * δ := by
    simp only [NNReal.coe_div, div_mul_cancel₀ _ hd.ne']
    dsimp only [r]
    exact le_of_eq (sub_sub_cancel _ _)
  exact pointedNashEntropy_ge_of_transport_and_waiting_time_on_interval
    (A / NNReal.sqrt δ) (Tm / δ) S hJ hregular hf hK hslab hd hwait hrT
    hτ hpast ⟨hrt, htT'⟩ htime hρ hsmall (NeZero.pos _) p q
    (by rw [hbudget]; exact hwreal.le) hN
end RicciFlow.Bamler.Structure

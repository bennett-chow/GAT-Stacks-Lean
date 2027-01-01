/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceLargeBudget
import RicciFlow.Bamler.Structure.SplittingMixedTimeTransport

/-! # The large test budget under the literal source transport premises -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

/-- The source-time threshold also places T-10 inside the physical slab.
The common-time theorem is invoked with transport bound 2D. -/
def potentialDifferenceSourceLargeBudgetThreshold (n : ℕ) (Y D θ L : ℝ) : ℝ :=
  min (1 / 10) (potentialDifferenceHessianThreshold n Y (2 * D) 1 θ L 1)

theorem potentialDifferenceSourceLargeBudgetThreshold_pos (n : ℕ) (Y D L : ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    0 < potentialDifferenceSourceLargeBudgetThreshold n Y D θ L :=
  lt_min (by norm_num)
    (potentialDifferenceHessianThreshold_spec n Y (2 * D) L (by norm_num) hθ (by norm_num)).1

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Both literal mixed-time hypotheses from `Prop_almost_split_Rk`,
including its index-zero case, produce the actual large test budget.
The earlier reference measure remains at T-10, measured with g_(T-1). -/
theorem IsAlmostSelfsimilar.kernelPotentialDifference_large_budget_of_source_transport
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ Y D θ L : ℝ} {p q : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p) (hsecond : IsAlmostSelfsimilar S K U δ 1 q)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b)
    (hθ : 0 < θ) (hlength : θ ≤ L) (horder : T ≤ U)
    (hsmall : δ ≤ potentialDifferenceSourceLargeBudgetThreshold (Module.finrank ℝ E) Y D θ L)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hsep : |T - U| ≤ 1) :
    let hav : a ≤ T - 10 := by
      have hδ10 : δ ≤ 1 / 10 := hsmall.trans (min_le_left _ _)
      have hinv := inv_anti₀ h.epsilon_pos hδ10
      norm_num at hinv
      have hh : a ≤ T - δ⁻¹ := by simpa only [splittingStart, one_pow, mul_one] using ha
      linarith only [hh, hinv]
    let haw : a ≤ T - 1 := hav.trans (by linarith)
    let hwT : T - 1 ≤ T := by linarith
    let hvT : T - 10 ≤ T := by linarith
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw hwT hTb p)
      (conjugateKernelProbability S.base.metric K hK hav hvT hTb p)).toReal ≤ D →
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw (hwT.trans horder) hUb q)
      (conjugateKernelProbability S.base.metric K hK hav hvT hTb p)).toReal ≤ D →
    let g := S.base.metric
    let u := kernelPotentialDifference g K T U 1 p q
    (∫ t in (T - L)..(T - θ), ∫ x,
      (T - t)⁻¹ ^ 5 * u t x ^ 8 + (T - t)⁻¹ * (normGradSqFun (g t) (u t) x) ^ 2 +
        deriv (fun z => u z x) t ^ 2 ∂conjugateKernelMeasure g K T p t) ≤
          potentialDifferenceLargeBudgetBound (Module.finrank ℝ E) Y (2 * D) 1 θ L := by
  dsimp only
  intro hD0 hD1
  have hδ10 : δ ≤ 1 / 10 := hsmall.trans (min_le_left _ _)
  have hinv := inv_anti₀ h.epsilon_pos hδ10
  norm_num at hinv
  have ha' : a ≤ T - δ⁻¹ := by simpa only [splittingStart, one_pow, mul_one] using ha
  have hav : a ≤ T - 10 := by linarith only [ha', hinv]
  have haw : a ≤ T - 1 := hav.trans (by linarith)
  have hwT : T - 1 ≤ T := by linarith
  have hW := kernel_common_time_wasserstein_le_of_mixed_time_bounds hK haw hav hwT
    (by linarith : T - 10 ≤ T) (hwT.trans horder) hTb hUb p q hD0 hD1
  have hW' : (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw hwT hTb p)
      (conjugateKernelProbability S.base.metric K hK haw (hwT.trans horder) hUb q)).toReal ≤
        2 * D := by linarith only [hW]
  have hs : δ ≤ potentialDifferenceHessianThreshold
      (Module.finrank ℝ E) Y (2 * D) 1 θ L 1 := hsmall.trans (min_le_right _ _)
  exact h.kernelPotentialDifference_large_budget_on_long_band hsecond hS hK hg hflow hcarrier
    ha hTb hUb (by norm_num) hθ hlength horder hs hanchor hanchorU
    (by simpa only [inv_one] using hsep) (by simpa only [inv_one] using
      (show T - 1 ∈ Icc (T - 1) T from ⟨le_rfl, hwT⟩)) hW'

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialSeparationCommonTime
import RicciFlow.Bamler.Structure.SplittingMixedTimeTransport

/-! # Selecting the actual time in the potential-separation argument

This is the contradiction branch of Bamler III `Cl_nabzizj_geq_la2`.
The original geometric data and a small base-band gradient energy produce
a time where the two scalar errors and the gradient error are jointly small.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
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

/-- If the original test-function difference has small base-band energy,
there is one time where the actual fourth scalar defects and scaled-potential
gradient error have small combined integral. The coefficient for transferring
restricted measures is fixed in advance. No good time, error integrability
or approximate constant is an input. -/
theorem IsAlmostSelfsimilar.exists_separation_time_of_small_base_energy
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U V δ Y D ρ : ℝ} {p q z : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p)
    (hU : IsAlmostSelfsimilar S K U δ 1 q) (hV : IsAlmostSelfsimilar S K V δ 1 z)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b) (hVb : V ≤ b)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hTU : T ≤ U) (hTV : T ≤ V)
    (hsmall : δ ≤ potentialSeparationSelfsimilarThreshold (Module.finrank ℝ E) Y D ρ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hanchorV : -Y ≤ pointedNashEntropy S.base.metric K (V - 1) V z)
    (hgapU : U - T ≤ potentialSeparationPoleGap (Module.finrank ℝ E) * ρ)
    (hgapV : V - T ≤ potentialSeparationPoleGap (Module.finrank ℝ E) * ρ) :
    let hav : a ≤ T - 10 := by
      have hδ10 : δ ≤ 1 / 10 := ((hsmall.trans (min_le_left _ _)).trans
        (min_le_right _ _)).trans (min_le_left _ _)
      have hinv := inv_anti₀ h.epsilon_pos hδ10
      norm_num at hinv
      have hh : a ≤ T - δ⁻¹ := by
        simpa only [splittingStart, one_pow, mul_one] using ha
      linarith only [hh, hinv]
    let haw : a ≤ T - 1 := hav.trans (by linarith)
    let hwT : T - 1 ≤ T := by linarith
    let hvT : T - 10 ≤ T := by linarith
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw hwT hTb p)
      (conjugateKernelProbability S.base.metric K hK hav hvT hTb p)).toReal ≤ D →
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw (hwT.trans hTU) hUb q)
      (conjugateKernelProbability S.base.metric K hK hav hvT hTb p)).toReal ≤ D →
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw (hwT.trans hTV) hVb z)
      (conjugateKernelProbability S.base.metric K hK hav hvT hTb p)).toReal ≤ D →
    let g := S.base.metric
    let ui := kernelPotentialDifference g K T U 1 p q
    let uj := kernelPotentialDifference g K T V 1 p z
    (∫ t in (T - 2)..(T - 1), ∫ x,
      normGradSqFun (g t) (fun y => ui t y - uj t y) x
        ∂conjugateKernelMeasure g K T p t) < ρ →
    let Z := 2 * ((Module.finrank ℝ E : ℝ) + 1 + Real.log 8)
    let C := Real.exp Z * splittingWeightedComparisonBound (Module.finrank ℝ E) Y D ρ (-1) 0
    let Qi := fun t => ∫ x,
      |-(U - t) * (normGradSqFun (g t) (kernelPotential g K t U q) x +
        metricScalarAt (g t) x) + kernelPotential g K t U q x -
          pointedNashEntropy g K (U - 1) U q| ∂conjugateKernelMeasure g K U q t
    let Qj := fun t => ∫ x,
      |-(V - t) * (normGradSqFun (g t) (kernelPotential g K t V z) x +
        metricScalarAt (g t) x) + kernelPotential g K t V z x -
          pointedNashEntropy g K (V - 1) V z| ∂conjugateKernelMeasure g K V z t
    let G := fun c t => ∫ x,
      |normGradSqFun (g t) (fun y => (U - t) * kernelPotential g K t U q y -
        (V - t) * kernelPotential g K t V z y) x - c|
          ∂conjugateKernelMeasure g K T p t
    ∃ c : ℝ, c ≤ 2 * ρ ∧ ∃ t ∈ Icc (T - 3 * ρ / 2) (T - ρ),
      Qi t + C * Qj t + (C / ρ) * G c t ≤ 1 / 8 := by
  dsimp only
  intro hD0 hDU hDV henergy
  let n := Module.finrank ℝ E
  have hcommon : δ ≤ potentialSeparationCommonThreshold n Y (2 * D) 1 ρ :=
    hsmall.trans (potentialSeparationSelfsimilarThreshold_le_common n Y D ρ)
  have hδ10 : δ ≤ 1 / 10 := ((hsmall.trans (min_le_left _ _)).trans
    (min_le_right _ _)).trans (min_le_left _ _)
  have hinv := inv_anti₀ h.epsilon_pos hδ10
  norm_num at hinv
  have hh : a ≤ T - δ⁻¹ := by simpa only [splittingStart, one_pow, mul_one] using ha
  have hav : a ≤ T - 10 * (1 : ℝ) ^ 2 := by norm_num; linarith only [hh, hinv]
  have hDU' := splitting_common_time_wasserstein_le_of_source_bounds hK hav hTU hTb hUb p q
    (by simpa only [one_pow, mul_one] using hD0)
    (by simpa only [one_pow, mul_one] using hDU)
  have hDV' := splitting_common_time_wasserstein_le_of_source_bounds hK hav hTV hTb hVb p z
    (by simpa only [one_pow, mul_one] using hD0)
    (by simpa only [one_pow, mul_one] using hDV)
  have hout := h.exists_separation_time_of_small_energy_of_common_transport
    hU hV hS hK hg hflow hcarrier ha hTb hUb hVb
    (by norm_num : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 1) hρ hTU hTV hcommon
    hanchor hanchorU hanchorV hgapU hgapV
    (show T - 1 ∈ Icc (T - (1 : ℝ)⁻¹) T by norm_num)
    (by simpa only [one_pow, mul_one] using hDU')
    (by simpa only [one_pow, mul_one] using hDV') henergy
  simpa only [show 2 * D / 2 = D by ring] using hout

end RicciFlow.Bamler.Structure

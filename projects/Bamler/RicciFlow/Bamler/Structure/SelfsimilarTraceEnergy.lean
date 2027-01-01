/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarBounds
import RicciFlow.Bamler.Entropy.PointedScalarSolitonRegularity

/-! # The scalar trace second moment from the original tensor defect

The trace estimate supplies a direct Cauchy--Schwarz route for Bamler III
`eq_intint_bounds_3`. No entropy lower bound or improved energy is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual normalized soliton trace has a small integrated square on
the target band, directly from the original almost-selfsimilar tensor budget. -/
theorem IsAlmostSelfsimilar.trace_sq_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hδε : δ ≤ ε) (hε₁ : ε < 1) :
    let F := fun t => ∫ x, kernelSolitonTrace S.family.metric K t T p x ^ 2
      ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r), F t) ≤
        (Module.finrank ℝ E : ℝ) * (ε⁻¹ * r ^ 2) * δ := by
  let band := Icc (splittingStart T ε r) (splittingEnd T ε r)
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let B₂ := fun t x => kernelSolitonTrace S.family.metric K t T p x ^ 2
  let D := fun t x => (T - t) * kernelSolitonDefectSq S.family.metric K t T p x
  let F := fun t => ∫ x, B₂ t x ∂ν t
  let G := fun t => ∫ x, D t x ∂ν t
  let C := (Module.finrank ℝ E : ℝ) * (ε⁻¹ * r ^ 2)
  have hε : 0 < ε := h.epsilon_pos.trans_le hδε
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have has := ha.trans hstart
  obtain ⟨hord, hdT⟩ := splitting_time_order (T := T) hε hε₁ h.radius_pos
  have htime : band ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hcarrier : band ⊆ J.carrier :=
    (Icc_subset_Icc hstart hdT.le).trans h.time_domain
  have hBc : ContinuousOn (Function.uncurry B₂) (band ×ˢ univ) :=
    (kernelSolitonTrace_contMDiffOn_closed_band hK hg has hdT hTb p).continuousOn.pow 2
  have hDc : ContinuousOn (Function.uncurry D) (band ×ˢ univ) :=
    (continuousOn_const.sub continuousOn_fst).mul
      (kernelSolitonDefectSq_continuousOn S hS hK hg has hord hdT hTb hcarrier p)
  have hFc : ContinuousOn F band := hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hord.trans hdT)) hTb p htime B₂ hBc
  have hGc : ContinuousOn G band := hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hord.trans hdT)) hTb p htime D hDc
  have hp (t : ℝ) (ht : t ∈ band) : F t ≤ C * G t := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hBi : Integrable (B₂ t) (ν t) :=
      (continuousOn_univ.mp (hBc.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hDi : Integrable (D t) (ν t) :=
      (continuousOn_univ.mp (hDc.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hτ : T - t ≤ ε⁻¹ * r ^ 2 := by
      have hh := ht.1
      dsimp only [splittingStart] at hh
      linarith only [hh]
    have hτ0 : 0 ≤ T - t := sub_nonneg.mpr (htime ht).2
    have hpoint (x : M) : B₂ t x ≤ C * D t x := by
      have hb := kernelSolitonTrace_sq_le hK (htime ht).1 (ht.2.trans_lt hdT) hTb p x
      have hn : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
      have hh := mul_le_mul_of_nonneg_right hτ
        (mul_nonneg hn (mul_nonneg hτ0
          (kernelSolitonDefectSq_nonneg S.family.metric K t T p x)))
      apply hb.trans
      dsimp only [C, D]
      nlinarith only [hh]
    have hh := integral_mono hBi (hDi.const_mul C) hpoint
    simpa only [integral_const_mul] using hh
  have hFi := hFc.integrableOn_Icc (μ := volume)
  have hGi := hGc.integrableOn_Icc (μ := volume)
  have hm : (∫ t in band, F t) ≤ C * ∫ t in band, G t := by
    have hh := integral_mono_ae hFi (hGi.const_mul C) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hp t ht)
    simpa only [integral_const_mul] using hh
  refine ⟨hFi, hm.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (h.integral_tensor_defect_le hS hK hg ha hTb hδε hε₁)
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg r)))

/-- The same small trace-square budget holds on every closed subinterval,
including coincident endpoints, with the original selfsimilarity parameter. -/
theorem IsAlmostSelfsimilar.trace_sq_integrable_and_le_on
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r s d : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hδε : δ ≤ ε) (hε₁ : ε < 1) (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    let F := fun t => ∫ x, kernelSolitonTrace S.family.metric K t T p x ^ 2
      ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ (Module.finrank ℝ E : ℝ) * (ε⁻¹ * r ^ 2) * δ := by
  obtain ⟨hi, hb⟩ := h.trace_sq_integrable_and_le hS hK hg ha hTb hδε hε₁
  refine ⟨hi.mono_set hband, ?_⟩
  rw [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
  apply le_trans _ hb
  exact setIntegral_mono_set hi
    (Eventually.of_forall (fun t => integral_nonneg (fun x => sq_nonneg _)))
    (Eventually.of_forall hband)

end RicciFlow.Bamler.Structure

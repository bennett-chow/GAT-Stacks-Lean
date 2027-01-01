/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularity
import RicciFlow.Bamler.Structure.ScaleNormalizedStaticScaling
import RicciFlow.Bamler.Structure.StrongSplittingScaling
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelScaling
import RicciFlow.Bamler.Entropy.ParabolicScaling
import RicciFlow.Geometry.Compactness.Pointed.ParabolicSource
import RicciFlow.Bamler.Regularity.CurvatureRadius

/-! # The original splitting regularity assumption on normalized static data -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- Rescale to unit radius to apply the original literal working assumption to normalized
static data. The tolerance is uniform in all original geometry and both signed alternatives. -/
theorem CanonicalSplittingRegularity.exists_scaleNormalized_curvature_scale
    {n Δ : ℕ} (h : CanonicalSplittingRegularity.{u} n Δ) (Y : ℝ) :
    ∃ ε : ℝ, ε ∈ Ioo (0 : ℝ) 1 ∧
    ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space M] [CompactSpace M]
      (D : RealTimeInterval)
      (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D),
      OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
      RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
      ∀ K : KernelFunction M, IsEvolvingHeatKernelOn S.base.metric D.carrier K →
      ∀ (p : M) (T r : ℝ), 0 < r →
        Icc (splittingStart T ε r) T ⊆ D.carrier →
        -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
        (IsStronglySplit S.base.metric K T ε r p ((n : ℤ) + 3 - Δ) ∨
          (IsScaleNormalizedAlmostStatic S K T ε r p ∧
            IsStronglySplit S.base.metric K T ε r p ((n : ℤ) + 1 - Δ))) →
        ENNReal.ofReal (ε * r) ≤ curvatureRadius S p T := by
  obtain ⟨ε, hε, hreg⟩ := h Y
  refine ⟨ε, hε, ?_⟩
  intro M _ _ _ _ _ D S hi hregular hf K hK p T r hr hwindow hN hgood
  let a := splittingStart T ε r
  have haT : a < T := sub_lt_self T (mul_pos (inv_pos.mpr hε.1) (sq_pos_of_pos hr))
  have hT : T ∈ D.carrier := hwindow ⟨haT.le, le_rfl⟩
  let c : ℝ := r⁻¹ ^ 2
  have hc : 0 < c := pow_pos (inv_pos.mpr hr) 2
  have hscale : Real.sqrt c * r = 1 := by
    dsimp only [c]
    rw [Real.sqrt_sq (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hcR : c * r ^ 2 = 1 := by
    dsimp only [c]
    field_simp [hr.ne']
  let S' := parabolicSolution S T c hc hT
  let K' := rescaledKernel (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) K c T
  have hi' := parabolicInterval_ordConnected hi T c hc hT
  have hregular' := parabolicInterval_interior_subset_regular hregular T c hc hT
  have hf' : RicciFlow.Geometry.Flow.IsRicciFlowOn S'.base.metric
      (parabolicInterval D T c hT).carrier := hf.parabolic c hc T
  have hK' : IsEvolvingHeatKernelOn S'.base.metric
      (parabolicInterval D T c hT).carrier K' :=
    hK.parabolic_rescale hf.metric_local_extension c hc T
  have hstart : splittingStart 0 ε 1 = c * (splittingStart T ε r - T) := by
    simpa only [sub_self, mul_zero, hscale] using splittingStart_rescaled hc T T ε r
  have hwindow' : Icc (splittingStart 0 ε 1) 0 ⊆
      (parabolicInterval D T c hT).carrier := by
    intro t ht
    change T + t / c ∈ D.carrier
    apply hwindow
    have hl : c * (splittingStart T ε r - T) ≤ t := by
      simpa only [hstart] using ht.1
    have hl' := div_le_div_of_nonneg_right hl hc.le
    have hu' := div_le_div_of_nonneg_right ht.2 hc.le
    rw [mul_div_cancel_left₀ _ hc.ne'] at hl'
    rw [zero_div] at hu'
    constructor <;> linarith only [hl', hu']
  have har : a ≤ T - r ^ 2 := by
    have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε.1).mpr hε.2.le
    exact sub_le_sub_left (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hinv (sq_nonneg r)) T
  have htime : -1 = c * (T - r ^ 2 - T) := by
    rw [← hcR]
    ring
  have hN' : -Y ≤ pointedNashEntropy S'.base.metric K' (0 - 1 ^ 2) 0 p := by
    change -Y ≤ pointedNashEntropy (rescaledMetricFamily S.base.metric c hc T) K'
      (0 - 1 ^ 2) 0 p
    rw [one_pow, zero_sub, htime]
    have he := pointedNashEntropy_rescaled (hK a T haT hwindow) har
      (sub_lt_self T (sq_pos_of_pos hr)) le_rfl hc T p
    simp only [sub_self, mul_zero] at he
    rw [he]
    exact hN
  have hgood' : IsStronglySplit S'.base.metric K' 0 ε 1 p ((n : ℤ) + 3 - Δ) ∨
      (IsAlmostStatic S' K' 0 ε 1 p ∧
        IsStronglySplit S'.base.metric K' 0 ε 1 p ((n : ℤ) + 1 - Δ)) := by
    rcases hgood with hs | ⟨hs, hsplit⟩
    · apply Or.inl
      change IsStronglySplit (rescaledMetricFamily S.base.metric c hc T) K'
        0 ε 1 p ((n : ℤ) + 3 - Δ)
      simpa only [sub_self, mul_zero, hscale] using hs.rescaled hc T hε hr
    · have hstatic : IsScaleNormalizedAlmostStatic S' K' 0 ε 1 p := by
        simpa only [sub_self, mul_zero, hscale] using hs.rescaled hc T hT
      refine Or.inr ⟨(isScaleNormalizedAlmostStatic_one_iff S' K' 0 ε p).mp hstatic, ?_⟩
      change IsStronglySplit (rescaledMetricFamily S.base.metric c hc T) K'
        0 ε 1 p ((n : ℤ) + 1 - Δ)
      simpa only [sub_self, mul_zero, hscale] using hsplit.rescaled hc T hε hr
  have hb := hreg M (parabolicInterval D T c hT) S' hi' hregular' hf' K' hK'
    p 0 1 (by norm_num) hwindow' hN' hgood'
  change ENNReal.ofReal (ε * 1) ≤
    curvatureRadius (parabolicSolution S T c hc hT) p 0 at hb
  rw [curvatureRadius_parabolicSolution, parabolicTime_zero, mul_one] at hb
  have hfac : ENNReal.ofReal r * ENNReal.ofReal (Real.sqrt c) = 1 := by
    rw [← ENNReal.ofReal_mul hr.le, mul_comm r, hscale]
    simp
  have hm := mul_le_mul_right hb (ENNReal.ofReal r)
  rw [← mul_assoc, hfac, one_mul] at hm
  simpa only [← ENNReal.ofReal_mul hr.le, mul_comm r ε] using hm

end RicciFlow.Bamler.Structure

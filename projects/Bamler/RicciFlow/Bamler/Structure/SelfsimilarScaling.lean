/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarTensorScaling
import RicciFlow.Bamler.Structure.SelfsimilarScalarScaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic

/-! # Parabolic transport of actual almost selfsimilarity -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- All fields of the source's selfsimilarity predicate transport to
the canonical parabolic solution and literal rescaled density. Only the
original kernel and physical band are assumed, without an extra Ricci
equation, rescaled-kernel law or metric-family regularity hypothesis. -/
theorem IsAlmostSelfsimilar.rescaled
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T ε r : ℝ} {p : M} (h : IsAlmostSelfsimilar S K T ε r p)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    {c : ℝ} (hc : 0 < c) (t₀ : ℝ) (ht₀ : t₀ ∈ J.carrier) :
    IsAlmostSelfsimilar (parabolicSolution S t₀ c hc ht₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (T - t₀)) ε (Real.sqrt c * r) p := by
  have hε : ε ∈ Ioo (0 : ℝ) 1 := ⟨h.epsilon_pos, h.epsilon_lt_one⟩
  have hband {t : ℝ}
      (ht : t ∈ Icc (splittingStart (c * (T - t₀)) ε (Real.sqrt c * r))
        (splittingEnd (c * (T - t₀)) ε (Real.sqrt c * r))) :
      t₀ + t / c ∈ Icc (splittingStart T ε r) (splittingEnd T ε r) :=
    (Set.ext_iff.mp (preimage_splitting_band_rescaled hc t₀ T ε r) t).mpr ht
  have he (t : ℝ) : c * (t₀ + t / c - t₀) = t := by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
  have har : a ≤ T - r ^ 2 := by
    have hi := (one_le_inv₀ h.epsilon_pos).mpr h.epsilon_lt_one.le
    have hh := mul_le_mul_of_nonneg_right hi (sq_nonneg r)
    dsimp only [splittingStart] at ha
    linarith only [ha, hh]
  refine ⟨h.epsilon_pos, h.epsilon_lt_one,
    mul_pos (Real.sqrt_pos.mpr hc) h.radius_pos, ?_, ?_, ?_, ?_⟩
  · intro t ht
    change t₀ + t / c ∈ J.carrier
    apply h.time_domain
    have hl : c * (splittingStart T ε r - t₀) ≤ t := by
      simpa only [splittingStart_rescaled hc] using ht.1
    have hu := ht.2
    have hl' := div_le_div_of_nonneg_right hl hc.le
    have hu' := div_le_div_of_nonneg_right hu hc.le
    rw [mul_div_cancel_left₀ _ hc.ne'] at hl' hu'
    constructor <;> linarith only [hl', hu']
  · change selfsimilarTensorError (rescaledMetricFamily S.base.metric c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (T - t₀)) ε (Real.sqrt c * r) p ≤ _
    rw [selfsimilarTensorError_rescaled hK ha hTb hε h.radius_pos hc t₀ p]
    exact h.tensor_error
  · intro t ht
    have hat := hband ht
    have hh := selfsimilarScalarError_rescaled hK (ha.trans hat.1)
      (hat.2.trans_lt (splitting_time_order hε.1 hε.2 h.radius_pos).2)
      hTb h.radius_pos har hc t₀ p
    rw [he] at hh
    change selfsimilarScalarError (rescaledMetricFamily S.base.metric c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (T - t₀)) (Real.sqrt c * r) p t ≤ _
    rw [hh]
    exact h.scalar_error _ hat
  · intro t ht x
    have hh := mul_le_mul_of_nonneg_left (h.scalar_lower _ (hband ht) x)
      (inv_nonneg.mpr hc.le)
    change -ε * (Real.sqrt c * r)⁻¹ ^ 2 ≤
      metricScalarAt (scaleMetric c hc (S.base.metric (t₀ + t / c))) x
    rw [metricScalarAt_scaleMetric]
    have hfactor : (Real.sqrt c * r)⁻¹ ^ 2 = c⁻¹ * r⁻¹ ^ 2 := by
      rw [mul_inv_rev, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hc.le]
      ring
    rw [hfactor]
    calc
      -ε * (c⁻¹ * r⁻¹ ^ 2) = c⁻¹ * (-ε * r⁻¹ ^ 2) := by ring
      _ ≤ _ := hh

end RicciFlow.Bamler.Structure

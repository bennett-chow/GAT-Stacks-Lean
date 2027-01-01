/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Theorems.Normalized
import RicciFlow.Pseudolocality.Theorems.Scaling
import RicciFlow.Geometry.Flow.RicciFlow.ParabolicScaling

/-!
# Equivalence between unit-radius and full pseudolocality statements

The constants are unchanged. Positive metric rescaling transports the actual
source flow, source isoperimetry and scalar bound, and then transports the
curvature estimate back. These equivalences do not prove either premise.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry RicciFlow.Geometry.Flow
open scoped Manifold ContDiff
universe u
namespace RicciFlow.Pseudolocality

private theorem normalization_radius {r : ℝ} (hr : 0 < r) :
    Real.sqrt (r⁻¹ ^ 2) * r = 1 := by
  rw [Real.sqrt_sq (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']

private theorem normalization_domain {r ε : ℝ} (hr : 0 < r) :
    Icc 0 (ε ^ 2) ⊆ (fun s => 0 + s / (r⁻¹ ^ 2)) ⁻¹' Icc 0 ((ε * r) ^ 2) := by
  intro t ht
  have hc : 0 < r⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hr)
  have heq : (ε * r) ^ 2 * (r⁻¹ ^ 2) = ε ^ 2 := by field_simp
  exact ⟨by simpa only [zero_add] using div_nonneg ht.1 hc.le,
    by simpa only [zero_add] using (div_le_iff₀ hc).mpr (by simpa only [heq] using ht.2)⟩

section Estimate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Transport the actual normalized moving-ball estimate back to arbitrary radius. -/
theorem estimatePlus_of_normalized_scaling {g : ℝ → SmoothRiemannianMetric I M}
    {p : M} {r ε e a : ℝ} (hr : 0 < r) (he : 0 < e)
    (h : EstimatePlus (fun s => scaleMetric (r⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hr))
      (g (0 + s / (r⁻¹ ^ 2)))) p 1 ε e a) : EstimatePlus g p r ε e a := by
  intro t ht x hx
  let c := r⁻¹ ^ 2
  have hc : 0 < c := sq_pos_of_pos (inv_pos.mpr hr)
  have htime : 0 + (c * t) / c = t := by simp [hc.ne']
  have hsq : c * (ε * r) ^ 2 = ε ^ 2 := by dsimp [c]; field_simp
  have ht' : c * t ∈ Ioc 0 (ε ^ 2) :=
    ⟨mul_pos hc ht.1, (mul_le_mul_of_nonneg_left ht.2 hc.le).trans_eq hsq⟩
  have hrad : Real.sqrt c * (e * r) = e := by
    have hbase := normalization_radius hr
    dsimp only [c]
    nlinarith
  have hball := riemannianBallOf_scaleMetric c hc (g t) p (e * r)
  rw [hrad] at hball
  have hx' : x ∈ riemannianBallOf
      (scaleMetric c hc (g (0 + (c * t) / c))) p e := by rwa [htime, hball]
  have hb := h (c * t) (by simpa only [mul_one] using ht') x
    (by simpa only [mul_one] using hx')
  simp only [mul_one] at hb
  change curvatureNorm (scaleMetric c hc (g (0 + (c * t) / c))) x ≤
    a / (c * t) + 1 / e ^ 2 at hb
  rw [htime] at hb
  have hnorm : curvatureNorm (scaleMetric c hc (g t)) x = c⁻¹ * curvatureNorm (g t) x :=
    RicciFlow.Geometry.Curvature.rmNorm_scaleMetric (g t) c hc x
  rw [hnorm] at hb
  have hscaled := mul_le_mul_of_nonneg_left hb hc.le
  have hleft : c * (c⁻¹ * curvatureNorm (g t) x) = curvatureNorm (g t) x := by field_simp
  have hright : c * (a / (c * t) + 1 / e ^ 2) = a / t + 1 / (e * r) ^ 2 := by
    dsimp [c]
    field_simp
  rwa [hleft, hright] at hscaled
end Estimate

/-- The complete P+ theorem is equivalent to its unit initial-radius version,
with exactly the same universal constants and source hypotheses. Neither is proved here. -/
theorem completePseudolocalityPlus_iff_normalized {n : ℕ} {a : ℝ} :
    CompletePseudolocalityPlus.{u} n a ↔ NormalizedCompletePseudolocalityPlus.{u} n a := by
  constructor
  · rintro ⟨δ, e, hδ, hδ1, he, he1, h⟩
    refine ⟨δ, e, hδ, hδ1, he, he1, ?_⟩
    intro M _ _ _ _ _ _ g p ε hε hεe hg hcomplete hbound hi
    exact h M g p 1 ε zero_lt_one hε hεe (by simpa only [mul_one] using hg)
      (by simpa only [mul_one] using hcomplete) (by simpa only [mul_one] using hbound) hi
  · rintro ⟨δ, e, hδ, hδ1, he, he1, h⟩
    refine ⟨δ, e, hδ, hδ1, he, he1, ?_⟩
    intro M _ _ _ _ _ _ g p r ε hr hε hεe hg hcomplete hbound hi
    let c := r⁻¹ ^ 2
    have hc : 0 < c := sq_pos_of_pos (inv_pos.mpr hr)
    let ĝ := fun s => scaleMetric c hc (g (0 + s / c))
    have hdom := normalization_domain (ε := ε) hr
    have hg' : IsRicciFlowOn ĝ (Icc 0 (ε ^ 2)) := (hg.parabolic c hc 0).mono hdom
    have hcomplete' : ∀ t ∈ Icc 0 (ε ^ 2), RiemannianMetricComplete (ĝ t) :=
      fun t ht => (hcomplete _ (hdom ht)).scaleMetric c hc
    obtain ⟨C, hC, hCb⟩ := hbound.parabolic c hc 0
    have hbound' : UniformCurvatureBound ĝ (Icc 0 (ε ^ 2)) :=
      ⟨C, hC, fun t ht x => hCb t (hdom ht) x⟩
    have hi' : InitialGeometry (ĝ 0) p 1 δ := by
      simpa only [ĝ, zero_div, zero_add, c, normalization_radius hr] using
        hi.scaleMetric hr c hc
    exact estimatePlus_of_normalized_scaling hr he
      (h M ĝ p ε hε hεe hg' hcomplete' hbound' hi')

/-- The closed P+ theorem is equivalent to its unit initial-radius version,
without adding completeness or curvature-boundedness hypotheses to the source. -/
theorem closedPseudolocalityPlus_iff_normalized {n : ℕ} {a : ℝ} :
    ClosedPseudolocalityPlus.{u} n a ↔ NormalizedClosedPseudolocalityPlus.{u} n a := by
  constructor
  · rintro ⟨δ, e, hδ, hδ1, he, he1, h⟩
    refine ⟨δ, e, hδ, hδ1, he, he1, ?_⟩
    intro M _ _ _ _ _ _ g p ε hε hεe hg hi
    exact h M g p 1 ε zero_lt_one hε hεe (by simpa only [mul_one] using hg) hi
  · rintro ⟨δ, e, hδ, hδ1, he, he1, h⟩
    refine ⟨δ, e, hδ, hδ1, he, he1, ?_⟩
    intro M _ _ _ _ _ _ g p r ε hr hε hεe hg hi
    let c := r⁻¹ ^ 2
    have hc : 0 < c := sq_pos_of_pos (inv_pos.mpr hr)
    let ĝ := fun s => scaleMetric c hc (g (0 + s / c))
    have hg' : IsRicciFlowOn ĝ (Icc 0 (ε ^ 2)) :=
      (hg.parabolic c hc 0).mono (normalization_domain hr)
    have hi' : InitialGeometry (ĝ 0) p 1 δ := by
      simpa only [ĝ, zero_div, zero_add, c, normalization_radius hr] using
        hi.scaleMetric hr c hc
    exact estimatePlus_of_normalized_scaling hr he (h M ĝ p ε hε hεe hg' hi')

end RicciFlow.Pseudolocality

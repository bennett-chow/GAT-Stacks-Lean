/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.VariableScaleHeat
import RicciFlow.VolumeDichotomy.CanonicalCylinder

/-! # The two-sided scalar-scale curvature radius in Appendix A -/

noncomputable section
open Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On every canonical slice, one fixed positive k gives an admissible
two-sided cylinder of radius k/√S about each pole in the transported exterior
region. Its forward end stays strictly before extinction. -/
theorem zero_avr_scalar_scale_cylinders
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ m A σ k : ℝ, 0 < m ∧ 0 < A ∧ 0 < σ ∧ 0 < k ∧ (∀ y, m ≤ metricScalarAt g y) ∧
      ∀ (t : ℝ) (x : M), t < 1 →
      A ≤ f (canonicalReferencePoint hn t x) →
      metricScalarAt g (canonicalReferencePoint hn t x) ≤ σ * f (canonicalReferencePoint hn t x) →
      let R := k / Real.sqrt (scalarCanonicalScalar hn t x)
      0 < scalarCanonicalScalar hn t x ∧ R^2 ≤ (1-t)/4 ∧
        AdmissibleCurvatureCylinderAt hn t x R := by
  obtain ⟨m, hm, hlower⟩ :=
    scalar_lower_bound_of_zero_avr_at_center hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨ε, hε, hε1, hregular⟩ := hreg
  have hesq : ε^2 ≤ ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε1.le)]
  obtain ⟨A, σ, hA, hσ, hcyl⟩ := admissibleCurvatureCylinder_at_scalar_radius hn hdim κ
    hcompare hε hε1 hregular hm hlower hε hesq
  let k := min (ε^2/2) (Real.sqrt m/2)
  have hk : 0 < k := lt_min (by positivity) (by positivity)
  have hkε : k < ε*ε := by
    have h := min_le_left (ε^2/2) (Real.sqrt m/2)
    dsimp only [k]
    nlinarith [sq_pos_of_pos hε]
  have hkm : k^2 ≤ m/4 := by
    have h := sq_le_sq' (show -(Real.sqrt m/2) ≤ k by linarith [Real.sqrt_nonneg m])
      (min_le_right (ε^2/2) (Real.sqrt m/2))
    nlinarith [Real.sq_sqrt hm.le]
  refine ⟨m, A, σ, k, hm, hA, hσ, hk, hlower, ?_⟩
  intro t x ht hAx hratio
  let z := canonicalReferencePoint hn t x
  have hSz : 0 < metricScalarAt g z := hm.trans_le (hlower z)
  have hroot := Real.sqrt_pos.2 hSz
  have hc := hcyl z hAx hratio (k / Real.sqrt (metricScalarAt g z)) (div_pos hk hroot) (by
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right hkε hroot)
  have hscale := scalarCanonicalScalar_reference hn ht x
  have htpos : 0 < 1-t := by linarith
  have hSt : 0 < scalarCanonicalScalar hn t x := by
    rw [hscale]
    exact mul_pos (inv_pos.mpr htpos) hSz
  refine ⟨hSt, ?_, admissible_scalar_radius_at_of_reference hn ht hc⟩
  rw [div_pow, Real.sq_sqrt hSt.le]
  apply (div_le_iff₀ hSt).2
  have hscaled : (1-t) * scalarCanonicalScalar hn t x = metricScalarAt g z := by
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul]
  nlinarith [hlower z]

end RicciFlow.VolumeDichotomy

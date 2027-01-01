/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CalibratedEndpoint
import DifferentialGeometry.Geometry.Metric.SmoothMapLipschitz

/-! # Assembly of the Gaussian calibrated weight from the scalar and signed bands -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The Gaussian scalar-band remainder and the tail error have a common exponent η = p/4. -/
theorem calibration_error_envelope {T p ε ρ A B D : ℝ} (hT : 1 ≤ T)
    (hp1 : p < 1) (hε : ε ≤ 1 / 4) (hρ : 0 ≤ ρ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    (1 - ρ) * (A * T ^ (1 - p / 4)) + (B + D * (T ^ (1 / 2 + ε) + T ^ ε)) ≤
      (A + B + 2 * D) * T ^ (1 - p / 4) := by
  have h₁ := Real.rpow_le_rpow_of_exponent_le hT (show 1 / 2 + ε ≤ 1 - p / 4 by linarith)
  have h₂ := Real.rpow_le_rpow_of_exponent_le hT (show ε ≤ 1 - p / 4 by linarith)
  have h₃ : 1 ≤ T ^ (1 - p / 4) := Real.one_le_rpow hT (by linarith)
  have hpow := (zero_le_one.trans h₃)
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hD
  have h₅ := mul_le_mul_of_nonneg_left h₃ hB
  have h₆ := mul_le_mul_of_nonneg_right (show 1 - ρ ≤ 1 by linarith) (mul_nonneg hA hpow)
  linarith

/-- The signed correction preserves the global weight bounds. The new lower bound is
strictly positive even where the correction vanishes. -/
theorem weightBounds_signed_combination {X : Type*} {S W V : X → ℝ} {p c C ρ K : ℝ}
    (hW : WeightBounds S W p c C) (hS : ∀ x, 0 ≤ S x) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hK : 0 ≤ K) (hV : ∀ x, 0 ≤ V x ∧ V x ≤ K) :
    WeightBounds S (fun x => (1 - ρ) * W x + V x) p ((1 - ρ) * c) (C + K) := by
  refine ⟨hW.p_pos, hW.p_lt_one, mul_pos (sub_pos.mpr hρ1) hW.c_pos,
    add_pos_of_pos_of_nonneg hW.C_pos hK, ?_, ?_⟩
  · intro x
    linarith [(hV x).1, mul_le_mul_of_nonneg_left (hW.lower x) (sub_nonneg.mpr hρ1.le)]
  · intro x
    have hz := Real.rpow_nonneg (hS x) (1 - p)
    have hu := mul_le_mul_of_nonneg_right (show 1 - ρ ≤ 1 by linarith)
      (hW.c_pos.le.trans (hW.lower x))
    nlinarith [hW.upper x, (hV x).2, mul_nonneg hK hz]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Smooth scalar functions are locally Lipschitz for the distance of this metric. -/
theorem riemannianLocallyLipschitz_of_contMDiff {W : M → ℝ} (hW : ContMDiff I 𝓘(ℝ) 1 W) :
    RiemannianLocallyLipschitz g W := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : IsContinuousRiemannianBundle ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _) :=
    ⟨(flatModelMetric ℝ).inner, (flatModelMetric ℝ).contMDiff.continuous, fun _ _ _ => rfl⟩
  intro x
  obtain ⟨K, U, hU, hlip⟩ := hW.locallyLipschitz x
  exact ⟨K, U, hU, fun _ hy _ hz => hlip hy hz⟩

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
theorem RiemannianLocallyLipschitz.add {A B : M → ℝ}
    (hA : RiemannianLocallyLipschitz g A) (hB : RiemannianLocallyLipschitz g B) :
    RiemannianLocallyLipschitz g (fun x => A x + B x) := by
  intro x
  obtain ⟨K, U, hU, ha⟩ := hA x
  obtain ⟨L, V, hV, hb⟩ := hB x
  refine ⟨K + L, U ∩ V, inter_mem hU hV, ?_⟩
  intro y hy z hz
  calc
    _ ≤ edist (A y) (A z) + edist (B y) (B z) := edist_add_add_le _ _ _ _
    _ ≤ _ := (add_le_add (ha y hy.1 z hz.1) (hb y hy.2 z hz.2)).trans_eq
      (by rw [← add_mul, ENNReal.coe_add])

/-- The two integrated stages with their common error envelope produce the same
time-independent F in the size, regularity and transpose estimates of (maincal). -/
theorem signedWeightStatement_of_weighted_stages {W V : M → ℝ}
    (hW : ContMDiff I 𝓘(ℝ) 1 W) (hV : RiemannianLocallyLipschitz g V)
    {p c C K : ℝ} (hw : WeightBounds (metricScalarAt g) W p c C)
    (hS : ∀ x, 0 ≤ metricScalarAt g x) (hK : 0 ≤ K) (hv : ∀ x, 0 ≤ V x ∧ V x ≤ K)
    {B : ℝ → M → ℝ} {ρ T₀ A η : ℝ}
    (stages : WeightedStages (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g)
      (f : M → ℝ) (metricScalarAt g) W V B ρ T₀ A η) :
    SignedWeightStatement g f := by
  have hs : ContMDiff I 𝓘(ℝ) 1 (fun x => (1 - ρ) * W x) := contMDiff_const.mul hW
  have hF := weightBounds_signed_combination hw hS stages.rho_pos.le
    (by linarith [stages.rho_lt_half]) hK hv
  refine ⟨_, (riemannianLocallyLipschitz_of_contMDiff hs).add hV, p, η, (1 - ρ) * c,
    max (C + K) A, T₀, ?_, stages.eta_pos, stages.eta_lt_one, stages.threshold, ?_⟩
  · refine { hF with C_pos := hF.C_pos.trans_le (le_max_left _ _), upper := ?_ }
    intro x
    exact (hF.upper x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith [Real.rpow_nonneg (hS x) (1 - p)]))
  · intro T ht
    exact (assemble_weighted_stages _ _ _ _ _ _ _ _ _ _ stages ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (by linarith [stages.threshold]) _))

end RicciFlow.VolumeDichotomy

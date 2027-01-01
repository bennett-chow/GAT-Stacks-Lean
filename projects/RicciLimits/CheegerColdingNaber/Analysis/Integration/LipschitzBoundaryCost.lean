/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Integration.IntegratedAeGluingEnergy
import CheegerColdingNaber.Geometry.Manifold.LocalCutoffCorrection
import CheegerColdingNaber.Analysis.Integration.WeightedIntegralGluing

/-! The actual energy of a cutoff repair with explicit boundary-layer cost. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A finite-volume domain admits the explicit cutoff boundary-repair bound:
Lipschitz target energy plus bounded old energy on the transition region plus the square
uniform mismatch times the cutoff energy bound. -/
theorem lipschitz_cutoff_mix_energy_le_boundary_cost
    (g : SmoothRiemannianMetric I M) {f h χ : M → ℝ} {U K : Set M}
    (hU : IsOpen U) (hK : MeasurableSet K)
    (hvol : riemannianVolumeMeasure I M g U ≠ ⊤)
    {Kf : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (Kf : ℝ≥0∞) * riemannianEDistOf g x y)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχ01 : ∀ x ∈ U, χ x ∈ Icc 0 1)
    (hχK : EqOn χ (fun _ => 1) K)
    (hEf : IntegrableOn (normGradSqFun g f) U (riemannianVolumeMeasure I M g))
    (hEh : IntegrableOn (normGradSqFun g h) U (riemannianVolumeMeasure I M g))
    {ε δ L C : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hhL : ∀ x ∈ U, normGradSqFun g h x ≤ L)
    (hχC : ∀ x ∈ U, normGradSqFun g χ x ≤ C)
    (hclose : ∀ x ∈ U, |f x - h x| ≤ δ) :
    IntegrableOn (normGradSqFun g (fun y => h y + χ y * (f y - h y)))
      U (riemannianVolumeMeasure I M g) ∧
    (∫ x in U, normGradSqFun g (fun y => h y + χ y * (f y - h y)) x
      ∂riemannianVolumeMeasure I M g) ≤
      (1 + ε) * ((∫ x in U, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) +
        L * (riemannianVolumeMeasure I M g).real (U \ K)) +
      (1 + ε⁻¹) * (δ ^ 2 * C) * (riemannianVolumeMeasure I M g).real U := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hvol
  have hw := integral_convex_energy_le_outside_mass (μ := μ.restrict U)
    hK hEf hEh hχ.continuous.aestronglyMeasurable
    (Eventually.of_forall (normGradSqFun_nonneg g f))
    (Eventually.of_forall (normGradSqFun_nonneg g h))
    (by filter_upwards [ae_restrict_mem (μ := μ) hU.measurableSet] with x hx
        exact hχ01 x hx)
    (Eventually.of_forall fun x hx => hχK hx) hL
    (by filter_upwards [ae_restrict_mem (μ := μ) hU.measurableSet] with x hx
        exact hhL x hx)
  have hm : (μ.restrict U).real Kᶜ = μ.real (U \ K) := by
    rw [measureReal_def, Measure.restrict_apply hK.compl]
    rw [inter_comm, ← sdiff_eq]
    rfl
  rw [hm] at hw
  have hcost : IntegrableOn (fun x => (f x - h x) ^ 2 * normGradSqFun g χ x) U μ := by
    have hfc := Analysis.Sobolev.IntrinsicLp.intrinsic_lip_cont g hf
    have hc : ContinuousOn (fun x => (f x - h x) ^ 2 * normGradSqFun g χ x) U :=
      ((hfc.continuousOn.sub hh.continuousOn).pow 2).mul
        (normGradSqFun_contMDiff g hχ).continuous.continuousOn
    apply (integrable_const (δ ^ 2 * C)).mono_nonneg
      (hc.aestronglyMeasurable hU.measurableSet)
    · exact Eventually.of_forall fun x =>
        mul_nonneg (sq_nonneg _) (normGradSqFun_nonneg g χ x)
    · filter_upwards [ae_restrict_mem (μ := μ) hU.measurableSet] with x hx
      have hs : (f x - h x) ^ 2 ≤ δ ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hδ).mpr (hclose x hx)
      exact mul_le_mul hs (hχC x hx) (normGradSqFun_nonneg g χ x) (sq_nonneg δ)
  have hc : (∫ x in U, (f x - h x) ^ 2 * normGradSqFun g χ x ∂μ) ≤
      (δ ^ 2 * C) * μ.real U := by
    have H := integral_mono_ae hcost (integrable_const (δ ^ 2 * C)) (by
      filter_upwards [ae_restrict_mem (μ := μ) hU.measurableSet] with x hx
      have hs : (f x - h x) ^ 2 ≤ δ ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hδ).mpr (hclose x hx)
      exact mul_le_mul hs (hχC x hx) (normGradSqFun_nonneg g χ x) (sq_nonneg δ))
    simpa only [integral_const, measureReal_def, Measure.restrict_apply_univ,
      smul_eq_mul, mul_comm] using H
  have hbase := integral_normGradSq_cutoff_mix_le_ae g hU
    (ae_restrict_of_ae (Analysis.Sobolev.Chart.ae_mdiff_of_lip g hf)) hh hχ.contMDiffOn
    hχ01 hEf hEh hcost hε
  refine ⟨hbase.1, ?_⟩
  exact hbase.2.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 1 + ε))
    (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1 + ε⁻¹))).trans_eq (by ring))
end DifferentialGeometry

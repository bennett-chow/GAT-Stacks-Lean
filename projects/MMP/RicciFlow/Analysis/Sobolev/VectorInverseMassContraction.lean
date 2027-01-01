/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1Multiplier
import RicciFlow.Analysis.Sobolev.CompactTensorL2Contraction
import RicciFlow.Analysis.Sobolev.VectorH1MetricTransport
import RicciFlow.Analysis.Parabolic.MovingMass.PhysicalCoefficientField

/-! # Completed inverse-mass contraction -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.TensorMetric
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The physical contraction is exactly the reference contraction times inverse density. -/
def vectorInverseMassContractionContract
    (q h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C)
    (X Γ : compactlySupportedSmoothTangentSections (I := I) (M := M)) : Prop :=
  let Lq := (compact_tensor_l2_contraction q 1 0 (compactTangentTensorEquiv q X)).2.choose
  let Lh := (compact_tensor_l2_contraction h 1 0 (compactTangentTensorEquiv h Γ)).2.choose
  ∀ a : TensorL2 1 0 q,
    (Lh (vectorL2MetricEquiv q h hb a) =ᵐ[riemannianVolumeMeasure I M h]
      fun x => riemannianVolumeDensity h q x * Lq a x) ∧
    (Lh (vectorL2MetricEquiv q h hb a) =ᵐ[riemannianVolumeMeasure I M q]
      fun x => riemannianVolumeDensity h q x * Lq a x)

open private scalarLpMul mul_memLp from RicciFlow.Analysis.Sobolev.ScalarH1Multiplier
open private metric_volume_le from RicciFlow.Analysis.Sobolev.VectorH1MetricTransport

omit [I.Boundaryless] in
private lemma contraction_core (g : SmoothRiemannianMetric I M)
    (X U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    (compact_tensor_l2_contraction g 1 0 (compactTangentTensorEquiv g X)).2.choose
      (compactTangentTensorEquiv g U : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        fun x => g.inner x (X.val x) (U.val x) := by
  filter_upwards [(compact_tensor_l2_contraction g 1 0
    (compactTangentTensorEquiv g X)).2.choose_spec.1.1 (compactTangentTensorEquiv g U)]
    with x hx
  exact hx.trans (tensorInnerPointwise_interiorProduct_zero g x (X.val x) (U.val x))

omit [I.Boundaryless] in
/-- Actual inverse-mass contraction equals the density-normalized reference contraction. -/
theorem vector_inverse_mass_contraction
    (q h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C)
    (X Γ : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hΓ : ∀ x, Γ.val x = Pro.MovingMass.vecCoefficient h q x (X.val x)) :
    vectorInverseMassContractionContract q h hb X Γ := by
  unfold vectorInverseMassContractionContract
  intro Lq Lh a
  let ρ := riemannianVolumeDensity h q
  let B := Real.sqrt (C ^ Module.finrank ℝ E)
  have hρ : ContMDiff I 𝓘(ℝ) ∞ ρ := riemannianVolumeDensity_contMDiff h q
  have hρB (x : M) : |ρ x| ≤ B := by
    rw [abs_of_pos (riemannianVolumeDensity_pos h q x)]
    exact riemannianVolumeDensity_le_of_inner_le h q (lt_of_lt_of_le zero_lt_one hb.1) x
      (fun v => ((metricUniformEquivalentOn_symm hb).2 x (mem_univ x) v).2)
  let W := scalarLpMul q ρ hρ B hρB
  let T := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := (2 : ℝ≥0∞))
    ENNReal.ofReal_ne_top (metric_volume_le hb)
  have hW (f : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
      T (W f) =ᵐ[riemannianVolumeMeasure I M h] fun x => ρ x * f x := by
    have hw : W f =ᵐ[riemannianVolumeMeasure I M q] fun x => ρ x * f x :=
      (mul_memLp q ρ hρ B hρB (Lp.memLp f)).coeFn_toLp
    have hwh := (Measure.absolutelyContinuous_of_le_smul (metric_volume_le hb)).ae_eq hw
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
      (metric_volume_le hb) (W f)).trans hwh
  have he : Lh (vectorL2MetricEquiv q h hb a) = T (W (Lq a)) := by
    refine (denseRange_compactTangentTensorL2 q).induction_on a
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro U
    rw [vectorL2MetricEquiv_tangent]
    apply Lp.ext
    have hq := (Measure.absolutelyContinuous_of_le_smul (metric_volume_le hb)).ae_eq
      (contraction_core q X U)
    filter_upwards [contraction_core h Γ U, hW (Lq (compactTangentTensorEquiv q U)), hq]
      with x hx hw hqx
    rw [hx, hw, hqx, hΓ x]
    exact Pro.MovingMass.vecCoefficient_pair h q x (X.val x) (U.val x)
  have hh := hW (Lq a)
  rw [← he] at hh
  refine ⟨hh, ?_⟩
  exact (Measure.absolutelyContinuous_of_le_smul
    (metric_volume_le (metricUniformEquivalentOn_symm hb))).ae_eq hh

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end

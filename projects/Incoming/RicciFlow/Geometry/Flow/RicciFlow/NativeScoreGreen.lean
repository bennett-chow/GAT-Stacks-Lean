/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowDivergence

/-! # Green pairing for the coordinate score -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
local notation "Met" => SmoothRiemannianMetric II M
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)

open ComplexManifold

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Pair the physical weighted divergence with a finite energy
coordinate using the existing cutoff sequence of this same row. -/
def nativeScoreGreenContract (g : Met) : Prop :=
  let μ := riemannianVolumeMeasure II M g
  ∀ (ρ : Sc) (k : Lp ℝ 2 μ), (∀ x, 0 < ρ x) → ⇑ρ =ᵐ[μ] k → hasRowCutoffs g ρ →
    let ν := nativeRowMeasure μ k
    IsProbabilityMeasure ν →
    ∀ (V : Vec) (f : Sc), (∀ x, g.inner x (V x) (V x) ≤ 1) →
      let d := nativeRowDiv g ρ V
      let G := fun x => g.inner x (V x) (gradFun g f x)
      Integrable (fun x => d x ^ 2) ν → Integrable (fun x => f x ^ 2) ν →
      Integrable (normGradSqFun g f) ν →
      Integrable (fun x => f x * d x) ν ∧ Integrable G ν ∧
      (∫ x, f x * d x ∂ν) = -(∫ x, G x ∂ν)

open private row_flux_zero from RicciFlow.Geometry.Flow.RicciFlow.NativeFluxIntegration
open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

/-- Apply the existing vanishing flux theorem to fV. Both weighted
products are integrable before the cutoff is removed. -/
theorem native_score_green (g : Met) : nativeScoreGreenContract g := by
  unfold nativeScoreGreenContract
  intro μ ρ k hp he hc ν hν V f hu d G hd hf hg
  let W := smoothSmul ρ ρ.contMDiff V
  let X := smoothSmul f f.contMDiff V
  have hw := fisher_reweight μ k he hp
  have hd' : ContMDiff II 𝓘(ℝ, ℝ) ∞ d :=
    (ρ.contMDiff.inv₀ fun x => (hp x).ne').mul (divergence_g_contMDiff g W)
  have hfd : Integrable (fun x => f x * d x) ν := by
    refine (hf.add hd).mono'
      (f.contMDiff.continuous.mul hd'.continuous).aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, Pi.add_apply]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (f x + d x)], by nlinarith [sq_nonneg (f x - d x)]⟩
  have hG : Integrable G ν := by
    refine ((integrable_const (μ := ν) (1 : ℝ)).add hg).mono'
      (contMDiff_g_inner_of_smooth_sections g V (gradG g f)).continuous.aestronglyMeasurable ?_
    filter_upwards [] with x
    have hh : G x ^ 2 ≤ normGradSqFun g f x :=
      (g.metric_inner_cauchy_schwarz_sq x _ _).trans
        (mul_le_of_le_one_left (normGradSqFun_nonneg g f x) (hu x))
    rw [Real.norm_eq_abs, Pi.add_apply]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (G x + 1)], by nlinarith [sq_nonneg (G x - 1)]⟩
  have hX : Integrable (fun x => g.inner x (X x) (X x)) ν := by
    refine hf.mono' (contMDiff_g_inner_of_smooth_sections g X X).continuous.aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (metric_inner_self_nonneg g x _)]
    change g.inner x (f x • V x) (f x • V x) ≤ _
    simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc, ← sq]
    exact mul_le_of_le_one_right (sq_nonneg _) (hu x)
  have hid : divergenceG g (smoothSmul ρ ρ.contMDiff X) =
      fun x => ρ x * (f x * d x + G x) := by
    have hswap : smoothSmul ρ ρ.contMDiff X = smoothSmul f f.contMDiff W := by
      apply ContMDiffSection.ext
      intro x
      exact smul_comm (ρ x) (f x) (V x)
    rw [hswap]
    funext x
    rw [divergence_g_smoothSmul, tangentSectionAction_eq_inner_grad_g g f W x]
    have hρ : ρ x * d x = divergenceG g W x := mul_inv_cancel_left₀ (hp x).ne' _
    change f x * divergenceG g W x +
      g.inner x (ρ x • V x) (gradFun g f x) = _
    rw [← hρ, map_smul, smul_apply, smul_eq_mul]
    unfold G
    ring
  have ht := hw (fun x => f x * d x + G x)
  have hz : Integrable (divergenceG g (smoothSmul ρ ρ.contMDiff X)) μ := by
    rw [hid]
    exact ht.1.mp (hfd.add hG)
  refine ⟨hfd, hG, eq_neg_of_add_eq_zero_left ?_⟩
  rw [← integral_add hfd hG, ht.2, ← hid]
  exact row_flux_zero g ρ X hp hc ((hw _).1.mp hX) hz

end DifferentialGeometry.PDE.RicciFlow
end

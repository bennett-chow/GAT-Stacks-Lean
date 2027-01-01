/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalPairingClock

/-! # Variational Fisher bound before any Fisher finiteness -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

/-- The linear term uses the ordinary gradient of the smooth density.
There is no division by the density, even at the boundary of the core. -/
def nativeFisherTestBound (g : SmoothRiemannianMetric I M) (ρ : Sc) (U : Set M)
    (B : ℝ) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  ∀ w : Sc, HasCompactSupport w → tsupport (⇑w) ⊆ U →
    let p := fun x => g.inner x (gradFun g ρ x) (gradFun g w x)
    let d := fun x => ρ x * normGradSqFun g w x
    Integrable p μ ∧ Integrable d μ ∧ 2 * (∫ x, p x ∂μ) - (∫ x, d x ∂μ) ≤ B

/-- The lag L is positive. The initial entropy expression is the only
inequality required and is tested with L times the desired test. -/
def nativeFisherVariationContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  ∀ (ρ : Sc) (U : Set M) (L m R : ℝ), 0 < L →
    (∀ v : Sc, HasCompactSupport v → tsupport (⇑v) ⊆ U →
      0 ≤ (∫ x, ρ x * normGradSqFun g v x ∂μ) +
        2 * L * (∫ x, ρ x * ΔG g v x ∂μ) - L ^ 2 * R + m / 2 * L) →
    nativeFisherTestBound g ρ U (m / (2 * L) - R)

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair

private lemma variation_algebra {p d L m R : ℝ} (hL : 0 < L)
    (h : 0 ≤ L ^ 2 * d + 2 * L * (L * -p) - L ^ 2 * R + m / 2 * L) :
    2 * p - d ≤ m / (2 * L) - R := by
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hL
  linarith only [h]

private lemma variation_green (g : SmoothRiemannianMetric I M) (ρ w : Sc)
    (hw : HasCompactSupport w) :
    let μ := riemannianVolumeMeasure I M g
    let p := fun x => g.inner x (gradFun g ρ x) (gradFun g w x)
    let d := fun x => ρ x * normGradSqFun g w x
    Integrable p μ ∧ Integrable d μ ∧
      (∫ x, ρ x * ΔG g w x ∂μ) = -(∫ x, p x ∂μ) := by
  intro μ p d
  have hi : Integrable p μ := (compact_scalar_green g (gradG g ρ) w hw).1
  refine ⟨hi, ?_, ?_⟩
  · have hs : HasCompactSupport (normGradSqFun g w) := by
      apply HasCompactSupport.of_support_subset_isCompact (hw : IsCompact (tsupport w))
      intro x hx
      apply support_gradFun_subset g w
      intro hz
      change gradFun g w x = 0 at hz
      exact hx (by rw [normGradSqFun_def, hz]; exact (g.inner x 0).map_zero)
    exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (ρ.contMDiff.continuous.mul (normGradSqFun_contMDiff g w.contMDiff).continuous) hs.mul_left
  apply neg_injective
  rw [neg_neg]
  refine Eq.trans (integral_tangentSectionAction_eq_neg_integral_smul_divergence
    g ρ.contMDiff (gradG g w) (hasCompactSupport_grad_g g w hw)).symm ?_
  apply integral_congr_ae
  filter_upwards [] with x
  exact (tangentSectionAction_eq_inner_grad_g g ρ (gradG g w) x).trans
    (g.symm x (gradFun g w x) (gradFun g ρ x))

/-- Apply the initial inequality after scaling the smooth test.
Only the test has to be compactly supported in the open core. -/
theorem native_fisher_variation (g : SmoothRiemannianMetric I M) :
    nativeFisherVariationContract g := by
  unfold nativeFisherVariationContract
  intro μ ρ U L m R hL hv
  unfold nativeFisherTestBound
  intro μ' w hw hu p d
  obtain ⟨hp, hd, he⟩ := variation_green g ρ w hw
  have hs : tsupport (⇑(L • w : Sc)) ⊆ tsupport (⇑w) := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    apply subset_tsupport w
    intro hz
    change L * w x ≠ 0 at hx
    exact hx (by rw [hz, mul_zero])
  have hc : HasCompactSupport (⇑(L • w : Sc)) :=
    IsCompact.of_isClosed_subset hw (isClosed_tsupport _) hs
  have h := hv _ hc (hs.trans hu)
  have hq : (fun x => ρ x * normGradSqFun g (L • w : Sc) x) = fun x => L ^ 2 * d x := by
    funext x
    have hs' : gradFun g ⇑(L • w : Sc) x = L • gradFun g w x :=
      Geometry.Operator.gradFun_const_smul g L (w.contMDiff.mdifferentiable (by simp) x)
    unfold d
    rw [normGradSqFun_def, hs', normGradSqFun_def]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have ht : (fun x => ρ x * ΔG g (L • w : Sc) x) =
      fun x => L * (ρ x * ΔG g w x) := by
    funext x
    rw [laplace_scale, mul_left_comm]
  rw [hq, ht, integral_const_mul, integral_const_mul, he] at h
  exact ⟨hp, hd, variation_algebra hL h⟩

end DifferentialGeometry.PDE.RicciFlow
end

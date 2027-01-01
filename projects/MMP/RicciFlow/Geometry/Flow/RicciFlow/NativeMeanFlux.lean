/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDyadicMoment
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyGradient

/-! # Weighted flux of a spatial test on a coherent row -/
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

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

local notation "Met" => SmoothRiemannianMetric I M
local notation "Vec" => Cₛ^∞⟮I; E, (fun p : M => TangentSpace I p)⟯

/-- Test the two signs of the entropy gradient square. The scale
is held fixed while the density and metric vary on a window. -/
def nativeMeanFluxContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  ∀ (k : Lp ℝ 2 μ) (ρ v : Sc) (q R : ℝ), 0 < q →
    ⇑ρ =ᵐ[μ] k → (∀ x, 0 < ρ x) → hasRowCutoffs g ρ →
    let ν := nativeRowMeasure μ k
    let E := normGradSqFun g v
    let F := normGradSqFun g (fun y => Real.log (ρ y))
    Integrable E ν → Integrable F ν → Integrable (ΔG g v) ν →
    q * (∫ x, F x ∂ν) ≤ R →
      Real.sqrt q * |∫ x, -ΔG g v x ∂ν| ≤ (∫ x, E x ∂ν) + R

private lemma flux_abs {D E F R q : ℝ} (hq : 0 < q) (he : 0 ≤ E) (hf : 0 ≤ F)
    (hr : q * F ≤ R) (hp : 0 ≤ E + 2 * Real.sqrt q * D + Real.sqrt q ^ 2 * F)
    (hm : 0 ≤ E + 2 * -Real.sqrt q * D + (-Real.sqrt q) ^ 2 * F) :
    Real.sqrt q * |-D| ≤ E + R := by
  rw [Real.sq_sqrt hq.le] at hp
  rw [neg_sq, Real.sq_sqrt hq.le] at hm
  rw [abs_neg]
  have h := mul_nonneg hq.le hf
  rcases le_total 0 D with hd | hd
  · rw [abs_of_nonneg hd]
    linarith only [he, h, hr, hm]
  rw [abs_of_nonpos hd]
  linarith only [he, h, hr, hp]

/-- Retain both signs of the cross term with the same physical
density and the same compact exhaustion. -/
theorem native_mean_flux (g : SmoothRiemannianMetric I M) : nativeMeanFluxContract g := by
  unfold nativeMeanFluxContract
  intro μ k ρ v q R hq he hp hc ν D₁ F hi hf hd hr
  have hsq (r : ℝ) : 0 ≤ (∫ x, D₁ x ∂ν) + 2 * r * (∫ x, ΔG g v x ∂ν) +
      r ^ 2 * (∫ x, F x ∂ν) := by
    obtain ⟨_, hn, hv⟩ := native_entropy_gradient g k ρ v r he hp hc hi hf hd
    rw [← hv]
    exact integral_nonneg hn
  rw [integral_neg]
  exact flux_abs hq (integral_nonneg (normGradSqFun_nonneg g v))
    (integral_nonneg (normGradSqFun_nonneg g _)) hr (hsq _) (hsq _)

end DifferentialGeometry.PDE.RicciFlow
end

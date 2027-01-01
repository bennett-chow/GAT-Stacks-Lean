/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScaledBounds

/-! # Exact integral of the physical profile energy -/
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

/-- Expand the six contributions under the same probability measure.
The two tensor terms stay grouped at their original powers of the lag. -/
def nativeProfileIntegralContract (g : Met) : Prop :=
  ∀ (ν : Measure M), IsProbabilityMeasure ν →
    ∀ (ρ u v : Sc) (q w : ℝ),
      let V := gradG g u
      let H := nativeQuarterTurn V
      let Z := fun x => gradFun g v x - H x
      let r := fun x => Real.sqrt q * nativeRowDiv g ρ V x + (u x - w) / Real.sqrt q / 2
      let t := fun x => Real.sqrt q * nativeRowDiv g ρ H x + v x / Real.sqrt q / 2
      let d := normGradSqFun g u
      let a := fun x => g.inner x (Z x) (Z x)
      let D := frobeniusSqGradVector g V
      let S := nativeSolitonSquare g ρ q
      let B := nativeProfileEnergy g ρ u v q w
      Integrable d ν → Integrable a ν → Integrable D ν → Integrable S ν →
      Integrable (fun x => r x ^ 2) ν → Integrable (fun x => t x ^ 2) ν →
      Integrable B ν ∧
        (∫ x, B x ∂ν) =
          1 - (∫ x, d x ∂ν) + (∫ x, a x ∂ν) + (∫ x, r x ^ 2 ∂ν) + (∫ x, t x ^ 2 ∂ν) +
          (q * (∫ x, D x ∂ν) + q ^ 2 * ∫ x, S x ∂ν)

omit [SigmaCompactSpace M] in
/-- The physical row is a probability measure. This normalizes the
first deficit term, even as the measure and clock vary. -/
theorem native_profile_integral (g : Met) : nativeProfileIntegralContract g := by
  intro ν hν ρ u v q w V H Z r t d a D S B hd ha hD hS hr ht
  have hi : Integrable (fun x => 1 - d x) ν := (integrable_const (1 : ℝ)).sub hd
  have hj : Integrable (fun x => 1 - d x + a x) ν := hi.add ha
  have hk : Integrable (fun x => 1 - d x + a x + r x ^ 2) ν := hj.add hr
  have hl : Integrable (fun x => 1 - d x + a x + r x ^ 2 + t x ^ 2) ν := hk.add ht
  have hm : Integrable (fun x => 1 - d x + a x + r x ^ 2 + t x ^ 2 + q * D x) ν :=
    hl.add (hD.const_mul q)
  refine ⟨hm.add (hS.const_mul _), ?_⟩
  change (∫ x, 1 - d x + a x + r x ^ 2 + t x ^ 2 + q * D x + q ^ 2 * S x ∂ν) = _
  rw [integral_add hm (hS.const_mul _), integral_add hl (hD.const_mul _),
    integral_add hk ht, integral_add hj hr, integral_add hi ha,
    integral_sub (integrable_const _) hd, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, add_assoc]

end DifferentialGeometry.PDE.RicciFlow
end

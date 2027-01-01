/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScoreWindow

/-! # Compact weighted transfer along a scaled direction -/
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

/-- Scaled first derivative along the ordinary physical vector. -/
def nativeScaledAction (V : Vec) (h : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  h * mvfderiv II f x (V x)

/-- Scaled weighted divergence of the scalar multiple of a field. -/
def nativeScaledFlux (g : Met) (ρ : Sc) (V : Vec) (h : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  nativeScaledAction V h f x + h * f x * nativeRowDiv g ρ V x

/-- Compact integration by parts for any two smooth factors. The entire
expression is integrable, even without global bounds on the factors. -/
def nativeCompactFluxContract (g : Met) : Prop :=
  let μ := riemannianVolumeMeasure II M g
  ∀ (ρ : Sc) (k : Lp ℝ 2 μ), (∀ x, 0 < ρ x) → ⇑ρ =ᵐ[μ] k →
    let ν := nativeRowMeasure μ k
    ∀ (V : Vec) (h : ℝ) (χ a b : Sc), HasCompactSupport χ →
      let T := nativeScaledAction V h
      let D := nativeScaledFlux g ρ V h
      let F := fun x => χ x * (T a x * b x + a x * D b x) + T χ x * a x * b x
      Integrable F ν ∧ (∫ x, F x ∂ν) = 0

open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair
open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

/-- Apply physical Green to the compact test χa and the vector bρV.
Multiplying by the scale commutes with integration on the same row. -/
theorem native_compact_flux (g : Met) : nativeCompactFluxContract g := by
  unfold nativeCompactFluxContract
  intro μ ρ k hp he ν V h χ a b hc T D F
  let W := smoothSmul ρ ρ.contMDiff V
  let Z := smoothSmul b b.contMDiff W
  let Y : Sc := ⟨fun x => χ x * a x, χ.contMDiff.mul a.contMDiff⟩
  let p := fun x => g.inner x (Z x) (gradFun g Y x)
  let r := fun x => Y x * divergenceG g Z x
  have hY : HasCompactSupport Y := hc.mul_right
  obtain ⟨hi, hj, hjp⟩ := compact_scalar_green g Z Y hY
  have hid : (fun x => ρ x * F x) = fun x => h * (p x + r x) := by
    funext x
    have hd : divergenceG g W x = ρ x * nativeRowDiv g ρ V x :=
      (mul_inv_cancel_left₀ (hp x).ne' _).symm
    have hz : tangentSectionAction W b x = ρ x * mvfderiv II b x (V x) := by
      change mvfderiv II b x (ρ x • V x) = _
      rw [map_smul, smul_eq_mul]
    have hy : p x = b x * (ρ x * (mvfderiv II χ x (V x) * a x +
        χ x * mvfderiv II a x (V x))) := by
      change g.inner x (b x • ρ x • V x) (gradG g Y x) = _
      rw [map_smul, smul_apply, smul_eq_mul, map_smul, smul_apply, smul_eq_mul,
        ← tangentSectionAction_eq_inner_grad_g]
      exact congrArg (fun v => b x * (ρ x * v))
        (tangentSectionAction_mul V χ.contMDiff a.contMDiff x)
    have hr : r x = χ x * a x * (b x * (ρ x * nativeRowDiv g ρ V x) +
        ρ x * mvfderiv II b x (V x)) := by
      unfold r Z
      rw [divergence_g_smoothSmul, hd, hz]
      rfl
    rw [hy, hr]
    unfold F T D nativeScaledFlux nativeScaledAction
    ring
  have hw := fisher_reweight μ k he hp F
  rw [hid] at hw
  refine ⟨hw.1.mpr ((hi.add hj).const_mul h), ?_⟩
  change (∫ x, F x ∂nativeRowMeasure μ k) = 0
  rw [hw.2, integral_const_mul, integral_add hi hj]
  change (∫ x, p x ∂μ) = -(∫ x, r x ∂μ) at hjp
  rw [hjp, neg_add_cancel, mul_zero]

end DifferentialGeometry.PDE.RicciFlow
end

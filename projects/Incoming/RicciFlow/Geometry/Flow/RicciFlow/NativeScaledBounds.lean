/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFluxRemainder

/-! # Scaled bounds in the physical tangent metric -/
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

/-- Small energy of the base profile, before any choice of spatial cutoff. -/
def nativeProfileEnergy (g : Met) (ρ u v : Sc) (q w : ℝ) (x : M) : ℝ :=
  let V := gradG g u
  let H := nativeQuarterTurn V
  let Z := gradFun g v x - H x
  let r := Real.sqrt q * nativeRowDiv g ρ V x + (u x - w) / Real.sqrt q / 2
  let t := Real.sqrt q * nativeRowDiv g ρ H x + v x / Real.sqrt q / 2
  1 - normGradSqFun g u x + g.inner x Z Z + r ^ 2 + t ^ 2 +
    q * frobeniusSqGradVector g V x + q ^ 2 * nativeSolitonSquare g ρ q x

/-- Directional and acceleration bounds use the same unit field
and its actual physical derivative energy. -/
def nativeScaledBoundsContract (g : Met) : Prop :=
  ∀ (V : Vec) (x : M) (q e : ℝ), 0 < q → 0 ≤ e → g.inner x (V x) (V x) ≤ 1 →
    q * frobeniusSqGradVector g V x ≤ e ^ 2 →
    (∀ (f : M → ℝ) (K : ℝ), 0 ≤ K → q * normGradSqFun g f x ≤ K ^ 2 →
      |nativeScaledAction V (Real.sqrt q) f x| ≤ K ∧
      |q * mvfderiv II f x (LeviCivita g V x (V x))| ≤ e * K) ∧
    (∀ B : BilinearField (E := E) (M := M), q ^ 2 * tensorSq g B x ≤ e ^ 2 →
      |q * B x (V x) (V x)| ≤ e) ∧
    ∀ Z : TangentSpace II x, g.inner x Z Z ≤ e ^ 2 → |g.inner x (V x) Z| ≤ e

open private physical_gradient from RicciFlow.Geometry.Flow.RicciFlow.NativeRowDivergence

omit [T2Space M] [SigmaCompactSpace M] in
/-- Scale each of the two factors in the acceleration estimate by
the square root of the lag. No metric is replaced. -/
theorem native_scaled_bounds (g : Met) : nativeScaledBoundsContract g := by
  intro V x q e hq he hu ha
  obtain ⟨_, hv, hb⟩ := native_flux_bounds g V x hu
  rw [physical_gradient] at hv
  have hz (Z : TangentSpace II x) : g.inner x (V x) Z ^ 2 ≤ g.inner x Z Z :=
    (g.metric_inner_cauchy_schwarz_sq x _ _).trans
      (mul_le_of_le_one_left (metric_inner_self_nonneg g x Z) hu)
  refine ⟨?_, ?_, fun Z hZ => abs_le_of_sq_le_sq ((hz Z).trans hZ) he⟩
  · intro f K hk hf
    have hd (u : TangentSpace II x) :
        mvfderiv II f x u = g.inner x u (gradFun g f x) := by
      rw [inner_gradFun_right]
      rfl
    constructor
    · refine abs_le_of_sq_le_sq ?_ hk
      unfold nativeScaledAction
      rw [hd, mul_pow, Real.sq_sqrt hq.le]
      exact (mul_le_mul_of_nonneg_left (hz _) hq.le).trans hf
    let U := LeviCivita g V x (V x)
    have hU := (mul_le_mul_of_nonneg_left hv hq.le).trans ha
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg he hk)
    rw [hd, mul_pow, mul_pow]
    calc
      _ ≤ q ^ 2 * (g.inner x U U * normGradSqFun g f x) :=
        mul_le_mul_of_nonneg_left (g.metric_inner_cauchy_schwarz_sq x U _) (sq_nonneg _)
      _ = q * g.inner x U U * (q * normGradSqFun g f x) := by ring
      _ ≤ _ := mul_le_mul hU hf (mul_nonneg hq.le (normGradSqFun_nonneg g f x)) (sq_nonneg _)
  · intro B hB
    rw [abs_mul, abs_of_pos hq]
    have h := mul_le_mul_of_nonneg_left (hb B) hq.le
    have ht := Real.sqrt_le_iff.mpr ⟨he, hB⟩
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq.le] at ht
    exact h.trans ht

end DifferentialGeometry.PDE.RicciFlow
end

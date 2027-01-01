/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRotationTest

/-! # Terminal error as its own scaled test -/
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

local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

/-- A finite pointwise bound permits a single unit test. Its scale
does not enter the integrated conclusion. -/
def nativeDualContractionContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  ∀ ρ : Sc, (∀ x, 0 < ρ x) → (∫ x, ρ x ∂μ) = 1 →
    ∀ V : Vec, ∀ B E₀ : ℝ, 0 ≤ E₀ → (∀ x, g.inner x (V x) (V x) ≤ B) →
    (∀ Z : Vec, (∀ x, g.inner x (Z x) (Z x) ≤ 1) →
      (∫ x, ρ x * g.inner x (V x) (Z x) ∂μ) ^ 2 ≤
        (∫ x, ρ x * g.inner x (Z x) (Z x) ∂μ) * E₀) →
    let err := fun x => ρ x * g.inner x (V x) (V x)
    Integrable err μ ∧ (∫ x, err x ∂μ) ≤ E₀

omit [I.Boundaryless] in
/-- Test on the scaled terminal error itself. Handle the zero mass case
without dividing by the mass. -/
theorem native_dual_contraction (g : SmoothRiemannianMetric I M) :
    nativeDualContractionContract g := by
  unfold nativeDualContractionContract
  intro μ ρ hp hρ V B E₀ hE hB h err
  let α := (Real.sqrt (max B 1))⁻¹
  have hmax : 0 < max B 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hα : 0 < α := inv_pos.mpr (Real.sqrt_pos.mpr hmax)
  have hα' : α ^ 2 * max B 1 = 1 := by
    unfold α
    rw [inv_pow, Real.sq_sqrt hmax.le, inv_mul_cancel₀ hmax.ne']
  let Z := smoothSmul (fun _ => α) contMDiff_const V
  have hh (x) : g.inner x (Z x) (Z x) = α ^ 2 * g.inner x (V x) (V x) := by
    change g.inner x (α • V x) (α • V x) = _
    simp only [map_smul, smul_apply, smul_eq_mul, sq, mul_assoc]
  have hu (x) : g.inner x (Z x) (Z x) ≤ 1 := by
    rw [hh, ← hα']
    exact mul_le_mul_of_nonneg_left ((hB x).trans (le_max_left _ _)) (sq_nonneg _)
  have h1 : (fun x => ρ x * g.inner x (Z x) (Z x)) = fun x => α ^ 2 * err x := by
    funext x
    rw [hh, mul_left_comm]
  have h2 : (fun x => ρ x * g.inner x (V x) (Z x)) = fun x => α * err x := by
    funext x
    change ρ x * g.inner x (V x) (α • V x) = _
    rw [map_smul, smul_eq_mul, mul_left_comm]
  have hi := (native_terminal_pair_bound g ρ hp hρ Z
    Z.contMDiff.continuous.measurable (ae_of_all _ hu)).1
  rw [h1] at hi
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hα.ne')) err).mp hi,
    ?_⟩
  have hle := h Z hu
  rw [h1, h2, integral_const_mul, integral_const_mul, mul_pow, mul_assoc] at hle
  have he := le_of_mul_le_mul_left hle (pow_pos hα 2)
  by_contra! hgt
  exact (not_lt.mpr he) (by rw [sq]; exact mul_lt_mul_of_pos_left hgt (hE.trans_lt hgt))

end DifferentialGeometry.PDE.RicciFlow
end

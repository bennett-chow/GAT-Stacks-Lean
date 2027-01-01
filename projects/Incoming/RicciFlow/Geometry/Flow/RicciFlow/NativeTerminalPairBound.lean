/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffDual

/-! # Physical Cauchy inequality for a measurable terminal test -/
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

/-- Control the physical pairing by the true terminal mass. The vector
test need only be measurable, with its unit bound almost everywhere. -/
def nativeTerminalPairBoundContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  ∀ ρ : Sc, (∀ x, 0 < ρ x) → (∫ x, ρ x ∂μ) = 1 →
    ∀ Z : ∀ x : M, TangentSpace I x,
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) →
    (∀ᵐ x ∂μ, g.inner x (Z x) (Z x) ≤ 1) →
    let m := fun x => ρ x * g.inner x (Z x) (Z x)
    Integrable m μ ∧ (∫ x, m x ∂μ) ∈ Icc (0 : ℝ) 1 ∧
      ∀ V : Vec,
        let e := fun x => ρ x * g.inner x (V x) (V x)
        let f := fun x => ρ x * g.inner x (Z x) (V x)
        Integrable e μ → Integrable f μ ∧
          (∫ x, f x ∂μ) ^ 2 ≤ (∫ x, m x ∂μ) * (∫ x, e x ∂μ)

open private global_test_energy from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalQuotientSourceBudget
open private measurable_pairing from RicciFlow.Analysis.Sobolev.NativeWeightedVectorSource
open private pointwise_quadratic integral_pairing_bound from
  RicciFlow.Analysis.Sobolev.CanonicalTransposeLimit

omit [I.Boundaryless] in
/-- Use the two signs of the physical quadratic to integrate the cross term
before taking the discriminant of the integrated quadratic. -/
theorem native_terminal_pair_bound (g : SmoothRiemannianMetric I M) :
    nativeTerminalPairBoundContract g := by
  unfold nativeTerminalPairBoundContract
  intro μ ρ hp hmass Z hz hu m
  have hi : Integrable ρ μ := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hmass)
  have hm : Integrable m μ :=
    global_test_energy g ρ (fun x => (hp x).le) hi Z hz hu
  have hn (x : M) : 0 ≤ m x :=
    mul_nonneg (hp x).le (metric_inner_self_nonneg _ _ _)
  refine ⟨hm, ⟨integral_nonneg fun x => hn x, ?_⟩, ?_⟩
  · refine le_trans (integral_mono_ae hm hi ?_) hmass.le
    filter_upwards [hu] with x hx
    exact mul_le_of_le_one_right (hp x).le hx
  intro V e f he
  have hq (r : ℝ) (x : M) : 0 ≤ m x * (r * r) + f x * (2 * r) + e x :=
    pointwise_quadratic g x (Z x) (V x) (ρ x) r (hp x)
  have hf : Integrable f μ := by
    apply (hm.add he).mono'
      ((ρ.contMDiff.continuous.measurable.mul (measurable_pairing g Z hz V)).aestronglyMeasurable)
    filter_upwards [] with x
    change ‖f x‖ ≤ m x + e x
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hq 1 x, hq (-1) x]
  exact ⟨hf, integral_pairing_bound m e f hm he hf hq⟩

end DifferentialGeometry.PDE.RicciFlow
end

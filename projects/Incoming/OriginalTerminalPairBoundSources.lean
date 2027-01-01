/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalPairBound
import OriginalCutoffDualSources

/-! # Terminal pairing control by the norm of the source -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open DifferentialGeometry.Tensor.Coordinates

/-- At c, pair the gradient with the given terminal test. The lag is
c minus the actual source time, independent of the extended endpoint. -/
def nativeTerminalGradientBoundContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a T B K₀ d : ℝ, nativeVarianceGeometry S a T →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ (k : ∀ t, Lp ℝ 2 (μ t)) (ρ : ℝ → Sc) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    let ν := fun t => nativeRowMeasure (μ t) (k t)
    nativeFisherFamily S a T B K₀ d ρ → (∀ t ∈ Ioo a T, ⇑(ρ t) =ᵐ[μ t] k t) →
    nativeFixedPoleHeat a T ν P →
    ∀ c ∈ Ioo a T, ∀ Z : ∀ x : M, TangentSpace II x,
    @Measurable M (TangentBundle II M) (borel M) (borel (TangentBundle II M))
      (fun x => (⟨x, Z x⟩ : TangentBundle II M)) →
    (∀ᵐ x ∂μ c, (g c).inner x (Z x) (Z x) ≤ 1) →
    let m := ∫ x, ρ c x * (g c).inner x (Z x) (Z x) ∂μ c
    m ∈ Icc (0 : ℝ) 1 ∧
    ∀ s e : ℝ, a < s → s < c → c < e → e < T → nativeForcingHeat S s e T P →
    ∀ (h : M →ᵇ ℝ) (u : ℝ → Sc), nativeInteriorHeat S s T u →
      ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s e ×ˢ (univ : Set M)) →
      (∀ x, u s x = h x) → (∃ A : ℝ, ∀ r ∈ Ioc s e, ∀ x, |u r x| ≤ A) →
      let f := fun x => ρ c x * (g c).inner x (Z x) (gradFun (g c) (u c) x)
      Integrable f (μ c) ∧
        2 * (c - s) * (∫ x, f x ∂μ c) ^ 2 ≤ m * ∫ x, (h x) ^ 2 ∂ν s

open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

/-- Combine the physical inequality with the sharp energy estimate using
the same representative at c. No terminal regularity of Z enters. -/
theorem native_terminal_gradient_bound {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeTerminalGradientBoundContract S := by
  intro hS a T B K₀ d hg g μ k ρ P ν hf he hν c hc Z hz hu m
  have hp (x) := ((hf.2.1 c hc).2 x).1.1
  obtain ⟨_, hm, hb⟩ :=
    native_terminal_pair_bound (g c) (ρ c) hp (hf.2.1 c hc).1 Z hz hu
  refine ⟨hm, ?_⟩
  intro s e hs hsc hce ht hP h u hheat hcont h0 hA f
  obtain ⟨hi, _, hle⟩ := native_smooth_heat_reverse S hS a T P ν hg hν
    s e hs (hsc.trans hce) ht hP h u hheat hcont h0 hA c ⟨hsc, hce⟩
  let G := normGradSqFun (g c) (u c)
  have hr := fisher_reweight (μ c) (k c) (he c hc) hp G
  obtain ⟨hfi, hbound⟩ := hb (gradG (g c) (u c)) (hr.1.mp hi)
  have h1 : (∫ x, f x ∂μ c) ^ 2 ≤ m * ∫ x, G x ∂ν c := by
    unfold ν
    rw [hr.2]
    exact hbound
  refine ⟨hfi, ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left h1 (mul_pos two_pos (sub_pos.mpr hsc)).le) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (le_trans (le_add_of_nonneg_right (integral_nonneg fun x => sq_nonneg (u c x))) hle) hm.1

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_terminal_gradient_bound))

end DifferentialGeometry.PDE.RicciFlow
end

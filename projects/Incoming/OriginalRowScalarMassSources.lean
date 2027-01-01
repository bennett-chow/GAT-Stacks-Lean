/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowScalarMass
import OriginalCurvatureCostSources

/-! # Scalar mass at every proper clock -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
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
local notation "II" => 𝓘(ℝ, E)

/-- The actual scalar is integrable at every proper time even when
the pole lies in the completion. No density derivative is used. -/
def nativeRowScalarMassContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
    ∀ (a T B : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    nativeFixedPoleHeat a T ν P → 0 ≤ B →
    (∀ t ∈ Ico a T, ∀ x, -B ≤ S.scalar t x) →
    (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
    ∀ s ∈ Ico a T,
      Integrable (S.scalar s) (ν s) ∧
      (∫ x, S.scalar s x ∂ν s) ≤ (Module.finrank ℝ E : ℝ) / (2 * (T - s))

open private real_cap_limit from OriginalDiagonalRicciActionSources

/-- Apply the signed estimate without assigning a value to the row at T. -/
theorem native_row_scalar_mass {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeRowScalarMassContract S := by
  intro hS a T B ν P hν hB hl hg s hs
  let : IsProbabilityMeasure (ν s) := hν.1 s hs
  let m : ℝ := Module.finrank ℝ E
  let F := fun x => S.scalar s x + B
  let N := fun j : ℕ => (j : ℝ) + 1
  let u := fun j x => N j / (N j + F x) * F x
  have ht (x) : Tendsto (fun j => u j x) atTop (𝓝 (F x)) := by
    have hx : 0 ≤ F x := by unfold F; linarith [hl s hs x]
    simpa only [one_mul] using (real_cap_limit _ hx).mul_const (F x)
  have hr (j : ℕ) (b : ℝ) (hb : b ∈ Ioo s T) :=
    native_ricci_quadratic S hS s b T B (N j) hb.1 hb.2 hB (by unfold N; positivity)
      (hg s hs b hb).1.1 (fun t h => hl t ⟨hs.1.trans h.1, h.2⟩)
  have hs' : s ∈ Ico s T := ⟨le_rfl, hs.2⟩
  have hi (j) : Integrable (u j) (ν s) ∧ ∀ x, 0 ≤ u j x := by
    obtain ⟨b, hsb, hbt⟩ := exists_between hs.2
    obtain ⟨U, _, _, _, hv, _⟩ := hr j b ⟨hsb, hbt⟩
    have he : u j = (U s : M → ℝ) := funext fun x => (hv s hs' x).1.symm
    rw [he]
    refine ⟨(integrable_const (N j)).mono' (U s).contMDiff.continuous.aestronglyMeasurable ?_,
      fun x => (hv s hs' x).2.1.1⟩
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hv s hs' x).2.1.1]
    exact (hv s hs' x).2.1.2
  have hm : 0 ≤ m := by unfold m; positivity
  have h := native_quadratic_mass S hS a T s B m ν P hν hs hB hm (hg s hs) u F hi ht
  have hf : Integrable F (ν s) ∧ (∫ x, F x ∂ν s) ≤ B + m / (2 * (T - s)) := by
    apply h
    intro j b hb
    obtain ⟨U, Y, _, hy, hv, _, hd⟩ := hr j b hb
    refine ⟨Y, hy, ?_, ?_, hd⟩
    · intro x
      rw [(hv b ⟨hb.1.le, hb.2⟩ x).2.2, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul]
    · intro x
      rw [(hv s hs' x).2.2, (hv s hs' x).1]
  have hR : Integrable (S.scalar s) (ν s) := by
    have hEq : S.scalar s = F - fun _ => B := funext fun x => (add_sub_cancel_right _ _).symm
    rw [hEq]
    exact hf.1.sub (integrable_const B)
  have he := hf.2
  unfold F at he
  rw [integral_add hR (integrable_const B), integral_const, probReal_univ, one_smul] at he
  exact ⟨hR, by change _ ≤ m / (2 * (T - s)); linarith only [he]⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_row_scalar_mass))

end DifferentialGeometry.PDE.RicciFlow
end

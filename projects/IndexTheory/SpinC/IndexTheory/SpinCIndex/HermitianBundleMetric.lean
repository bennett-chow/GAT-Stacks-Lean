import DifferentialGeometry.Geometry.Connection.Realization.SmoothSections
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import DifferentialGeometry.Bundle.PartialMfderiv.Composition


/-!
# The real metric of a unitary complex bundle

The base remains real, and the fiber norm is unchanged. An atlas preserving
its actual Hermitian inner product makes the real-part metric smooth. The
Hermitian connection identity then implies the existing real metric-compatible
connection predicate. No unrelated real metric or replacement connection is
introduced, and smoothness of the connection is not asserted here.
-/

noncomputable section
open Bundle Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection.Realization
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]

variable (hunitary : ∀ x₀ x, x ∈ (trivializationAt F V x₀).baseSet →
  ∀ v w : V x, inner ℂ ((trivializationAt F V x₀) ⟨x, v⟩).2
    ((trivializationAt F V x₀) ⟨x, w⟩).2 = inner ℂ v w)

include hunitary

/-- The Hermitian pairing of smooth section germs is smooth in a unitary atlas. -/
theorem contMDiffAt_hermitian_inner_sections
    {n : WithTop ℕ∞} {σ τ : ∀ x, V x} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) n
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) x)
    (hτ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) n
      (fun y => (⟨y, τ y⟩ : TotalSpace F V)) x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) n (fun y => inner ℂ (σ y) (τ y)) x := by
  have hs := (contMDiffAt_section (F := F) (E := V) x).mp hσ
  have ht := (contMDiffAt_section (F := F) (E := V) x).mp hτ
  apply (((contDiff_inner (𝕜 := ℂ) (n := n)).contMDiff.contMDiffAt).comp x
    (hs.prodMk_space ht)).congr_of_eventuallyEq
  filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F V x)] with y hy
  exact (hunitary x y hy (σ y) (τ y)).symm

/-- The same Hermitian pairing preserves differentiability of section germs. -/
theorem mdifferentiableAt_hermitian_inner_sections
    {σ τ : ∀ x, V x} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) x)
    (hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, τ y⟩ : TotalSpace F V)) x) :
    MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => inner ℂ (σ y) (τ y)) x := by
  have hs := (mdifferentiableAt_section I σ).mp hσ
  have ht := (mdifferentiableAt_section I τ).mp hτ
  apply (((contDiff_inner (𝕜 := ℂ) (n := ∞)).contMDiff.contMDiffAt.mdifferentiableAt
    (by simp)).comp x (hs.prodMk_space ht)).congr_of_eventuallyEq
  filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F V x)] with y hy
  exact (hunitary x y hy (σ y) (τ y)).symm

local instance : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
local instance : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (V x)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold I ∞ M] [T2Space M] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- A smooth unitary atlas gives a smooth real-part metric, with the original
fiber norm and topology. The real inner products are the explicit scalar
restrictions of the original complex ones. -/
theorem isContMDiffRiemannianBundle_of_unitary_atlas :
    IsContMDiffRiemannianBundle I ∞ F V := by
  refine ⟨fun _ => innerSL ℝ, ?_, fun _ _ _ => rfl⟩
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
  intro σ
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (V₂ := fun _ : M => ℝ)
  intro τ x
  have hi := contMDiffAt_hermitian_inner_sections hunitary (σ.contMDiff x) (τ.contMDiff x)
  have hr := Complex.reCLM.contMDiff.contMDiffAt.comp x hi
  rw [contMDiffAt_section]
  exact hr

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Taking real parts of the original Hermitian connection rule proves the
real metric-compatibility predicate for that same covariant derivative. -/
theorem isMetricCompatible_of_hermitian_formula
    [IsContMDiffRiemannianBundle I 1 F V]
    (cov : CovariantDerivative I F V)
    (hmetric : ∀ (σ τ : ∀ y, V y) {x : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y => (⟨y, σ y⟩ : TotalSpace F V)) x →
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y => (⟨y, τ y⟩ : TotalSpace F V)) x →
      ∀ X : TangentSpace I x,
      mvfderiv I (fun y => inner ℂ (σ y) (τ y)) x X =
        inner ℂ (cov σ x X) (τ x) + inner ℂ (σ x) (cov τ x X)) :
    cov.IsMetricCompatible := by
  let : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
  apply (CovariantDerivative.isMetricCompatible_iff cov).mpr
  intro x X σ τ _hX hσ hτ
  have hi := mdifferentiableAt_hermitian_inner_sections hunitary hσ hτ
  have hD := congrArg (fun L => L (X x))
    ((mdifferentiableAt_const (c := Complex.reCLM)).mvfderiv_clm_apply hi)
  change mvfderiv I (fun y => (inner ℂ (σ y) (τ y)).re) x (X x) = _
  simp only [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply] at hD
  rw [hD, hmetric σ τ hσ hτ]
  rfl

end IndexTheory.SpinCIndex

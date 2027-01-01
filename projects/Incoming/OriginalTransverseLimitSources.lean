/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTransverseLimit
import OriginalCenteredHeatPathSources

/-! # Transverse paths along a shrinking longitudinal sequence -/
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

/-- The pole and density precede the sequence. Each compact trial works
at every subsequent proper observation time on its quarter-lag interval. -/
def nativeTransverseFamilyContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a T B K₀ d : ℝ,
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ {X : Type*} [MetricSpace X] (G : Set X) (j : G → M)
      (k : ∀ t, X → Lp ℝ 2 (μ t)) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    (∀ s ∈ Ico a T, nativeRegularClock S G j s T (k s) ∧
      ∀ e ∈ Ioo s T, nativeForcingSlab S s e T ∧ nativeForcingHeat S s e T P) →
    ∀ z : X, let ν := fun t => nativeRowMeasure (μ t) (k t z)
    nativeFixedPoleHeat a T ν P →
    ∀ ρ, nativeFisherFamily S a T B K₀ d ρ → (∀ t ∈ Ioo a T, ⇑(ρ t) =ᵐ[μ t] k t z) →
    let H := fun w => nativeSolitonSquare (g w) (ρ w) (T - w)
    let A := fun w => ∫ x, H w x ∂ν w
    (∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T,
      (∀ᵐ t ∂volume.restrict (Ioc s b), Integrable (H t) (ν t)) ∧ IntegrableOn A (Ioc s b)) →
    Tendsto (fun w => w * ∫ t in Ioc (T - 3 / 4 * w) (T - 1 / 2 * w), A t)
      (𝓝[>] 0) (𝓝 0) →
    ∀ (r lam δ : ℕ → ℝ) (u : ℕ → ℝ → Sc),
    Tendsto lam atTop (𝓝 0) → Tendsto δ atTop (𝓝 1) →
    (∀ i, r i ∈ Ioo a T ∧ 0 < lam i ∧ lam i < (T - r i) / 4 ∧
      nativeInteriorHeat S (r i) T (u i) ∧
      (∃ N : ℝ, 0 ≤ N ∧ ∀ t ∈ Ioo (r i) T, ∀ x, |u i t x| ≤ N) ∧
      (∀ t ∈ Ioo (r i) T, ∀ x, normGradSqFun (g t) (u i t) x ≤ 1) ∧
      let c := T - lam i / 4
      let m := ∫ x, normGradSqFun (g c) (u i c) x ∂ν c
      δ i ^ 2 ≤ m ∧ m ≤ 1) →
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ i, nativeTransversePath S ν P T (lam i) (ε i) (u i)

/-- Use the same pole for every index and choose the compact tolerance equal
to the shrinking lag. No observation choice enters the construction. -/
theorem native_transverse_family {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeTransverseFamilyContract S := by
  intro hS a T B K₀ d g μ X _ G j k P hp z ν hν ρ hf he H A hi ha r lam δ u hl hd hu
  let m := fun i => ∫ x, normGradSqFun (g (T - lam i / 4)) (u i (T - lam i / 4)) x
    ∂ν (T - lam i / 4)
  have hm (i : ℕ) : δ i ^ 2 ≤ m i ∧ m i ≤ 1 := (hu i).2.2.2.2.2.2
  refine ⟨_, native_transverse_limit T lam m δ A hl (fun i => (hu i).2.1) hd hm ha, ?_⟩
  intro i
  obtain ⟨hr, hpos, hlt, hpath, hb, hgrad, _⟩ := hu i
  have hs : T - 3 * lam i / 4 ∈ Ioo a T :=
    ⟨by linarith only [hr.1, hpos, hlt], by linarith only [hpos]⟩
  have he' : T - lam i / 2 ∈ Ioo (T - 3 * lam i / 4) T :=
    ⟨by linarith only [hpos], by linarith only [hpos]⟩
  obtain ⟨hH, hA⟩ := hi _ hs _ he'
  exact native_transverse_path S hS a T B K₀ d G j k P hp z hν ρ hf he (r i) (lam i)
    hr hpos hlt (u i) hpath hb hgrad hH hA (lam i) hpos

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_transverse_family))

end DifferentialGeometry.PDE.RicciFlow
end

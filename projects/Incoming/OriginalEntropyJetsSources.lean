/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyJets
import OriginalEntropyYoungSources

/-! # Proper-clock logarithmic tensor jets -/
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

/-- Produce a single smooth logarithmic potential on the open
interval, with its actual moving tensor and first derivative. -/
def nativeLogarithmicJetsContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a T b K d : ℝ) (ρ : ℝ → Sc),
    Ioo a T ⊆ D.regular → nativeFisherFamily S a T b K d ρ →
    ∃ v : ℝ → Sc, (∀ t ∈ Ioo a T, ∀ x, v t x = (T - t) * Real.log (ρ t x)) ∧
      ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => v p.1 p.2) (Ioo a T ×ˢ univ) ∧
      let g := S.family.metric
      let B := fun t => nativeEntropyForm (g t) (v t) (T - t)
      ∀ X Y Z : Vec,
        ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => B p.1 p.2 (Y p.2) (Z p.2))
          (Ioo a T ×ˢ univ) ∧
        ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M =>
          nablaBilinear (g p.1) (B p.1) p.2 (X p.2) (Y p.2) (Z p.2)) (Ioo a T ×ˢ univ)

/-- Choose the same smooth potential at every proper clock.
The values of the auxiliary family outside the interval are unused. -/
theorem native_logarithmic_jets {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeLogarithmicJetsContract S := by
  classical
  intro hS a T b K d ρ hu hρ
  have hp (t : ℝ) (ht : t ∈ Ioo a T) (x : M) : 0 < ρ t x :=
    ((hρ.2.1 t ht).2 x).1.1
  let l (t : ℝ) (ht : t ∈ Ioo a T) : Sc := ⟨fun x => Real.log (ρ t x), fun x =>
    (Real.contDiffAt_log.mpr (hp t ht x).ne').contMDiffAt.comp x ((ρ t).contMDiff x)⟩
  let v := fun t => if ht : t ∈ Ioo a T then (T - t) • l t ht else (0 : Sc)
  have he (t : ℝ) (ht : t ∈ Ioo a T) (x : M) : v t x = (T - t) * Real.log (ρ t x) := by
    unfold v
    rw [dite_eq_left ht]
    rfl
  have hv : ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => v p.1 p.2) (Ioo a T ×ˢ univ) := by
    have hq : ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => T - p.1) (Ioo a T ×ˢ univ) :=
      contMDiffOn_const.sub contMDiff_fst.contMDiffOn
    have hh : ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => Real.log (ρ p.1 p.2))
        (Ioo a T ×ˢ univ) := by
      intro p h
      exact (Real.contDiffAt_log.mpr (hp p.1 h.1 p.2).ne').contMDiffAt.comp_contMDiffWithinAt
        p (hρ.1 p h)
    exact (hq.mul hh).congr fun p h => he p.1 h.1 p.2
  exact ⟨v, he, hv, native_entropy_jets S hS _ isOpen_Ioo hu v T hv⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_logarithmic_jets))

end DifferentialGeometry.PDE.RicciFlow
end

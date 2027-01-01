/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation
import OriginalMovingDifferentialSources

/-! # Conservation against the reversed physical density -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

/-- No compact multiplier remains at either end of the proper slab. -/
def nativeExactInteriorContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (c T : ℝ) (W : ℝ → ∀ x : M, TangentSpace I x),
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
    (fun p : ℝ × M => (⟨p.2, W p.1 p.2⟩ : TangentBundle I M)) (Ioo (0 : ℝ) T ×ˢ univ) →
  nativeExactPairRate S.family.metric c T W →
  ∀ U : Set ℝ, IsOpen U → U ⊆ D.regular → U ⊆ Ioo (c - T) c →
    ∀ u : ℝ → C^∞⟮I, M; ℝ⟯,
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ (univ : Set M)) →
    (∀ t ∈ U, ∀ x, HasDerivAt (fun s => u s x) (ΔG (S.family.metric t) (u t) x) t) →
    let Y := fun t => W (c - t)
    ∀ a b C : ℝ, 0 < b → 0 ≤ C → (∀ r ∈ Icc 0 b, a + r ∈ U) →
    slabLogLaplacian S a b →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    let B := fun t y => gradFun (g t) (u t) y
    let P : ℝ → M → ℝ := fun t x => mfderiv I 𝓘(ℝ) (u t) x (Y t x)
    (∀ r ∈ Icc 0 b, IsFiniteMeasure (μ (a + r))) →
    (∀ r ∈ Icc 0 b, ∀ x, normGradSqFun (g (a + r)) (u (a + r)) x ≤ C) →
    (∀ r ∈ Icc 0 b, ∀ x, (g (a + r)).inner x (Y (a + r) x) (Y (a + r) x) ≤ C) →
    slabAction S a b (fun t => frobeniusSqGradVector (g t) (B t)) →
    Integrable (P a) (μ a) ∧ Integrable (P (a + b)) (μ (a + b)) ∧
      (∫ x, P a x ∂μ a) = ∫ x, P (a + b) x ∂μ (a + b)

open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction

/-- Interior constancy for the actual heat solution against the same reversed field. -/
theorem native_exact_interior {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeExactInteriorContract S := by
  intro hS c T W hw hr U ho hj hU u hu hd Y a b C hb hc ha hl g μ B P hv hq hy hh
  have H := native_exact_pair_balance S hS c T W hw hr U ho hj hU u hu hd a b hb ha
  have h0 : a ∈ U := by simpa only [add_zero] using ha 0 ⟨le_rfl, hb.le⟩
  have hp : ContinuousOn (fun p : ℝ × M => P p.1 p.2) (U ×ˢ (univ : Set M)) :=
    (H 0 (show HasCompactSupport (0 : M → ℝ) from HasCompactSupport.zero)).1.continuousOn
  refine native_pair_conservation S u Y a b C hb hc hl hv hq hy hh
    (slice_cont hp h0) (slice_cont hp (ha b ⟨hb.le, le_rfl⟩)) ?_
  intro χ hs R F A
  obtain ⟨_, hi, he⟩ := H χ hs
  exact ⟨fun r hm => hi _ (ha r hm), he⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  native_exact_interior))


end DifferentialGeometry.PDE.RicciFlow
end

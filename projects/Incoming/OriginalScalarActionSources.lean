/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarAction
import OriginalSourceGradientSources

/-! # Sharp gradient from Hermitian action and slab geometry -/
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


/-- No scalar gradient or full real Hessian action is assumed. -/
def nativeGradientOfHermitianActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ s b B : ℝ, s < b → 0 ≤ B → Ioc s b ⊆ D.regular →
    ∀ (J : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x),
    (∀ x v, J x (J x v) = -v) →
    (∀ t ∈ D.regular, ∀ x v w,
      (S.family.metric t).inner x (J x v) (J x w) = (S.family.metric t).inner x v w) →
    ∀ (u : ℝ → C^∞⟮I, M; ℝ⟯),
    (∀ t ∈ D.regular, ∀ x, u t x ^ 2 ≤ B) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
    (∀ t ∈ D.regular, ∀ x, HasDerivAt (fun s => u s x)
      (ΔG (S.family.metric t) (u t) x) t) →
    let Q : ℝ → C^∞⟮I, M; ℝ⟯ := fun t =>
      ⟨_, normGradSqFun_contMDiff (S.family.metric t) (u t).contMDiff⟩
    let H := fun t x => rowHermitianSquare (S.family.metric t) (u t) x (J x)
    (∀ t ∈ Ioc s b, ∀ a ∈ Ioo s t,
      slabAction S a (t - a) H ∧
      ∃ (K V : ℝ) (L : C^∞⟮I, M; ℝ⟯), 0 ≤ K ∧
        slabVolumeBound S a (t - a) V ∧ exceptionalSlabBounds S a (t - a) L ∧
        ∀ r ∈ Icc 0 (t - a), ∀ x, -K ≤ metricScalarAt (S.family.metric (a + r)) x) →
    (∀ t ∈ Ioc s b, ∀ x, 2 * (t - s) * Q t x + u t x ^ 2 ≤ B) ∧
      ∀ a ∈ Ioc s b, ∀ t ∈ Icc a b, ∀ x, Q t x ≤ B / (2 * (a - s))

/-- The bounded heat solution supplies its own scalar action before the source-clock step. -/
theorem native_gradient_of_hermitian_action {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeGradientOfHermitianActionContract S := by
  intro hS s b B ht hB hr J hj hi u hb hu hd Q H hf
  apply native_source_gradient S hS s b B ht hr J hj hi u hb hu hd
  intro t h a ha
  obtain ⟨hh, K, V, L, hk, hv, hL, hl⟩ := hf t h a ha
  have hreg (r : ℝ) (h' : r ∈ Icc 0 (t - a)) : a + r ∈ D.regular :=
    hr ⟨ha.1.trans_le (le_add_of_nonneg_right h'.1), by linarith only [h'.2, h.2]⟩
  refine ⟨?_, hh, K, L, hk, hL, hl⟩
  refine (native_scalar_action S hS a (t - a) K V (Real.sqrt B) 0 (sub_pos.mpr ha.2) hk
    (Real.sqrt_nonneg B) le_rfl hreg hl hv L hL u hu ?_ ?_).1
  · intro r hr' x
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hb _ (hreg r hr') x)
  · intro r hr' x
    rw [(hd _ (hreg r hr') x).deriv, sub_self, abs_zero]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  native_gradient_of_hermitian_action))

end DifferentialGeometry.PDE.RicciFlow
end

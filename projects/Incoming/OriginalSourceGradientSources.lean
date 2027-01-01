/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSourceGradient
import OriginalHeatBarrierSources
import OriginalExceptionalSources

/-! # From Hermitian action to the sharp gradient estimate at the original source -/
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


/-- Proper-slab constants may vary freely with both endpoints. -/
def nativeSourceGradientContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ s b B : ℝ, s < b → Ioc s b ⊆ D.regular →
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
      slabAction S a (t - a) (fun τ x => Q τ x) ∧ slabAction S a (t - a) H ∧
      ∃ (K : ℝ) (L : C^∞⟮I, M; ℝ⟯), 0 ≤ K ∧ exceptionalSlabBounds S a (t - a) L ∧
        ∀ r ∈ Icc 0 (t - a), ∀ x, -K ≤ metricScalarAt (S.family.metric (a + r)) x) →
    (∀ t ∈ Ioc s b, ∀ x, 2 * (t - s) * Q t x + u t x ^ 2 ≤ B) ∧
      ∀ a ∈ Ioc s b, ∀ t ∈ Icc a b, ∀ x, Q t x ≤ B / (2 * (a - s))

/-- The same heat solution and Hermitian action on all proper intervals yield both bounds. -/
theorem native_source_gradient {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeSourceGradientContract S := by
  intro hS s b B _ hreg J hj hi u hb hu hd Q H hact
  have main (t : ℝ) (ht : t ∈ Ioc s b) :
      ∀ x, 2 * (t - s) * Q t x + u t x ^ 2 ≤ B := by
    apply (native_source_clock S s t ht.1 (fun τ x => Q τ x) (fun x => u t x ^ 2) B
      (fun a ha => (hact t ht a ha).1) ?_).2
    intro a ha h₀
    obtain ⟨hq, hh, K, L, hk, hL, hl⟩ := hact t ht a ha
    have hr (r : ℝ) (h : r ∈ Icc 0 (t - a)) : a + r ∈ D.regular :=
      hreg ⟨ha.1.trans_le (le_add_of_nonneg_right h.1), by linarith only [h.2, ht.2]⟩
    have h₀' : Integrable (fun x => Q a x)
        (riemannianVolumeMeasure I M (S.family.metric (a + 0))) := by
      rw [add_zero]
      exact h₀
    have hA := (native_exceptional_hessian S hS a (t - a) K (sub_pos.mpr ha.2)
      hk hr hl u J hj hi hu hd h₀' hq hh L hL).1
    have hsharp := native_sharp_gradient S hS a (t - a) K B (sub_pos.mpr ha.2) hk hr hl
      L hL u hb hu hd hq hA
    rw [show a + (t - a) = t by ring] at hsharp
    exact hsharp
  refine ⟨main, ?_⟩
  intro a ha t ht x
  have h := main t ⟨ha.1.trans_le ht.1, ht.2⟩ x
  have hn : 0 ≤ Q t x := metric_inner_self_nonneg (S.family.metric t) x _
  rw [le_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr ha.1))]
  linarith only [h, sq_nonneg (u t x), mul_le_mul_of_nonneg_right ht.1 hn]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  native_source_gradient))

end DifferentialGeometry.PDE.RicciFlow
end

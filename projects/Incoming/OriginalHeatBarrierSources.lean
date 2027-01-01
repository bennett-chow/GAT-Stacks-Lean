/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
import OriginalSlabComparisonSources

/-! # Bounded heat data and the sharp positive-time gradient estimate -/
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


/-- No global pointwise gradient estimate is required at the initial time. -/
def nativeSharpGradientContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ a T K B : ℝ, 0 < T → 0 ≤ K → (∀ r ∈ Icc 0 T, a + r ∈ D.regular) →
    (∀ r ∈ Icc 0 T, ∀ x, -K ≤ metricScalarAt (S.family.metric (a + r)) x) →
    ∀ (L : C^∞⟮I, M; ℝ⟯), exceptionalSlabBounds S a T L →
    ∀ (u : ℝ → C^∞⟮I, M; ℝ⟯),
    (∀ t ∈ D.regular, ∀ x, u t x ^ 2 ≤ B) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
    (∀ t ∈ D.regular, ∀ x, HasDerivAt (fun s => u s x)
      (ΔG (S.family.metric t) (u t) x) t) →
    let Q : ℝ → C^∞⟮I, M; ℝ⟯ := fun t =>
      ⟨_, normGradSqFun_contMDiff (S.family.metric t) (u t).contMDiff⟩
    let A := fun t x => frobeniusSqGradVector (S.family.metric t)
      (fun y => gradFun (S.family.metric t) (u t) y) x
    slabAction S a T (fun t x => Q t x) → slabAction S a T A →
    ∀ x, 2 * T * Q (a + T) x + u (a + T) x ^ 2 ≤ B

open private majorant_action from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff

private lemma remove_parameter {T q u B : ℝ} (ht : 0 < T) (hq : 0 ≤ q) (hb : u ^ 2 ≤ B)
    (h : ∀ ε : ℝ, 0 < ε → (Real.sqrt (2 * T + ε) - Real.sqrt ε) *
      (Real.sqrt (q + ε) - Real.sqrt ε) ≤ Real.sqrt (B + ε - u ^ 2)) :
    2 * T * q + u ^ 2 ≤ B := by
  let F := fun ε : ℝ => (Real.sqrt (2 * T + ε) - Real.sqrt ε) *
    (Real.sqrt (q + ε) - Real.sqrt ε)
  let G := fun ε : ℝ => Real.sqrt (B + ε - u ^ 2)
  have hf : Continuous F := by unfold F; fun_prop
  have hg : Continuous G := by unfold G; fun_prop
  have hl : F 0 ≤ G 0 :=
    le_of_tendsto_of_tendsto (hf.continuousWithinAt (s := Ioi 0))
      (hg.continuousWithinAt (s := Ioi 0)) (eventually_mem_nhdsWithin.mono fun e he => h e he)
  simp only [F, G, add_zero, Real.sqrt_zero, sub_zero] at hl
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hq,
    Real.sq_sqrt (sub_nonneg.mpr hb)] at hs
  exact (le_sub_iff_add_le).mp hs

/-- The sharp time-weighted inequality after the cutoff limit and then regularization. -/
theorem native_sharp_gradient {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeSharpGradientContract S := by
  intro hS a T K B ht hk hreg hl L hL u hb hu hd Q A hq ha x
  apply remove_parameter ht (metric_inner_self_nonneg (S.family.metric (a + T)) x _)
    (hb _ (hreg T ⟨ht.le, le_rfl⟩) x)
  intro ε he
  obtain ⟨J, V, ho, hj, hr, hv, heq, hg, hz, hp⟩ :=
    native_heat_barrier S hS a T B ε ht he hreg u hb hu hd
  have hi := majorant_action S A (fun t x => Q t x) ha hq (4 * T) (2 * (B / ε))
  have h := native_positive_comparison S hS a T K J ht hk ho hj hr hl L hL V _ hv hi hg hz hp x
  rw [heq T ⟨ht.le, le_rfl⟩ x] at h
  exact sub_nonpos.mp h

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  native_sharp_gradient))

end DifferentialGeometry.PDE.RicciFlow
end

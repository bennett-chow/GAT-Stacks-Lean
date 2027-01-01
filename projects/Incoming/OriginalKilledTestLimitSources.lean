/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCutScalarLimit
import OriginalKilledCutCostSources

/-! # Heat on the actual open sublevel -/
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

/-- Convergence of the actual paths from the same initial datum, on
every interior clock and every eventually supported compact test. -/
def nativeKilledTestLimitContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (ρ : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℕ → ℝ) (B K : ℝ)
      (U : ℕ → ℝ → M → ℝ) (v : ℝ → M → ℝ) (W : TopologicalSpace.Opens M),
    let O := fun j => (nativeStrictSublevel (ρ j) (l j) : Set M)
    let g := fun t => S.family.metric (c - T + t)
    0 ≤ K → Monotone O → (⋃ j, O j) = (W : Set M) → nativeOpenLogSlab S W c T →
    (∀ j, nativeKilledMember S c hT (ρ j) (l j) (v 0) B (U j)) →
    nativeHeatComparisonPath S c T B v →
    ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Ico 0 T ×ˢ univ) →
    (∀ t ∈ Ioo 0 T, ∀ x, -K ≤ metricScalarAt (g t) x) →
    ∀ b ∈ Ioo 0 T, nativeScalarTestLimit (g b) O (fun j => U j b) (v b)

/-- At fixed b, the bound for χ is chosen before asking for a domain
containing its entire support. No estimate uniform as b approaches
an endpoint is needed here. -/
theorem native_killed_test_limit {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : nativeKilledTestLimitContract S := by
  intro hS c T hT hr ρ l B K U v W O g hk hm ho hlog hu hv hc hR b hb
  refine native_cut_scalar_limit (g b) W O (fun j => U j b) (v b)
    (fun j => (subset_iUnion O j).trans_eq ho) ?_ (hv.2 b hb).1.continuous ?_
  · intro j x hx
    obtain ⟨_, _, _, w, _, _, _, _, hl, hj, _⟩ := hu j
    rw [hl b]
    exact ((hj b hb).1 ⟨x, hx⟩).2.continuousAt
  intro L hL hi ε he
  let D₀ := b * (2 * B) ^ 2
  have hn : 0 ≤ D₀ := mul_nonneg hb.1.le (sq_nonneg _)
  let A := Real.exp (-K * b) * ε / (D₀ + 1)
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨χ, hs, hχ, hp, hχL, hΔ⟩ := native_open_cut S W c T hlog L hL hi A ha
  obtain ⟨N, hN⟩ := IsCompact.elim_directed_cover hs O
    (fun j => (nativeStrictSublevel (ρ j) (l j)).isOpen) (hχ.trans_eq ho.symm) hm.directed_le
  refine ⟨χ, hs, fun x => (hp x).1, hχL, ?_⟩
  filter_upwards [eventually_ge_atTop N] with j hj
  have hj' := hN.trans (hm hj)
  refine ⟨hj', ?_⟩
  have h := native_killed_cut_cost S hS c T hT hr (ρ j) (l j) B K A (U j) v χ
    hk ha.le hs hp hj' (hu j) hv hc
    (fun t ht => ⟨hR t ht, hΔ t (Ioo_subset_Icc_self ht)⟩) b hb
  apply le_of_mul_le_mul_left (h.trans _) (Real.exp_pos _)
  rw [← mul_assoc]
  calc
    D₀ * A ≤ (D₀ + 1) * A := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha.le
    _ = Real.exp (-K * b) * ε := mul_div_cancel₀ _ (by positivity)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_killed_test_limit))


end DifferentialGeometry.PDE.RicciFlow
end

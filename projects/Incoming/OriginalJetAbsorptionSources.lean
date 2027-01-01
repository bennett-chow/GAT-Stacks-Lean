/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeJetAbsorption
import OriginalGradientInterpolationSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Scalar Schauder estimate from suprema and signed trace data -/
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
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := M)

open FCapacityCanonicalApproximation

open ComplexManifold

local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E

/-- One scalar on the manifold. Its equation and the two
metric orders and first derivative controls are needed only
on the doubled balls. No derivative size of u is an input. -/
def nativeAtlasSchauderContract : Prop :=
  ∀ [Nontrivial E] {N : ℕ} (x : Fin N → M) (r s : Fin N → ℝ),
    let c := fun i => chartAt E (x i)
    let U := fun i => Metric.ball (c i (x i)) (r i)
    let V := fun i => Metric.ball (c i (x i)) (2 * r i)
    let O := fun i => Metric.ball (c i (x i)) (s i)
    let p := fun i => ((c i).symm : E → M)
    (∀ i, 0 < r i ∧ Metric.closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
    (∀ y : M, ∃ i z, z ∈ U i ∧ p i z = y) →
    (∀ i, r i ≤ s i ∧ s i < 2 * r i) →
    ∀ R : ℝ, 1 ≤ R → ∃ L : ℝ, 1 ≤ L ∧ ∀ (u : M → ℝ) (C : ℝ),
      0 < C → (∀ y, ‖u y‖ ≤ C) →
      (∀ i, (∀ z ∈ V i, ContDiffAt ℝ ∞ (u ∘ p i) z) ∧
        ∃ (G : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ),
          nativePositiveChart (c i).target G ∧ nativeFrameCover (c i).target G ∧
          (∀ z ∈ V i, (∀ a, ‖a‖ ^ 2 ≤ R * G z a a ∧ G z a a ≤ R * ‖a‖ ^ 2) ∧
            ∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
              |fderiv ℝ (fun q => G q a d) z v| ≤ R) ∧
          nativeHalfBound (V i) C f ∧
          ∀ z ∈ V i, ∀ d : Frame, Matrix.of (fun j k => G z (d j) (d k)) = 1 →
            nativeMetricTrace d z (u ∘ p i) = f z) →
      ∀ i, nativeJetBound (O i) (L * C) 2 (u ∘ p i)

open private jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

private theorem rescale_cost (T A C D : ℝ) (ht : 0 < T) :
    T * (A * C + (2 * T)⁻¹ * D) = T * A * C + D / 2 := by
  field_simp

/-- Choose the common interior constant before the interpolation
parameter. Feed the bound on the larger output balls back through
the original atlas, with exactly half its coefficient. -/
theorem native_atlas_schauder : nativeAtlasSchauderContract (E := E) (M := M) := by
  intro _ N x r s c U V O p hr hcov hs R hR
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hk (i) : IsCompact (closure (O i)) := (isCompact_closedBall _ (s i)).of_isClosed_subset
    isClosed_closure Metric.closure_ball_subset_closedBall
  have hv (i) : closure (O i) ⊆ V i := Metric.closure_ball_subset_closedBall.trans
    (Metric.closedBall_subset_ball (hs i).2)
  have hU (i) : U i ⊆ O i := Metric.ball_subset_ball (hs i).1
  have ht (i) : V i ⊆ (c i).target := Metric.ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall (by linarith [(hr i).1] : 2 * r i ≤ 3 * r i)).trans
      (hr i).2)
  choose L _hL hl using fun i => native_interior_schauder E (V i) (O i) Metric.isOpen_ball
    (convex_ball _ _) (hk i) (hv i) R hR
  obtain ⟨T, hT, hT'⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (eventually_all.mpr fun i => eventually_ge_atTop (L i))).exists
  have ht₀ := zero_lt_one.trans_le hT
  obtain ⟨A, ha, h⟩ := native_atlas_interpolation x r hr hcov (2 * T)⁻¹ (by positivity)
  have ha' := zero_lt_one.trans_le ha
  have h₀ : 1 ≤ 3 * (T * A) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_mul_of_one_le_of_one_le hT ha)
  refine ⟨3 * (T * A), h₀, ?_⟩
  intro u C hc hu he
  rw [mul_assoc]
  refine native_jet_absorption E O (fun i => u ∘ p i) (T * A * C)
    (fun _ => Metric.isOpen_ball) hk (fun i z hz => (he i).1 z (hv i hz)) (by positivity) ?_
  intro D hd hj i
  let B := A * C + (2 * T)⁻¹ * D
  have hB : 0 < B := by unfold B; positivity
  have hC : C ≤ B := (le_mul_of_one_le_left hc.le ha).trans
    (le_add_of_nonneg_right (by positivity))
  have h₁ := h u C D hc.le hd hu (fun j => native_jet_restrict (hU j) (hj j)) i
  obtain ⟨_, G, f, hg, hf, hG, hf', heq⟩ := he i
  have hfB : nativeHalfBound (V i) B f :=
    ⟨fun z hz => (hf'.1 z hz).trans hC, fun z hz w hw => (hf'.2 z hz w hw).trans
      (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))⟩
  have h₂ := hl i (c i).target G hg hf (ht i) hG (u ∘ p i) f B hB h₁ hfB heq
  refine jet_mono h₂ ((mul_le_mul_of_nonneg_right (hT' i) hB.le).trans_eq ?_)
  exact rescale_cost T A C D ht₀

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_atlas_schauder))

end DifferentialGeometry.PDE.RicciFlow
end

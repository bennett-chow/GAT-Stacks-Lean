/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeQuotientSource
import OriginalLineTraceSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Poisson source bounds on doubled charts -/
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
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
variable [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open FCapacityCanonicalApproximation
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open ComplexManifold

open scoped Matrix.Norms.Elementwise

local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "JJ" => canonicalRealTangentJ (E := E) (M := M)

/-- The numerator uses the actual starting volume ratio.
Control on the covering balls is enough for the denominator. -/
def nativeVelocitySourceJetsContract : Prop :=
  ∀ (h θ : DifferentialForm II M 2) (B : Sc), IsReal11 h → (∀ y, PosAt h y) →
    IsReal11 θ → (∀ y, PosAt θ y) →
    ∀ {N : ℕ} (x : Fin N → M) (r : Fin N → ℝ),
    let c := fun i => chartAt E (x i)
    let U := fun i => Metric.ball (c i (x i)) (r i)
    let V := fun i => Metric.ball (c i (x i)) (2 * r i)
    let p := fun i => ((c i).symm : E → M)
    (∀ i, 0 < r i ∧ Metric.closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
    (∀ y : M, ∃ i z, z ∈ U i ∧ p i z = y) →
    let A := volumeRatio θ h
    ∀ β S : ℝ, 0 < β → 0 < S → ∃ D : ℝ, 1 ≤ D ∧
      ∀ G : M → ℝ, (∀ y, β ≤ G y) → nativeCoverJets U p G S →
        ∀ i, nativeJetBound (V i) D 3
          (fun z => -(2 * (B (p i z) - A (p i z)) / G (p i z)))

open IsManifold
open private jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

omit [Nontrivial E] [ConnectedSpace M] in
/-- Compute the fixed density with the positive reference metric.
Only the denominator varies and it keeps the original global floor. -/
theorem native_velocity_source_jets : nativeVelocitySourceJetsContract (E := E) (M := M) := by
  intro h θ B hh hp ht htp N x r c U V p hr hcov A β S hβ hS
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let q := metricOfPositiveReal11Form JJ h canonicalRealTangentJ_sq hh hp
  let q₀ := metricOfPositiveReal11Form JJ θ canonicalRealTangentJ_sq ht htp
  have ha : riemannianVolumeDensity q q₀ = A := funext
    (MixedTrace.gram_compatibility E M θ h h ht hh hh htp hp).2.1
  have hA : ContMDiff II 𝓘(ℝ, ℝ) ∞ A := ha ▸ riemannianVolumeDensity_contMDiff q q₀
  let f := fun y => B y - A y
  have hf : ContMDiff II 𝓘(ℝ, ℝ) ∞ f := B.contMDiff.sub hA
  have hsub (i) : 2 * r i ≤ 3 * r i := by linarith [(hr i).1]
  have hk (i) : IsCompact (closure (V i)) := (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure Metric.closure_ball_subset_closedBall
  have hd (i) (z) (hz : z ∈ closure (V i)) : ContDiffAt ℝ ∞ (f ∘ p i) z := by
    have h₁ : c i ∈ maximalAtlas II ∞ M := chart_mem_maximalAtlas _
    have h₂ : z ∈ (c i).target := (hr i).2
      (Metric.closedBall_subset_closedBall (hsub i) (Metric.closure_ball_subset_closedBall hz))
    exact contMDiffAt_iff_contDiffAt.mp
      (hf.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas h₁ h₂))
  obtain ⟨C, hC⟩ := (native_compact_jets 3 V (fun i => f ∘ p i)
    (fun _ => Metric.isOpen_ball) hk hd).exists
  obtain ⟨L, hl, hL⟩ := native_cover_enlarge x r hr hcov S hS.le
  obtain ⟨D, hd', hD⟩ := native_quotient_source E 3 β (max C L) hβ (hl.trans (le_max_right _ _))
  refine ⟨D, hd', ?_⟩
  intro G hlo hj i
  exact hD (V i) (f ∘ p i) (G ∘ p i) Metric.isOpen_ball (fun z _ => hlo (p i z))
    (jet_mono (hC i) (le_max_left _ _))
    (jet_mono (native_jet_restrict (Metric.ball_subset_ball (hsub i)) (hL G hj i))
      (le_max_right _ _))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_velocity_source_jets))

end DifferentialGeometry.PDE.RicciFlow
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeGradientInterpolation
import OriginalSecondJetsSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Interpolation on the original scalar atlas -/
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


/-- Transfer the second jets through the fixed transitions
before interpolating. The global scalar is the same in all charts. -/
def nativeAtlasInterpolationContract : Prop :=
  ∀ {N : ℕ} (x : Fin N → M) (r : Fin N → ℝ),
    let c := fun i => chartAt E (x i)
    let U := fun i => Metric.ball (c i (x i)) (r i)
    let V := fun i => Metric.ball (c i (x i)) (2 * r i)
    let p := fun i => ((c i).symm : E → M)
    (∀ i, 0 < r i ∧ Metric.closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
    (∀ y : M, ∃ i z, z ∈ U i ∧ p i z = y) →
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 1 ≤ A ∧ ∀ (u : M → ℝ) (C D : ℝ),
      0 ≤ C → 0 < D → (∀ y, ‖u y‖ ≤ C) →
      (∀ i, nativeJetBound (U i) D 2 (u ∘ p i)) →
      ∀ i, nativeJetBound (V i) (A * C + ε * D) 1 (u ∘ p i)

open IsManifold
open private jet_glue_compact from OriginalJetPrecompositionSources
open private jet_mono jet_congr from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

private theorem transfer_order (k : ℕ) :
  ∀ {N : ℕ} (x : Fin N → M) (r : Fin N → ℝ),
    let c := fun i => chartAt E (x i)
    let U := fun i => Metric.ball (c i (x i)) (r i)
    let V := fun i => Metric.ball (c i (x i)) (3 * r i)
    let p := fun i => ((c i).symm : E → M)
    (∀ i, 0 < r i ∧ Metric.closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
    (∀ y : M, ∃ i z, z ∈ U i ∧ p i z = y) →
    ∀ S : ℝ, 0 ≤ S → ∃ L : ℝ, 1 ≤ L ∧ ∀ G : M → ℝ,
      (∀ j, nativeJetBound (U j) S k (G ∘ p j)) →
      ∀ i, nativeJetBound (V i) L k (G ∘ p i) := by
  intro N x r c U V p hr hcov S hs
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have ht (i) : closure (V i) ⊆ (c i).target :=
    Metric.closure_ball_subset_closedBall.trans (hr i).2
  have hu (i) : U i ⊆ (c i).target :=
    Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (show r i ≤ 3 * r i by linarith [(hr i).1])).trans
        (hr i).2)
  have h (i : Fin N) : ∀ᶠ L : ℝ in atTop, ∀ G : M → ℝ,
      (∀ j, nativeJetBound (U j) S k (G ∘ p j)) → nativeJetBound (V i) L k (G ∘ p i) := by
    let R := fun f : E → ℝ => ∃ G : M → ℝ,
      (∀ j, nativeJetBound (U j) S k (G ∘ p j)) ∧ f = G ∘ p i
    have hk : IsCompact (closure (V i)) :=
      (isCompact_closedBall _ (3 * r i)).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
    suffices h : ∀ᶠ L : ℝ in atTop, ∀ f, R f → nativeJetBound (V i) L k f by
      filter_upwards [h] with L hl
      exact fun G hG => hl _ ⟨G, hG, rfl⟩
    apply jet_glue_compact hk R
    intro z hz
    obtain ⟨j, w, hw, he⟩ := hcov (p i z)
    let T := (c j) ∘ p i
    have hw' := hu j hw
    have hsrc : p i z ∈ (c j).source := he ▸ (c j).map_target hw'
    have hT : T z = w := by
      change c j (p i z) = w
      rw [← he]
      exact (c j).right_inv hw'
    have hn : ∀ᶠ b in 𝓝 z, b ∈ (c i).target ∧ p i b ∈ (c j).source ∧ T b ∈ U j := by
      have hi : ContinuousAt (p i) z := (c i).continuousAt_symm (ht i hz)
      have hj : ContinuousAt T z := ((c j).continuousAt hsrc).comp hi
      have hm : T z ∈ U j := by rw [hT]; exact hw
      filter_upwards [(c i).open_target.mem_nhds (ht i hz),
        hi ((c j).open_source.mem_nhds hsrc), hj (Metric.isOpen_ball.mem_nhds hm)]
        with b hb h₁ h₂ using ⟨hb, h₁, h₂⟩
    obtain ⟨a, ha, hsub⟩ := Metric.mem_nhds_iff.mp hn
    let W := Metric.ball z (a / 2)
    have hwc : IsCompact (closure W) :=
      (isCompact_closedBall z (a / 2)).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
    have hi (b) (hb : b ∈ closure W) :
        b ∈ (c i).target ∧ p i b ∈ (c j).source ∧ T b ∈ U j :=
      hsub (Metric.closedBall_subset_ball (by linarith : a / 2 < a)
        (Metric.closure_ball_subset_closedBall hb))
    have hd (b) (hb : b ∈ closure W) : ContDiffAt ℝ ∞ T b := by
      have h₁ : c i ∈ maximalAtlas II ∞ M := chart_mem_maximalAtlas (x i)
      have h₂ : c j ∈ maximalAtlas II ∞ M := chart_mem_maximalAtlas (x j)
      exact contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas h₂ (hi b hb).2.1).comp b
          (contMDiffAt_symm_of_mem_maximalAtlas h₁ (hi b hb).1))
    obtain ⟨L, _, hl⟩ := native_jet_precompose E W (U j) T Metric.isOpen_ball hwc hd
      (fun b hb => (hi b (subset_closure hb)).2.2) S k hs
    refine ⟨W, L, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), ?_⟩
    rintro f ⟨G, hG, rfl⟩
    refine jet_congr Metric.isOpen_ball (hl _ (hG j)) ?_
    intro b hb
    exact congrArg G ((c j).left_inv (hi b (subset_closure hb)).2.1)
  obtain ⟨L, hL, he⟩ := ((eventually_ge_atTop (1 : ℝ)).and (eventually_all.mpr h)).exists
  exact ⟨L, hL, fun G hG i => he i G hG⟩

/-- Transfer a unit second jet and absorb its fixed transition
cost into the parameter before applying the ball estimate. -/
theorem native_atlas_interpolation : nativeAtlasInterpolationContract (E := E) (M := M) := by
  intro N x r c U V p hr hcov ε he
  obtain ⟨L, hl, ht⟩ := transfer_order 2 x r hr hcov 1 zero_le_one
  have hl' := zero_lt_one.trans_le hl
  choose A _hA hA using fun i =>
    native_gradient_interpolation E (c i (x i)) (r i) (ε / L) (hr i).1 (div_pos he hl')
  obtain ⟨B, hb, hb'⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (eventually_all.mpr fun i => eventually_ge_atTop (A i))).exists
  refine ⟨B, hb, ?_⟩
  intro u C D hc hd hu hj i
  have hn (j : Fin N) : nativeJetBound (U j) 1 2 ((D⁻¹ • u) ∘ p j) := by
    have h := native_jet_smul D⁻¹ (hj j)
    rw [norm_inv, Real.norm_of_nonneg hd.le, inv_mul_cancel₀ hd.ne'] at h
    exact h
  have h := native_jet_smul D (ht (D⁻¹ • u) hn i)
  change nativeJetBound _ (‖D‖ * L) 2 (D • D⁻¹ • (u ∘ p i)) at h
  rw [smul_inv_smul₀ hd.ne', Real.norm_of_nonneg hd.le] at h
  have h₁ := hA i (u ∘ p i) C (D * L) hc (by positivity) (fun y _ => hu (p i y)) h
  have h₂ : ε / L * (D * L) = ε * D := by field_simp
  rw [h₂] at h₁
  exact jet_mono h₁ (add_le_add (mul_le_mul_of_nonneg_right (hb' i) hc) le_rfl)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_atlas_interpolation))

end DifferentialGeometry.PDE.RicciFlow
end

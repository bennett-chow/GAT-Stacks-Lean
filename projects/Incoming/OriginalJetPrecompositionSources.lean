/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeJetPrecomposition
import OriginalDensityEllipticitySources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # The same density in enlarged charts -/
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
variable [CompactSpace M] [ConnectedSpace M]

open ComplexManifold
variable [T2Space M]

/-- The chart data come only from the covering balls.
The triple radius is allowed since each closed enlargement
is still in the original chart. -/
def nativeEnlargedCoverContract : Prop :=
  ∀ {N : ℕ} (x : Fin N → M) (r : Fin N → ℝ),
    let c := fun i => chartAt E (x i)
    let U := fun i => Metric.ball (c i (x i)) (r i)
    let V := fun i => Metric.ball (c i (x i)) (3 * r i)
    let p := fun i => ((c i).symm : E → M)
    (∀ i, 0 < r i ∧ Metric.closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
    (∀ y : M, ∃ i z, z ∈ U i ∧ p i z = y) →
    ∀ S : ℝ, 0 ≤ S → ∃ L : ℝ, 0 ≤ L ∧ ∀ G : M → ℝ,
      nativeCoverJets U p G S → nativeCoverJets V p G L

open IsManifold
open private jet_zero jet_mono jet_congr
  from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

private theorem jet_glue_at_radius {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} {W : ι → Set F} {V : Set F} {δ C D : ℝ}
    (hδ : 0 < δ) (hc : 0 ≤ C) (hd : C ≤ D) (hf : C + C ≤ D * Real.sqrt δ)
    (h : ∀ x ∈ V, ∃ i, Metric.ball x δ ⊆ W i)
    {k : ℕ} {f : F → ℝ} (hj : ∀ i, nativeJetBound (W i) C k f) :
    nativeJetBound V D k f := by
  induction k generalizing f with
  | zero =>
    have h₀ (x : F) (hx : x ∈ V) : ContDiffAt ℝ ∞ f x ∧ ‖f x‖ ≤ C := by
      obtain ⟨i, hi⟩ := h x hx
      exact ⟨(hj i).1 x (hi (Metric.mem_ball_self hδ)),
        (hj i).2.1 x (hi (Metric.mem_ball_self hδ))⟩
    refine ⟨fun x hx => (h₀ x hx).1, fun x hx => (h₀ x hx).2.trans hd, ?_⟩
    intro x hx y hy
    by_cases hs : ‖x - y‖ < δ
    · obtain ⟨i, hi⟩ := h x hx
      have hy' : y ∈ W i := hi (by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hs)
      exact ((hj i).2.2 x (hi (Metric.mem_ball_self hδ)) y hy').trans
        (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _))
    · exact (norm_sub_le _ _).trans ((add_le_add (h₀ x hx).2 (h₀ y hy).2).trans
        (hf.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_not_gt hs))
          (hc.trans hd))))
  | succ k ih =>
    exact ⟨ih (fun i => (hj i).1), fun v hv => ih (fun i => (hj i).2 v hv)⟩

private theorem jet_glue_compact {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Set F} (hk : IsCompact (closure V)) (R : (F → ℝ) → Prop) (k : ℕ)
    (hl : ∀ z ∈ closure V, ∃ W : Set F, ∃ C : ℝ, IsOpen W ∧ z ∈ W ∧
      ∀ f, R f → nativeJetBound W C k f) :
    ∀ᶠ L : ℝ in atTop, ∀ f, R f → nativeJetBound V L k f := by
  classical
  choose W C ho hm hb using fun z : ↥(closure V) => hl z z.property
  have hu : closure V ⊆ ⋃ i, W i :=
    fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hm _⟩
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover W ho hu
  have hs' : closure V ⊆ ⋃ i : ↥s, W i := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hz)
    obtain ⟨h, hw⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, h⟩, hw⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hk (fun i : ↥s => ho i) hs'
  obtain ⟨B, hB, hbc⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (eventually_all.mpr fun i : ↥s => eventually_ge_atTop (C i))).exists
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop ((B + B) / Real.sqrt δ)]
    with L hl₁ hl₂
  intro f hf
  exact jet_glue_at_radius hδ hB hl₁ ((div_le_iff₀ (Real.sqrt_pos.mpr hδ)).mp hl₂)
    (fun z hz => hball z (subset_closure hz))
    (fun i : ↥s => jet_mono (hb i f hf) (hbc i))

omit [T2Space M] [ConnectedSpace M] [CompactSpace M] in
/-- At each point of the enlarged closure choose an original
covering ball and shrink the overlap before differentiating. -/
theorem native_cover_enlarge : nativeEnlargedCoverContract (E := E) (M := M) := by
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
      nativeCoverJets U p G S → nativeJetBound (V i) L 3 (G ∘ p i) := by
    let R := fun f : E → ℝ => ∃ G : M → ℝ, nativeCoverJets U p G S ∧ f = G ∘ p i
    have hk : IsCompact (closure (V i)) :=
      (isCompact_closedBall _ (3 * r i)).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
    suffices h : ∀ᶠ L : ℝ in atTop, ∀ f, R f → nativeJetBound (V i) L 3 f by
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
      (fun b hb => (hi b (subset_closure hb)).2.2) S 3 hs
    refine ⟨W, L, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), ?_⟩
    rintro f ⟨G, hG, rfl⟩
    refine jet_congr Metric.isOpen_ball (hl _ (hG j)) ?_
    intro b hb
    exact congrArg G ((c j).left_inv (hi b (subset_closure hb)).2.1)
  obtain ⟨L, hL, he⟩ := ((eventually_ge_atTop (0 : ℝ)).and (eventually_all.mpr h)).exists
  exact ⟨L, hL, fun G hG i => he i G hG⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_cover_enlarge))

end DifferentialGeometry.PDE.RicciFlow
end

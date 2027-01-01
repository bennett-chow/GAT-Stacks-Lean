import Mathlib.Geometry.Manifold.SmoothApprox

/-! Smooth a coarse comparison with prescribed smooth values on a compact collar. -/
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

/-- An additively continuous comparison admits a smooth approximation preserving its prescribed
replacement on a closed set. The original map may be discontinuous. -/
theorem exists_smooth_approximation_prescribing_on_closed
    {P Q : M → F} {K U : Set M} {ε : ℝ} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hQ : ContMDiffOn I 𝓘(ℝ, F) ∞ Q U) (hQP : ∀ x ∈ U, dist (Q x) (P x) < ε)
    (hP : ∀ x, ∀ᶠ y in 𝓝 x, dist (P x) (P y) < ε) :
    ∃ f : M → F, ContMDiff I 𝓘(ℝ, F) ∞ f ∧ EqOn f Q K ∧ ∀ x, dist (f x) (P x) < ε := by
  let t (x : M) := {y : F | y ∈ ball (P x) ε ∧ (x ∈ K → y = Q x)}
  have ht (x : M) : Convex ℝ (t x) :=
    (convex_ball _ _).inter (convex_singleton _).setOfPred_const_imp
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local I (n := (⊤ : ℕ∞)) ht (by
    intro x
    by_cases hx : x ∈ K
    · exact ⟨U, hU.mem_nhds (hKU hx), Q, hQ, fun y hy => ⟨hQP y hy, fun _ => rfl⟩⟩
    · have H := (hK.isOpen_compl.eventually_mem hx).and (hP x)
      exact ⟨_, H, fun _ => P x, contMDiffOn_const, fun y hy => ⟨hy.2, fun h => (hy.1 h).elim⟩⟩)
  exact ⟨f, f.contMDiff, fun x hx => (hf x).2 hx, fun x => (hf x).1⟩

end DifferentialGeometry

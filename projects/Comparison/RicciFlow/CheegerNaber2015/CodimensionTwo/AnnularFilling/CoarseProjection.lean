import RicciFlow.CheegerNaber2015.CodimensionTwo.AnnularFilling.RelativeSmoothing

/-! Extend original finite-ball approximations of Euclidean-valued coordinates. -/
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

/-- Smooth global extension of a prescribed coarse comparison on a closed set. Only an
additive bound for its local oscillation on that set is needed. -/
theorem exists_smooth_extension_of_additive_lipschitzOn {S : Set M} (hS : IsClosed S)
    {f : S → F} {C δ ε : ℝ} (hδε : δ < ε)
    (h : ∀ x y : S, dist (f x) (f y) ≤ C * dist x y + δ) :
    ∃ u : M → F, ContMDiff I 𝓘(ℝ, F) ∞ u ∧ ∀ x : S, dist (u x) (f x) < ε := by
  classical
  let t (x : M) := if hx : x ∈ S then ball (f ⟨x,hx⟩) ε else univ
  have ht (x : M) : Convex ℝ (t x) := by
    dsimp [t]; split <;> simp only [convex_ball, convex_univ]
  obtain ⟨u, hu⟩ := exists_contMDiffMap_forall_mem_convex_of_local I (n := (⊤ : ℕ∞)) ht (by
    intro x
    by_cases hx : x ∈ S
    · let a : S := ⟨x,hx⟩
      have H : ∀ᶠ y in 𝓝 x, C * dist x y + δ < ε :=
        (((continuous_const.mul (continuous_const.dist continuous_id)).add
          continuous_const).continuousAt.eventually_lt continuousAt_const (by simpa using hδε))
      refine ⟨_, H, fun _ => f a, contMDiffOn_const, fun y hy => ?_⟩
      by_cases hyS : y ∈ S
      · simpa only [t, dite_eq_left hyS, mem_ball] using (h a ⟨y,hyS⟩).trans_lt hy
      · simp [t, hyS]
    · refine ⟨Sᶜ, hS.isOpen_compl.mem_nhds hx, fun _ => 0, contMDiffOn_const, fun y hy => ?_⟩
      simp [t, show y ∉ S from hy])
  exact ⟨u, u.contMDiff, fun x => by simpa only [t, dite_eq_left x.property, mem_ball] using hu x⟩

end DifferentialGeometry

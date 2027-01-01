/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Compactness
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange

/-! # Smooth convergence from quadratic limits on a fixed compact manifold

Qin's compactness theorem extracts a smooth metric from uniform bounds on the
covariant derivatives measured by a fixed reference metric. The pointwise limits
of the quadratic forms identify every extracted metric by polarization, giving
convergence of the whole family for real times tending to infinity.
-/

noncomputable section
open Filter Set Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.CheegerGromovCompactness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [Nonempty M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M]
    [CompactSpace M] [Nonempty M] in
private theorem metric_ext_quadratic (A B : SmoothRiemannianMetric I M)
    (h : ∀ x v, A.inner x v v = B.inner x v v) : A = B := by
  apply metric_ext_inner A B
  intro x
  ext v w
  have hab := h x (v+w)
  simp only [map_add, add_apply] at hab
  rw [A.symm x w v, B.symm x w v] at hab
  linarith only [hab, h x v, h x w]

/-- Convergence in every smooth metric seminorm follows from pointwise quadratic
limits, eventual uniform ellipticity and eventual bounds for all spatial
covariant derivatives in one fixed background. -/
theorem exists_smooth_metric_limit_of_quadratic_limits
    (G : ℝ → SmoothRiemannianMetric I M) (ref : SmoothRiemannianMetric I M)
    (hlower : ∃ c > 0, ∀ᶠ s : ℝ in atTop, ∀ x v, c * ref.inner x v v ≤ (G s).inner x v v)
    (hjets : ∀ j : ℕ, ∃ B : ℝ, ∀ᶠ s : ℝ in atTop, ∀ x : M, metricCovDerivNorm j (G s) ref x ≤ B)
    (Q : (x : M) → TangentSpace I x → ℝ)
    (hQ : ∀ x v, v ≠ 0 → Tendsto (fun s => (G s).inner x v v) atTop (𝓝 (Q x v))) :
    ∃ L : SmoothRiemannianMetric I M, (∀ x v, v ≠ 0 → L.inner x v v = Q x v) ∧
      ∀ p : ℕ, ∀ ε > 0, ∀ᶠ s : ℝ in atTop, metricDerivNormSupOn univ p (G s) L L < ε := by
  classical
  obtain ⟨c, hc, hc'⟩ := hlower
  have extract (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) (p : ℕ) :
      ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (L : SmoothRiemannianMetric I M),
        (∀ x v, v ≠ 0 → L.inner x v v = Q x v) ∧
        MetricCPConvergenceOn univ p (fun n => G (t (φ n))) L L := by
    have hbdd (j : ℕ) (K : Set M) (hK : IsCompact K) :
        ∃ B : ℝ, ∀ n : ℕ, ∀ x ∈ K, metricCovDerivNorm j (G (t n)) ref x ≤ B := by
      obtain ⟨B, hB⟩ := hjets j
      obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually hB)
      have hbd (n : ℕ) : ∃ b : ℝ, ∀ x ∈ K, metricCovDerivNorm j (G (t n)) ref x ≤ b := by
        obtain ⟨b, hb⟩ := hK.bddAbove_image (metricCovDerivNorm_cont j (G (t n)) ref).continuousOn
        exact ⟨b, fun x hx => hb ⟨x, hx, rfl⟩⟩
      choose b hb using hbd
      refine ⟨max B (∑ n ∈ Finset.range N, |b n|), fun n x hx => ?_⟩
      by_cases hn : N ≤ n
      · exact (hN n hn x).trans (le_max_left ..)
      · exact (hb n x hx).trans ((le_abs_self _).trans
          ((Finset.single_le_sum (fun m _ => abs_nonneg (b m)) (Finset.mem_range.mpr (by omega :
            n < N))).trans (le_max_right ..)))
    obtain ⟨φ, hφ, L, _, hconv⟩ :=
      exists_metric_subsequence_tendsto_on_compact_of_eventual_pointwise_lower
        ‹Nonempty M› univ isCompact_univ p ref (fun n => G (t n)) hbdd
        (fun x => ⟨c, hc, (ht.eventually hc').mono fun _ hs => hs x⟩)
    have hp : MetricCPConvergenceOn univ p (fun n => G (t (φ n))) L ref := by
      intro ε hε
      obtain ⟨N, hN⟩ := hconv (ε/2) (half_pos hε)
      refine ⟨N, fun n hn => ?_⟩
      exact (metricDerivNormSupOn_le_of_forall _ _ _ _ _ (ε/2) (half_pos hε).le
        (fun j hj x hx => (hN n hn j hj x hx).le)).trans_lt (half_lt_self hε)
    refine ⟨φ, hφ, L, ?_, hp.change_reference isCompact_univ L⟩
    intro x v hv
    have hd := hp.tendsto_inner isCompact_univ (mem_univ x) v v
    exact tendsto_nhds_unique hd ((hQ x v hv).comp (ht.comp hφ.tendsto_atTop))
  obtain ⟨_, _, L, hL, _⟩ := extract (fun n : ℕ => (n : ℝ)) tendsto_natCast_atTop_atTop 0
  refine ⟨L, hL, fun p ε hε => ?_⟩
  by_contra h
  obtain ⟨t, ht, htbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  obtain ⟨φ, hφ, L', hL', hp⟩ := extract t ht p
  have heq : L' = L := metric_ext_quadratic _ _ fun x v => by
    by_cases hv : v = 0
    · subst v; simp
    · rw [hL' x v hv, hL x v hv]
  subst L'
  obtain ⟨N, hN⟩ := hp ε hε
  exact htbad (φ N) (hN N le_rfl)

end DifferentialGeometry.CheegerGromovCompactness

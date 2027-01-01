/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatDistance
import RicciFlow.Geometry.Manifold.IntrinsicCompletionGeodesic

/-! # Segments in the heat quotient from common regular nets -/
noncomputable section
open DifferentialGeometry Manifold Filter Set
open DifferentialGeometry.Geometry.Curvature
open scoped Topology BoundedContinuousFunction ENNReal Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
variable [T2Space M] [PreconnectedSpace M]
variable {X : Type*} [MetricSpace X] [CompactSpace X]
local notation "II" => 𝓘(ℝ, E)

open UniformSpace

/-- A finite regular set covers the terminal space and all sufficiently
late proper completions, each with its own physical distance. -/
def nativeCommonHeatNets {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (G : Set X) (j : G → M) (T : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : Finset G, (∀ x : X, ∃ z ∈ A, dist x (z : X) < ε) ∧
    ∀ᶠ t in 𝓝[<] T,
      let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional II
      let : PseudoMetricSpace M := (S.family.metric t).toPseudoMetricSpace
      CompactSpace (Completion M) ∧
        ∀ x : Completion M, ∃ z ∈ A, dist x (j z : Completion M) < ε

/-- Pointwise convergence on the regular pairs suffices. No continuity
of the maps obtained by choosing a nearby net point is required. -/
def nativeHeatSegmentsContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (G : Set X) (j : G → M)
    {Q : Type*} [MetricSpace Q] (p : X → Q) : Prop :=
  Function.Surjective p → LipschitzWith 1 p → ∀ T : ℝ, nativeCommonHeatNets S G j T →
    (∀ x y : G, Tendsto (fun r => riemannianEDistOf (S.family.metric r) (j x) (j y))
      (𝓝[<] T) (𝓝 (edist (p x) (p y)))) →
    CompactSpace Q ∧ ∀ x y : Q, ∃ γ : ℝ → Q, LipschitzWith 1 γ ∧
      γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ s ∈ Icc (0 : ℝ) (dist x y), ∀ t ∈ Icc (0 : ℝ) (dist x y),
        dist (γ s) (γ t) = |s - t|

variable {Q : Type*} [MetricSpace Q]
local notation "I₀" => Icc (0 : ℝ) 1

private lemma net_segment {Z A : Type*} [MetricSpace Z] (α : A → Z) (β : A → Q)
    (x y : Q) {ε : ℝ} (hnear : ∀ u, ∃ z, dist u (α z) < ε)
    (hcover : ∀ v, ∃ z, dist v (β z) < ε)
    (hclose : ∀ z w, |dist (α z) (α w) - dist (β z) (β w)| < ε)
    (hgeo : ∀ p q : Z, ∃ F : I₀ → Z, Continuous F ∧
      F ⟨0, by norm_num⟩ = p ∧ F ⟨1, by norm_num⟩ = q ∧
      ∀ s t, dist (F s) (F t) = dist p q * dist s t) :
    ∃ (f : I₀ → Q) (L : ℝ), |L - dist x y| ≤ 3 * ε ∧
      dist (f ⟨0, by norm_num⟩) x ≤ 3 * ε ∧ dist (f ⟨1, by norm_num⟩) y ≤ 3 * ε ∧
      ∀ s t, |dist (f s) (f t) - L * dist s t| ≤ 3 * ε := by
  choose c hc using hnear
  obtain ⟨u, hu⟩ := hcover x
  obtain ⟨v, hv⟩ := hcover y
  obtain ⟨F, _, h0, h1, hF⟩ := hgeo (α u) (α v)
  have hend (w : Q) (z : A) (hw : dist w (β z) < ε) :
      dist (β (c (α z))) w ≤ 3 * ε := by
    have hh := (abs_lt.mp (hclose z (c (α z)))).1
    rw [dist_comm _ w]
    linarith only [hw, hc (α z), hh, dist_triangle w (β z) (β (c (α z)))]
  refine ⟨fun t => β (c (F t)), dist (α u) (α v), ?_, ?_, ?_, ?_⟩
  · rw [← Real.dist_eq]
    have hh := dist_dist_dist_le x y (β u) (β v)
    have hb := hclose u v
    rw [← Real.dist_eq] at hb
    rw [dist_comm (dist x y)] at hh
    linarith only [hu, hv, hh, hb,
      dist_triangle (dist (α u) (α v)) (dist (β u) (β v)) (dist x y)]
  · simp only [h0]
    exact hend x u hu
  · simp only [h1]
    exact hend y v hv
  · intro s t
    rw [← hF s t, ← Real.dist_eq]
    have hh := dist_dist_dist_le (F s) (F t) (α (c (F s))) (α (c (F t)))
    have hb := hclose (c (F s)) (c (F t))
    rw [← Real.dist_eq] at hb
    rw [dist_comm]
    linarith only [hc (F s), hc (F t), hh, hb,
      dist_triangle (dist (F s) (F t)) (dist (α (c (F s))) (α (c (F t))))
        (dist (β (c (F s))) (β (c (F t))))]

omit [CompactSpace X] in
private lemma regular_segment {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (G : Set X) (j : G → M) (p : X → Q)
    (hp : Function.Surjective p) (hl : LipschitzWith 1 p)
    {T : ℝ} (hn : nativeCommonHeatNets S G j T)
    (hd : ∀ x y : G, Tendsto (fun r => riemannianEDistOf (S.family.metric r) (j x) (j y))
      (𝓝[<] T) (𝓝 (edist (p x) (p y)))) (x y : Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ (f : I₀ → Q) (L : ℝ), |L - dist x y| ≤ 3 * ε ∧
      dist (f ⟨0, by norm_num⟩) x ≤ 3 * ε ∧ dist (f ⟨1, by norm_num⟩) y ≤ 3 * ε ∧
      ∀ s t, |dist (f s) (f t) - L * dist s t| ≤ 3 * ε := by
  obtain ⟨A, hA, ha⟩ := hn ε hε
  have hm : ∀ᶠ t in 𝓝[<] T, ∀ z ∈ A, ∀ w ∈ A,
      |(riemannianEDistOf (S.family.metric t) (j z) (j w)).toReal -
        dist (p z) (p w)| < ε := by
    refine (eventually_all_finset A).mpr fun z _ => (eventually_all_finset A).mpr fun w _ => ?_
    have h := (ENNReal.tendsto_toReal (edist_ne_top _ _)).comp (hd z w)
    rw [← dist_edist] at h
    exact Metric.tendsto_nhds.mp h ε hε
  obtain ⟨r, hr, he⟩ := (ha.and hm).exists
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace M := (S.family.metric r).toPseudoMetricSpace
  let α : A → Completion M := fun z => j z.val
  let β : A → Q := fun z => p z.val
  refine net_segment α β x y ?_ ?_ ?_
    (exists_metric_segment_intrinsic_completion (S.family.metric r) hr.1)
  · intro u
    obtain ⟨z, hz, hu⟩ := hr.2 u
    exact ⟨⟨z, hz⟩, hu⟩
  · intro v
    obtain ⟨w, rfl⟩ := hp v
    obtain ⟨z, hz, hw⟩ := hA w
    have h : dist (p w) (p z) ≤ dist w (z : X) := by simpa using hl.dist_le_mul w z
    exact ⟨⟨z, hz⟩, h.trans_lt hw⟩
  · intro z w
    change |dist (j z.val : Completion M) (j w.val : Completion M) - _| < ε
    rw [dist_edist, Completion.edist_eq, (S.family.metric r).toPseudoMetricSpace_edist]
    exact he z.val z.property w.val w.property

/-- Limit the proper lengths separately. The compiled compact segment
lemma uses one cluster point for all interval parameters. -/
theorem native_heat_segments {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (G : Set X) (j : G → M)
    {Q : Type*} [MetricSpace Q] (p : X → Q) : nativeHeatSegmentsContract S G j p := by
  intro hp hl T hn hd
  have hc : CompactSpace Q := hp.compactSpace hl.continuous
  refine ⟨hc, ?_⟩
  intro x y
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have he0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Tendsto (fun n => 3 * ε n) atTop (𝓝 0) := by simpa using he0.const_mul 3
  choose f L hL h0 h1 hdist using fun n => regular_segment S G j p hp hl hn hd x y (ε n) (he n)
  have hLf : Tendsto L atTop (𝓝 (dist x y)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact hL n) hlim
  obtain ⟨F, _, hf, hg, hh⟩ := Metric.exists_metric_segment_of_compact_approximate_segments
    f hlim hLf (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) h0 hlim))
    (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) h1 hlim)) hdist
  exact Metric.exists_fitted_curve_of_interval_segment F hf hg hh

end DifferentialGeometry.PDE.RicciFlow
end

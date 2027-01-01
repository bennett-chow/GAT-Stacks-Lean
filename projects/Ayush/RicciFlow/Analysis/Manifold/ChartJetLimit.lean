/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetObservation
import Mathlib.Order.Filter.Finite

/-!
# Finite assembly of actual uniform chart-jet limits

Convergence on each compact parameter/core product gives uniform convergence
of the finite observation norm. The target fields are the actual jets of the
same functions; no completion or compatibility assertion is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- Uniform convergence of finitely many actual chart jets gives uniform
convergence in the finite observation norm over the same compact parameter set.
The regularity hypotheses concern the actual output functions. -/
theorem eventually_finiteChartJetObservation_norm_sub_lt
    {ι P A : Type*} [Fintype ι] [TopologicalSpace P] [CompactSpace P]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) [IsManifold I m M]
    {l : Filter A} (T : A → P → M → ℝ)
    (hT : ∀ a p, ContMDiff I 𝓘(ℝ, ℝ) m (T a p))
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ)
    (hjets : ∀ i, ∀ q : Fin (m + 1),
      ∃ F : A → C(P × (K i).carrier, E [×q.val]→L[ℝ] ℝ),
      ∃ G : C(P × (K i).carrier, E [×q.val]→L[ℝ] ℝ),
        (∀ a px, F a px = iteratedFDeriv ℝ q.val
          (T a px.1 ∘ (extChartAt I (K i).center).symm) px.2.val) ∧
        (∀ px, G px = iteratedFDeriv ℝ q.val
          (φ ∘ (extChartAt I (K i).center).symm) px.2.val) ∧
        Tendsto F l (𝓝 G)) :
    ∀ ε > 0, ∀ᶠ a in l, ∀ p,
      ‖finiteChartJetObservation K m (T a p) (hT a p) -
        finiteChartJetObservation K m φ hφ‖ < ε := by
  classical
  choose F G hF hG hlim using hjets
  intro ε hε
  have he : 0 < ε / 2 := half_pos hε
  have hevent : ∀ᶠ a in l, ∀ i q, ‖F i q a - G i q‖ < ε / 2 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro q
    have ht : ∀ᶠ a in l, dist (F i q a) (G i q) < ε / 2 :=
      Metric.tendsto_nhds.mp (hlim i q) (ε / 2) he
    filter_upwards [ht] with a ha
    have heq := @dist_eq_norm
      C(P × (K i).carrier, E [×q.val]→L[ℝ] ℝ) inferInstance (F i q a) (G i q)
    exact heq ▸ ha
  filter_upwards [hevent] with a ha p
  apply lt_of_le_of_lt ?_ (half_lt_self hε)
  apply (pi_norm_le_iff_of_nonneg he.le).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg he.le).mpr
  intro q
  apply (ContinuousMap.norm_le _ he.le).mpr
  intro x
  have hb := (F i q a - G i q).norm_coe_le_norm (p, x)
  change ‖iteratedFDeriv ℝ q.val (T a p ∘ (extChartAt I (K i).center).symm) x.val -
    iteratedFDeriv ℝ q.val (φ ∘ (extChartAt I (K i).center).symm) x.val‖ ≤ ε / 2
  rw [← hF i q a (p, x), ← hG i q (p, x)]
  exact hb.trans (ha i q).le

end ChartedSpace

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothPostcomposition
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothPair
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # `C^∞` convergence of `-log G_i - c_i`

* `mapCPConvergenceOn_const_seq_real`: convergent real constants converge in every `C^p`.
* `mapCInfConvergenceOnCompacts_neg_log_sub_const`: if `G_i → v` in `C^∞` on compacta of an
  open set `U`, the `G_i` are eventually smooth on `U`, `v` is smooth and positive on `U` and
  `c_i → c₀`, then `-log G_i - c_i → -log v - c₀` in `C^∞` on compacta of `U`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus.Compactness
open DifferentialGeometry.CheegerGromovCompactness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Convergent real constants converge in `C^p` on every set. -/
theorem mapCPConvergenceOn_const_seq_real {K : Set V} {p : ℕ} {c : ℕ → ℝ} {c₀ : ℝ}
    (hc : Tendsto c atTop (𝓝 c₀)) :
    MapCPConvergenceOn K p (fun i (_ : V) => c i) (fun _ => c₀) := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hc ε hε)
  refine ⟨k0, fun k hk r _ x _ => ?_⟩
  unfold mapDerivNorm
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [norm_iteratedFDeriv_zero, ← dist_eq_norm]
    exact (hk0 k hk).le
  · rw [iteratedFDeriv_const_of_ne hr.ne' (c k - c₀)]
    simp only [Pi.zero_apply, norm_zero]
    exact hε.le

/-- **`-log G_i - c_i → -log v - c₀`** in `C^∞` on compacta of `U`. -/
theorem mapCInfConvergenceOnCompacts_neg_log_sub_const [LocallyCompactSpace V] {U : Set V}
    (hU : IsOpen U)
    {G : ℕ → V → ℝ} {v : V → ℝ} {c : ℕ → ℝ} {c₀ : ℝ}
    (hconv : MapCInfConvergenceOnCompacts U G v) (hG : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (G i) U)
    (hv : ContDiffOn ℝ ∞ v U) (hvpos : ∀ x ∈ U, 0 < v x) (hc : Tendsto c atTop (𝓝 c₀)) :
    MapCInfConvergenceOnCompacts U (fun i x => -Real.log (G i x) - c i)
      (fun x => -Real.log (v x) - c₀) := by
  have hcU : MapCInfConvergenceOnCompacts U (fun i (_ : V) => c i) (fun _ => c₀) :=
    fun _ _ _ _ => mapCPConvergenceOn_const_seq_real hc
  have hpair := mapCInfConvergenceOnCompacts_prodMk_of_eventually_smooth hU
    (fun i (_ : V) => c i) (fun _ => c₀) G v hcU hconv
    (Eventually.of_forall fun _ => contDiffOn_const) contDiffOn_const hG hv
  have hA : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => -Real.log q.2 - q.1) (univ ×ˢ Ioi 0) := by
    refine ((Real.contDiffOn_log.comp contDiff_snd.contDiffOn ?_).neg).sub
      contDiff_fst.contDiffOn
    intro q hq
    exact mem_compl_singleton_iff.2 (ne_of_gt hq.2)
  exact mapCInfConvergenceOnCompacts_postcomp_of_limit_mapsTo hU (isOpen_univ.prod isOpen_Ioi)
    (fun i x => (c i, G i x)) (fun x => (c₀, v x)) (fun q : ℝ × ℝ => -Real.log q.2 - q.1) hpair
    (hG.mono fun _ h => contDiffOn_const.prodMk h) (contDiffOn_const.prodMk hv) hA
    (fun x hx => ⟨mem_univ _, hvpos x hx⟩)

end RicciFlow.Analysis.Calculus.Compactness

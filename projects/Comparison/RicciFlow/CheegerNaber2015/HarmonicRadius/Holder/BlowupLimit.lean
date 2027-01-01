/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.Normalization
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # A nonaffine entire first-jet limit from a diverging Hölder seminorm -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open Analysis.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def FirstJetNormalization.function {u : ℕ → E → ℝ} {S : Set E} {α : ℝ≥0}
    (H : FirstJetNormalization u S α) (s : ℕ) : E → ℝ :=
  firstJetBlowup (u (H.index s)) (H.center s) (H.radius s) (H.factor s)

theorem FirstJetNormalization.exists_nonaffine_limit {u : ℕ → E → ℝ} {S : Set E} {α : ℝ≥0}
    (H : FirstJetNormalization u S α) (hu : ∀ s, ContDiff ℝ ∞ (u s)) (hα : 0 < α) :
    ∃ (σ : ℕ → ℕ) (w : E → ℝ), StrictMono σ ∧ ContDiff ℝ 1 w ∧
      HolderWith 1 α (fderiv ℝ w) ∧ (¬ ∀ x, fderiv ℝ w x = fderiv ℝ w 0) ∧
      ∀ K : Set E, IsCompact K →
        TendstoUniformlyOn (fun t => fderiv ℝ (H.function (σ t))) (fderiv ℝ w) atTop K := by
  let f := H.function
  have hfs (s) : ContDiff ℝ ∞ (f s) := contDiff_firstJetBlowup (hu _) _ _ _
  have hf0 (s) : f s 0 = 0 := firstJetBlowup_zero ..
  have hD0 (s) : fderiv ℝ (f s) 0 = 0 := by
    change fderiv ℝ (firstJetBlowup _ _ _ _) 0 = _
    rw [fderiv_firstJetBlowup _ (H.radius_pos s).ne' _ _ ((hu _).differentiable (by simp) _)]
    simp [zoom]
  have hD (s) (x : E) : ‖fderiv ℝ (f s) x‖ ≤ ‖x‖ ^ (α : ℝ) := by
    have hh : HolderWith 1 α (fderiv ℝ (f s)) := H.normalized s
    simpa only [hD0, NNReal.coe_one, one_mul, dist_zero_right] using hh.dist_le x 0
  have hLip (R : ℝ) (s) : LipschitzOnWith (Real.toNNReal (R ^ (α : ℝ))) (f s) (closedBall 0 R) := by
    apply (convex_closedBall (0 : E) R).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => (hfs s).differentiable (by simp) x)
    intro x hx
    apply NNReal.coe_le_coe.mp
    exact (hD s x).trans ((Real.rpow_le_rpow (norm_nonneg _) (mem_closedBall_zero_iff.mp hx)
      α.coe_nonneg).trans (Real.le_coe_toNNReal _))
  have hloc (K : Set E) (hK : IsCompact K) :
      ∃ C : ℝ≥0, ∀ s, HolderOnWith C 1 (f s) K := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
    exact ⟨_, fun s => ((hLip R s).mono hR).holderOnWith⟩
  have hb (x : E) : ∃ M : ℝ, ∀ s, ‖f s x‖ ≤ M := by
    refine ⟨Real.toNNReal (‖x‖ ^ (α : ℝ)) * ‖x‖, fun s => ?_⟩
    have h := (hLip ‖x‖ s).dist_le_mul x (mem_closedBall_zero_iff.mpr le_rfl)
      0 (mem_closedBall_self (norm_nonneg x))
    simpa only [hf0, dist_zero_right] using h
  obtain ⟨σ, w, hσ, _, hconv⟩ :=
    arzela_ascoli_subseq_tendsto_locally_uniformly_of_locally_holderOnWith f zero_lt_one hloc hb
  obtain ⟨τ, D, hτ, hDc, hDconv⟩ :=
    arzela_ascoli_subseq_tendsto_locally_uniformly_of_holderWith (fun s => fderiv ℝ (f (σ s)))
      hα (fun s => H.normalized (σ s)) (fun x => ⟨_, fun s => hD (σ s) x⟩)
  have hcw (x : E) : Tendsto (fun s => f (σ (τ s)) x) atTop (𝓝 (w x)) :=
    ((hconv {x} (isCompact_singleton)).tendsto_at (mem_singleton x)).comp hτ.tendsto_atTop
  have hcD (x : E) : Tendsto (fun s => fderiv ℝ (f (σ (τ s))) x) atTop (𝓝 (D x)) :=
    (hDconv {x} (isCompact_singleton)).tendsto_at (mem_singleton x)
  have hDloc := tendstoLocallyUniformly_iff_forall_isCompact.mpr hDconv
  have hdw (x : E) : HasFDerivAt w (D x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ (tendstoLocallyUniformlyOn_univ.mpr hDloc)
      (fun s y _ => ((hfs (σ (τ s))).differentiable (by simp) y).hasFDerivAt)
      (fun z _ => hcw z) (mem_univ x)
  have hweq : fderiv ℝ w = D := funext fun x => (hdw x).fderiv
  have hnon : ¬ ∀ x, D x = D 0 := by
    intro hall
    have h00 : D 0 = 0 := tendsto_nhds_unique (hcD 0)
      ((tendsto_congr' (Eventually.of_forall fun s => hD0 (σ (τ s)))).mpr tendsto_const_nhds)
    have hball := hDconv (closedBall 0 1) (isCompact_closedBall ..)
    obtain ⟨s, hs⟩ := (Metric.tendstoUniformlyOn_iff.mp hball (1 / 3) (by norm_num)).exists
    let z := H.direction (σ (τ s))
    have hz : z ∈ closedBall 0 1 := mem_closedBall_zero_iff.mpr (H.direction_norm _).le
    have hclose := hs z hz
    rw [hall z, h00, dist_zero_left] at hclose
    exact (not_lt_of_ge (le_of_lt (show (1 / 3 : ℝ) < 1 / 2 by norm_num)))
      ((show 1 / 2 < ‖fderiv ℝ (f (σ (τ s))) z‖ from H.oscillation _).trans hclose)
  refine ⟨σ ∘ τ, w, hσ.comp hτ, contDiff_one_iff_fderiv.mpr
    ⟨fun x => (hdw x).differentiableAt, hweq ▸ hDc⟩, ?_, hweq ▸ hnon, hweq ▸ hDconv⟩
  rw [hweq, holderWith_iff_dist_bound]
  intro x y
  exact le_of_tendsto_of_tendsto' ((hcD x).dist (hcD y)) tendsto_const_nhds
    (fun s => (H.normalized (σ (τ s))).dist_le x y)

end DifferentialGeometry.HarmonicRadius

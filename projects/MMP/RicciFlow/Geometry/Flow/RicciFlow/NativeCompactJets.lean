/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativePoissonCharts

/-! # Smooth data on relatively compact charts -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Smoothness at the closure supplies all the needed bounds,
simultaneously for every chart in a finite family. -/
def nativeCompactJetsContract : Prop :=
  ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {N : ℕ}
    (k : ℕ) (U : Fin N → Set E) (f : Fin N → E → F),
    (∀ i, IsOpen (U i)) → (∀ i, IsCompact (closure (U i))) →
    (∀ i, ∀ y ∈ closure (U i), ContDiffAt ℝ ∞ (f i) y) →
      ∀ᶠ C : ℝ in atTop, ∀ i, nativeJetBound (U i) C k (f i)

open private jet_zero jet_congr from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

private theorem jet_contract {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} (hu : IsOpen U) (T : F →L[ℝ] G) (hT : ∀ z, ‖T z‖ ≤ ‖z‖)
    {f : E → F} {k : ℕ} {C : ℝ} (hf : nativeJetBound U C k f) :
    nativeJetBound U C k (T ∘ f) := by
  induction k generalizing f with
  | zero =>
    refine ⟨fun x hx => T.contDiff.contDiffAt.comp x (hf.1 x hx),
      fun x hx => (hT _).trans (hf.2.1 x hx), ?_⟩
    intro x hx y hy
    simp only [Function.comp_apply, ← map_sub]
    exact (hT _).trans (hf.2.2 x hx y hy)
  | succ k ih =>
    refine ⟨ih hf.1, fun v hv => jet_congr hu (ih (hf.2 v hv)) ?_⟩
    intro x hx
    have h₀ := jet_zero hf
    dsimp only
    rw [fderiv_comp x T.differentiableAt ((h₀.1 x hx).differentiableAt (by simp)),
      T.fderiv]
    rfl

private theorem jet_compact_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hk : IsCompact (closure U)) {f : E → F}
    (hf : ∀ x ∈ closure U, ContDiffAt ℝ ∞ f x) :
    ∀ᶠ C : ℝ in atTop, nativeJetBound U C 0 f := by
  have hl : LocallyLipschitzOn (closure U) f := by
    intro x hx
    obtain ⟨a, V, hv, hb⟩ := ((hf x hx).of_le (by simp : 1 ≤ (∞ : ℕ∞ω))).exists_lipschitzOnWith
    exact ⟨a, V, mem_nhdsWithin_of_mem_nhds hv, hb⟩
  obtain ⟨L, hL⟩ := hl.exists_lipschitzOnWith_of_compact hk
  obtain ⟨D, hD⟩ := hk.exists_bound_of_continuousOn hl.continuousOn
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop (D + D),
    eventually_ge_atTop (L : ℝ)] with C h₁ h₂ h₃
  refine ⟨fun x hx => hf x (subset_closure hx),
    fun x hx => (hD x (subset_closure hx)).trans h₁, ?_⟩
  intro x hx y hy
  have hc := L.coe_nonneg.trans h₃
  rcases le_total ‖x - y‖ 1 with h | h
  · have hd := hL.dist_le_mul x (subset_closure hx) y (subset_closure hy)
    rw [dist_eq_norm, dist_eq_norm] at hd
    exact hd.trans (mul_le_mul h₃ (Real.le_sqrt_self_iff.mpr h) (norm_nonneg _) hc)
  · have hs : 1 ≤ Real.sqrt ‖x - y‖ := by simpa using Real.sqrt_le_sqrt h
    exact (norm_sub_le _ _).trans ((add_le_add (hD x (subset_closure hx))
      (hD y (subset_closure hy))).trans (h₂.trans (le_mul_of_one_le_right hc hs)))

universe u v

private theorem jet_compact_one {E : Type u} {F : Type (max u v)}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hu : IsOpen U) (hk : IsCompact (closure U)) (k : ℕ)
    {f : E → F} (hf : ∀ x ∈ closure U, ContDiffAt ℝ ∞ f x) :
    ∀ᶠ C : ℝ in atTop, nativeJetBound U C k f := by
  induction k generalizing F with
  | zero => exact jet_compact_zero hk hf
  | succ k ih =>
    have hd : ∀ x ∈ closure U, ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
      fun x hx => (hf x hx).fderiv_right (by simp)
    filter_upwards [ih hf, ih hd] with C h h'
    refine ⟨h, fun w hw => ?_⟩
    exact jet_contract hu (ContinuousLinearMap.apply ℝ F w)
      (fun T => (T.le_opNorm_of_le hw).trans (mul_one _).le) h'

/-- Smooth functions on relatively compact charts have one common
bound at any fixed order on a finite cover. -/
theorem native_compact_jets : nativeCompactJetsContract := by
  intro E F _ _ _ _ N k U f hu hk hf
  refine eventually_all.mpr fun i => ?_
  have hs : ∀ x ∈ closure (U i), ContDiffAt ℝ ∞ (fun x => ((0 : E), f i x)) x :=
    fun x hx => contDiffAt_const.prodMk (hf i x hx)
  filter_upwards [jet_compact_one (hu i) (hk i) k hs] with C h
  exact jet_contract (hu i) (ContinuousLinearMap.snd ℝ E F) (fun _ => le_max_right _ _) h

end DifferentialGeometry.PDE.RicciFlow
end

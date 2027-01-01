/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativeDeterminantQuadratic

/-! # Uniform bounds for smooth functions of chart data -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Uniform bounds through order k on an open chart, using arbitrary
constant unit-ball directions. At each order include the supremum
and the half-Hölder seminorm. -/
def nativeJetBound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (C : ℝ) :
    ℕ → (E → F) → Prop
  | 0, f => (∀ x ∈ U, ContDiffAt ℝ ∞ f x) ∧ (∀ x ∈ U, ‖f x‖ ≤ C) ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ C * Real.sqrt ‖x - y‖
  | k + 1, f => nativeJetBound U C k f ∧
      ∀ v : E, ‖v‖ ≤ 1 → nativeJetBound U C k (fun x => fderiv ℝ f x v)

/-- The bound is chosen before the chart, its map and all directions. -/
def nativeJetCompositionContract : Prop :=
  ∀ (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    ∀ (k : ℕ) (K : Set F) (Φ : F → ℝ) (L : ℝ), IsCompact K →
    (∀ z ∈ K, ContDiffAt ℝ ∞ Φ z) → 0 ≤ L →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : Set E, IsOpen U → ∀ f : E → F,
      MapsTo f U K → nativeJetBound U L k f → nativeJetBound U C k (Φ ∘ f)

section Bounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {C D : ℝ} {k : ℕ}

private theorem jet_zero {f : E → F} (hf : nativeJetBound U C k f) :
    nativeJetBound U C 0 f := by
  induction k with
  | zero => exact hf
  | succ k ih => exact ih hf.1

private theorem jet_mono {f : E → F} (hf : nativeJetBound U C k f) (hl : C ≤ D) :
    nativeJetBound U D k f := by
  induction k generalizing f with
  | zero =>
    exact ⟨hf.1, fun x hx => (hf.2.1 x hx).trans hl, fun x hx y hy =>
      (hf.2.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _))⟩
  | succ k ih => exact ⟨ih hf.1, fun v hv => ih (hf.2 v hv)⟩

private theorem jet_congr {f g : E → F} (hu : IsOpen U)
    (hf : nativeJetBound U C k f) (h : EqOn f g U) : nativeJetBound U C k g := by
  have he (x) (hx : x ∈ U) : f =ᶠ[𝓝 x] g :=
    eventually_of_mem (hu.mem_nhds hx) fun _ hy => h hy
  induction k generalizing f g with
  | zero =>
    refine ⟨fun x hx => (hf.1 x hx).congr_of_eventuallyEq (he x hx).symm, ?_, ?_⟩
    · intro x hx
      rw [← h hx]
      exact hf.2.1 x hx
    · intro x hx y hy
      rw [← h hx, ← h hy]
      exact hf.2.2 x hx y hy
  | succ k ih =>
    refine ⟨ih hf.1 h he, fun v hv => ih (hf.2 v hv) ?_ ?_⟩
    · intro x hx
      dsimp only
      rw [(he x hx).fderiv_eq (𝕜 := ℝ)]
    · intro x hx
      filter_upwards [hu.mem_nhds hx] with y hy
      rw [(he y hy).fderiv_eq (𝕜 := ℝ)]

private theorem jet_prod {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} (hu : IsOpen U)
    (hf : nativeJetBound U C k f) (hg : nativeJetBound U C k g) :
    nativeJetBound U C k (fun x => (f x, g x)) := by
  induction k generalizing f g with
  | zero =>
    refine ⟨fun x hx => (hf.1 x hx).prodMk (hg.1 x hx), ?_, ?_⟩
    · exact fun x hx => max_le (hf.2.1 x hx) (hg.2.1 x hx)
    · exact fun x hx y hy => max_le (hf.2.2 x hx y hy) (hg.2.2 x hx y hy)
  | succ k ih =>
    refine ⟨ih hf.1 hg.1, fun v hv => jet_congr hu (ih (hf.2 v hv) (hg.2 v hv)) ?_⟩
    intro x hx
    have df := ((jet_zero hf).1 x hx).differentiableAt (by simp)
    have dg := ((jet_zero hg).1 x hx).differentiableAt (by simp)
    dsimp only
    rw [df.fderiv_prodMk dg]
    rfl

end Bounds

/-- Iterate the tangent map, retaining a compact set of inputs at every order. -/
theorem native_jet_composition : nativeJetCompositionContract := by
  intro E F _ _ _ _ _ k
  induction k generalizing F with
  | zero =>
    intro K Φ L hK hΦ hL
    have hl : LocallyLipschitzOn K Φ := by
      intro z hz
      obtain ⟨a, V, hv, hb⟩ := ((hΦ z hz).of_le (by simp : 1 ≤ (∞ : ℕ∞ω))).exists_lipschitzOnWith
      exact ⟨a, V, mem_nhdsWithin_of_mem_nhds hv, hb⟩
    obtain ⟨a, ha⟩ := hl.exists_lipschitzOnWith_of_compact hK
    obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn hl.continuousOn
    refine ⟨max b (a * L), le_max_of_le_right (mul_nonneg a.coe_nonneg hL), ?_⟩
    intro U _ f hm hf
    refine ⟨fun x hx => (hΦ (f x) (hm hx)).comp x (hf.1 x hx),
      fun x hx => le_max_of_le_left (hb (f x) (hm hx)), ?_⟩
    intro x hx y hy
    have hd := ha.dist_le_mul _ (hm hx) _ (hm hy)
    rw [dist_eq_norm, dist_eq_norm] at hd
    refine hd.trans ((mul_le_mul_of_nonneg_left (hf.2.2 x hx y hy) a.coe_nonneg).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  | succ k ih =>
    intro K Φ L hK hΦ hL
    let S := K ×ˢ Metric.closedBall (0 : F) L
    let Ψ (z : F × F) := fderiv ℝ Φ z.1 z.2
    have hS : IsCompact S := hK.prod (isCompact_closedBall _ _)
    have hΨ : ∀ z ∈ S, ContDiffAt ℝ ∞ Ψ z := by
      intro z hz
      have hd : ContDiffAt ℝ ∞ (fderiv ℝ Φ) z.1 := (hΦ z.1 hz.1).fderiv_right (by simp)
      exact (hd.comp z contDiffAt_fst).clm_apply contDiffAt_snd
    obtain ⟨a, ha, h₁⟩ := ih F K Φ L hK hΦ hL
    obtain ⟨b, _, h₂⟩ := ih (F × F) S Ψ L hS hΨ hL
    refine ⟨max a b, le_max_of_le_left ha, ?_⟩
    intro U hu f hm hf
    refine ⟨jet_mono (h₁ U hu f hm hf.1) (le_max_left _ _), ?_⟩
    intro v hv
    let g (x : E) := (f x, fderiv ℝ f x v)
    have hg : MapsTo g U S := by
      intro x hx
      refine ⟨hm hx, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (jet_zero (hf.2 v hv)).2.1 x hx
    refine jet_mono (jet_congr hu (h₂ U hu g hg (jet_prod hu hf.1 (hf.2 v hv))) ?_)
      (le_max_right _ _)
    intro x hx
    have df := ((jet_zero hf).1 x hx).differentiableAt (by simp)
    have dp := (hΦ _ (hm hx)).differentiableAt (by simp)
    dsimp only
    rw [fderiv_comp x dp df]
    rfl

end DifferentialGeometry.PDE.RicciFlow
end

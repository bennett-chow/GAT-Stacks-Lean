/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativeGramFrame

/-! # Chart control for the finite path -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Chart bounds on the same scalar function at every point of the cover. -/
def nativeCoverJets {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (U : Fin N → Set E) (p : Fin N → E → M) (f : M → ℝ) (e : ℝ) : Prop :=
  ∀ i, nativeJetBound (U i) e 3 (f ∘ p i)

/-- A small tracking error gives a lower density bound and
a uniform chart bound for the current density. -/
def nativePoissonChartsContract : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (U : Fin N → Set E) (p : Fin N → E → M),
    (∀ i, IsOpen (U i)) → (∀ x, ∃ i y, y ∈ U i ∧ p i y = x) →
    let R := nativeCoverJets U p
    R 0 0 ∧ (∀ f a g b, R f a → R g b → R (f + g) (a + b)) ∧
    (∀ f e, R f e → ∀ x, |f x| ≤ e) ∧
    ∀ (A B G : M → ℝ) (S β t e : ℝ), (∀ x, β ≤ A x ∧ β ≤ B x) →
      R A S → R B S → t ∈ Icc (0 : ℝ) 1 → e ≤ min 1 (β / 2) →
      R (fun x => G x - (A x + t * (B x - A x))) e →
      (∀ x, β / 2 ≤ G x) ∧ R G (S + 1)

open private jet_congr jet_zero jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

private theorem jet_null {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hu : IsOpen U) (k : ℕ) : nativeJetBound U 0 k (fun _ => (0 : ℝ)) := by
  induction k with
  | zero => exact ⟨fun _ _ => contDiffAt_const, by simp, by simp⟩
  | succ k ih =>
    refine ⟨ih, fun _ _ => jet_congr hu ih ?_⟩
    intro x _
    simp

private theorem jet_plus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hu : IsOpen U) {a b : ℝ} {k : ℕ} {f g : E → ℝ}
    (hf : nativeJetBound U a k f) (hg : nativeJetBound U b k g) :
    nativeJetBound U (a + b) k (fun x => f x + g x) := by
  induction k generalizing f g with
  | zero =>
    refine ⟨fun x hx => (hf.1 x hx).add (hg.1 x hx), fun x hx =>
      (norm_add_le _ _).trans (add_le_add (hf.2.1 x hx) (hg.2.1 x hx)), ?_⟩
    intro x hx y hy
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf.2.2 x hx y hy) (hg.2.2 x hx y hy))
  | succ k ih =>
    refine ⟨ih hf.1 hg.1, fun v hv => jet_congr hu (ih (hf.2 v hv) (hg.2 v hv)) ?_⟩
    intro x hx
    have df := ((jet_zero hf).1 x hx).differentiableAt (by simp)
    have dg := ((jet_zero hg).1 x hx).differentiableAt (by simp)
    change _ = fderiv ℝ (f + g) x v
    rw [(df.hasFDerivAt.add dg.hasFDerivAt).fderiv]
    rfl

private theorem jet_times {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {a C : ℝ} {k : ℕ} {f : E → ℝ} (hu : IsOpen U)
    (ha : 0 ≤ a) (hf : nativeJetBound U C k f) :
    nativeJetBound U (C * a) k (fun x => a * f x) := by
  induction k generalizing f with
  | zero =>
    refine ⟨fun x hx => contDiffAt_const.mul (hf.1 x hx), ?_, ?_⟩
    · intro x hx
      rw [norm_mul, Real.norm_eq_abs a, abs_of_nonneg ha, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hf.2.1 x hx) ha
    · intro x hx y hy
      rw [← mul_sub, norm_mul, Real.norm_eq_abs a, abs_of_nonneg ha, mul_comm C, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf.2.2 x hx y hy) ha
  | succ k ih =>
    refine ⟨ih hf.1, fun v hv => jet_congr hu (ih (hf.2 v hv)) ?_⟩
    intro x hx
    have hd := ((jet_zero hf).1 x hx).differentiableAt (by simp)
    dsimp only
    rw [(hd.hasFDerivAt.const_mul a).fderiv]
    rfl

/-- Use only the tracking error, with no assumed bound on a future metric. -/
theorem native_poisson_charts : nativePoissonChartsContract := by
  intro E M _ _ N U p hu hp R
  have hsup (f : M → ℝ) (e : ℝ) (hf : R f e) (x : M) : |f x| ≤ e := by
    obtain ⟨i, y, hy, rfl⟩ := hp x
    rw [← Real.norm_eq_abs]
    exact (jet_zero (hf i)).2.1 y hy
  refine ⟨fun i => jet_null (hu i) 3, fun _ _ _ _ hf hg i =>
    jet_plus (hu i) (hf i) (hg i), hsup, ?_⟩
  intro A B G S β t e hβ hA hB ht he herr
  have ht' := sub_nonneg.mpr ht.2
  constructor
  · intro x
    have hx := (abs_le.mp (hsup _ _ herr x)).1
    have h₁ := mul_le_mul_of_nonneg_left (hβ x).1 ht'
    have h₂ := mul_le_mul_of_nonneg_left (hβ x).2 ht.1
    linarith only [h₁, h₂, hx, (le_min_iff.mp he).2]
  · intro i
    have hj := jet_plus (hu i) (jet_plus (hu i)
      (jet_times (hu i) ht' (hA i)) (jet_times (hu i) ht.1 (hB i))) (herr i)
    refine jet_mono (jet_congr (hu i) hj ?_) ?_
    · intro y _
      simp only [Function.comp_apply]
      ring
    · linarith only [(le_min_iff.mp he).1]

end DifferentialGeometry.PDE.RicciFlow
end

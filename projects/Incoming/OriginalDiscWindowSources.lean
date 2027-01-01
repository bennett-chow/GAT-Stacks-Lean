/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscWindow
import OriginalDiscConstantsSources

/-! # Area regularity up to the moving radial boundary -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- No continuity in the index of the chosen representative is
required. The chosen local inverse is used only in the last clause. -/
def nativeDiscAreaContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : X → ℝ) (y : X → E) (f : X → ℝ → E → ℝ) (b F : ℝ),
    nativeDiscBranches R y f b F →
    let V := fun t x (v : E) => nativeDiscMean (fun z : ℂ => f x t (y x + z • v)) - f x t (y x)
    ContinuousOn (fun p : ℝ × X × E => V p.1 p.2.1 p.2.2)
      {p | p.1 ∈ Icc 0 b ∧ ‖p.2.2‖ ≤ R p.2.1} ∧
    (∀ t x, V t x 0 = 0) ∧
    (∀ t ∈ Icc 0 b, ∀ x v, ‖v‖ ≤ R x → V t x v ≤ 2 * F) ∧
    ∀ I : X → E → X, (∀ x, ContinuousAt (I x) (y x) ∧ I x (y x) = x ∧
      ∀ᶠ w in 𝓝 (y x), y (I x w) = w) →
    ∀ t ∈ Ioc 0 b, ∀ x v, ‖v‖ < R x → ∀ᶠ p : E × E in 𝓝 (y x, v),
      ContinuousOn (fun z : ℂ => f x t (p.1 + z • p.2)) (closedBall 0 1) ∧
      ∃ (h : ℂ → ℝ) (r : ℝ), 1 < r ∧ ContDiffOn ℝ 2 h (ball 0 r) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1,
          f (I x p.1) t (y (I x p.1) + z • p.2) = f x t (p.1 + z • p.2) + h z ∧
          fderiv ℝ (fderiv ℝ h) z 1 1 + fderiv ℝ (fderiv ℝ h) z Complex.I Complex.I = 0

open private harmonic_change from OriginalDiscTransferSources

open private window_mem from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscWindow

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "D₁" => closedBall (0 : ℂ) 1

private theorem slice_continuity {Y : Type*} [TopologicalSpace Y]
    (g : Y → ℂ → ℝ) (S : Set Y) (h : ContinuousOn (Function.uncurry g) (S ×ˢ D₁))
    (p : Y) (hp : p ∈ S) : ContinuousOn (g p) D₁ :=
  h.comp (f := fun z : ℂ => (p, z)) (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hz => ⟨hp, hz⟩)

private theorem area_continuity (R : X → ℝ) (y : X → E) (f : X → ℝ → E → ℝ)
    (b F : ℝ) (h : nativeDiscBranches R y f b F) :
    let V := fun t x (v : E) => nativeDiscMean (fun z : ℂ => f x t (y x + z • v)) - f x t (y x)
    ContinuousOn (fun p : ℝ × X × E => V p.1 p.2.1 p.2.2)
      {p | p.1 ∈ Icc 0 b ∧ ‖p.2.2‖ ≤ R p.2.1} := by
  intro V p hp
  let T := {p : ℝ × X × E | p.1 ∈ Icc 0 b ∧ ‖p.2.2‖ ≤ R p.2.1}
  let x := p.2.1
  let S := {a : ℝ × X × E | a.1 ∈ Icc 0 b ∧ dist (y a.2.1) (y x) + ‖a.2.2‖ < 2 * R x}
  let g := fun (a : ℝ × X × E) (z : ℂ) => f x a.1 (y a.2.1 + z • a.2.2)
  have hg : ContinuousOn (Function.uncurry g) (S ×ˢ D₁) := (native_disc_window R y f b F h x).1
  have h₀ : ContinuousOn (fun a => g a 0) S :=
    hg.comp (f := fun a => (a, (0 : ℂ))) (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ha => ⟨ha, mem_closedBall_self zero_le_one⟩)
  have hD := (native_disc_continuity S g hg).sub h₀
  have hx : dist (y p.2.1) (y x) + ‖p.2.2‖ < 2 * R x := by
    rw [show p.2.1 = x from rfl, dist_self, zero_add]
    exact lt_of_le_of_lt hp.2 (by linarith only [h.2.1 x])
  have he : S ∈ 𝓝[T] p := by
    have ho : IsOpen {a : ℝ × X × E | dist (y a.2.1) (y x) + ‖a.2.2‖ < 2 * R x} :=
      isOpen_lt (((h.2.2.1.comp continuous_snd.fst).dist continuous_const).add
        continuous_snd.snd.norm) continuous_const
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (show p ∈ _ from hx))] with a ha h'
    exact ⟨ha.1, h'⟩
  apply ((hD p ⟨hp.1, hx⟩).mono_of_mem_nhdsWithin he).congr_of_eventuallyEq_of_mem _ hp
  have ht : Tendsto (fun a : ℝ × X × E => a.2.1) (𝓝[T] p) (𝓝 x) :=
    continuous_snd.fst.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, he, ht.eventually (h.2.2.2.2.2 x)] with a ha ha' ho
  obtain ⟨k, r, hr, hk, heq⟩ := ho a.1 ha.1 a.2.2 ha.2
  have hc := harmonic_change (fun z => f a.2.1 a.1 (y a.2.1 + z • a.2.2)) (g a) k r
    (slice_continuity g S hg a ha') hr hk heq
  simp only [zero_smul, add_zero] at hc
  simpa only [V, Pi.sub_apply, g, zero_smul, add_zero] using hc

/-- Reduce all local value estimates to the same fixed larger chart.
The center label of a representative does not enter the continuity proof. -/
theorem native_disc_area : nativeDiscAreaContract := by
  intro X E _ _ _ R y f b F h V
  refine ⟨area_continuity R y f b F h, ?_, ?_, ?_⟩
  · intro t x
    simp [V, native_disc_rules.1]
  · intro t ht x v hv
    let g := fun z : ℂ => f x t (y x + z • v)
    obtain ⟨hc, hf⟩ := (native_disc_window R y f b F h x).2 t ht v hv
    have hm := native_disc_rules.2.2.2 g (fun _ => F) hc continuousOn_const
      (fun z hz => (le_abs_self _).trans (hf z hz))
    rw [native_disc_rules.1] at hm
    have h0 : -F ≤ f x t (y x) := by
      have he : |g 0| ≤ F := hf 0 (mem_closedBall_self zero_le_one)
      simpa only [g, zero_smul, add_zero] using (abs_le.mp he).1
    change nativeDiscMean g - f x t (y x) ≤ 2 * F
    linarith only [hm, h0]
  intro I hi t ht x v hv
  obtain ⟨hc, he, hy⟩ := hi x
  have hI : Tendsto (fun p : E × E => I x p.1) (𝓝 (y x, v)) (𝓝 x) := by
    conv_rhs => rw [← he]
    exact hc.tendsto.comp (continuous_fst.tendsto (y x, v))
  have hR : ∀ᶠ p : E × E in 𝓝 (y x, v), ‖p.2‖ < R (I x p.1) :=
    Filter.Tendsto.eventually_lt continuous_snd.norm.continuousAt
      ((h.1.tendsto x).comp hI) hv
  have hdist : ∀ᶠ p : E × E in 𝓝 (y x, v), dist p.1 (y x) + ‖p.2‖ < 2 * R x := by
    apply (isOpen_lt ((continuous_fst.dist continuous_const).add continuous_snd.norm)
      continuous_const).mem_nhds
    change dist (y x) (y x) + ‖v‖ < 2 * R x
    rw [dist_self, zero_add]
    linarith only [hv, h.2.1 x]
  filter_upwards [hR, hdist, continuousAt_fst.eventually hy,
    hI.eventually (h.2.2.2.2.2 x)] with p hr hx hyy ho
  have ht' : t ∈ Icc 0 b := ⟨ht.1.le, ht.2⟩
  obtain ⟨k, r, h₁, h₂, h₃⟩ := ho t ht' p.2 hr.le
  refine ⟨?_, k, r, h₁, h₂, ?_⟩
  · exact (h.2.2.2.1 x).comp (f := fun z : ℂ => (t, p.1 + z • p.2))
      (by fun_prop) (fun z hz => ⟨ht', window_mem _ _ _ _ z hz hx⟩)
  · intro z hz
    have heq := h₃ z hz
    change y (I x p.1) = p.1 at hyy
    rw [hyy] at heq ⊢
    exact heq

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_area))

end DifferentialGeometry.PDE.RicciFlow
end

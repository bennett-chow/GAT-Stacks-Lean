/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParam
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # G1 reduced to a statement about the squared coordinate distance

This file reduces the frozen statement `ParamCenterOfMassSmoothStatement` (G1) of
`CenterOfMassParam.lean`.

* `ParamCenterLocalStatement` is G1 restricted to configurations whose points all lie in the
  small ball. `paramCenterOfMassSmooth_of_local` proves G1 from it: inactive points are moved to
  the centre `x₀` without changing the energy, and the diagonal value holds because the energy is
  `≥ 0` and vanishes at `x`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Analysis.Manifold

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinate distance from a point of `U` to itself is `0`: the constant path. -/
theorem coordEDist_self (U : Set E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) {x : E} (hx : x ∈ U) :
    coordEDist U g x x = 0 := by
  refine le_antisymm ?_ bot_le
  refine (iInf_le _ (Path.refl x)).trans ?_
  refine (iInf_le _ contMDiff_const).trans ?_
  refine (iInf_le _ fun _ => hx).trans ?_
  refine (MeasureTheory.lintegral_congr (g := fun _ => 0) fun t => ?_).trans_le
    (le_of_eq MeasureTheory.lintegral_zero)
  have h0 : mfderiv% ⇑(Path.refl x) t = 0 := mfderiv_const
  rw [h0]
  simp only [Path.refl_apply, _root_.zero_apply, ENNReal.ofReal_eq_zero, ge_iff_le]
  change √(((g x) (0 : E)) (0 : E)) ≤ 0
  simp

/-- The coordinate centre energy with nonnegative weights is nonnegative. -/
theorem coordCenterEnergy_nonneg {ι : Type*} (U : Set E) (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (p : ι → E) (y : E) :
    0 ≤ coordCenterEnergy U g w p y := by
  unfold coordCenterEnergy
  exact mul_nonneg (by norm_num) (finsum_nonneg fun i => mul_nonneg (hw i) (sq_nonneg _))

/-- The energy of a configuration concentrated at a point of `U` vanishes there. -/
theorem coordCenterEnergy_const_self {ι : Type*} (U : Set E) (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (w : ι → ℝ) {x : E} (hx : x ∈ U) :
    coordCenterEnergy U g w (fun _ => x) x = 0 := by
  simp [coordCenterEnergy, coordEDist_self U g hx]

/-- The energy only sees the active points. -/
theorem coordCenterEnergy_congr {ι : Type*} (U : Set E) (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (w : ι → ℝ) {p p' : ι → E} (h : ∀ i, w i ≠ 0 → p i = p' i) :
    coordCenterEnergy U g w p = coordCenterEnergy U g w p' := by
  funext y
  unfold coordCenterEnergy
  congr 1
  refine finsum_congr fun i => ?_
  by_cases hi : w i = 0
  · simp [hi]
  · rw [h i hi]

end Basic

/-- **G1 on the small ball.** `ParamCenterOfMassSmoothStatement` for configurations whose points
all lie in `B(x₀, ρ)`: the characterisation as the unique minimiser on `B(x₀, R)` and the
smoothness, but neither the diagonal value nor inactive points outside the ball. -/
def ParamCenterLocalStatement : Prop :=
  ∀ (E P : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (Ω : Set (P × E)), IsOpen Ω → ∀ G : P × E → E →L[ℝ] E →L[ℝ] ℝ, IsCoordMetricOn Ω G →
    ∀ (ι : Type) [Fintype ι], ∀ q₀ ∈ Ω,
    ∃ ρ R : ℝ, 0 < ρ ∧ ρ ≤ R ∧ Metric.ball q₀.1 R ×ˢ Metric.ball q₀.2 R ⊆ Ω ∧
    ∃ cm : P × (ι → E) × (ι → ℝ) → E,
      ∀ s ∈ Metric.ball q₀.1 ρ, ∀ p : ι → E, (∀ i, p i ∈ Metric.ball q₀.2 ρ) →
        ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        (cm (s, p, w) ∈ Metric.ball q₀.2 R ∧ ∀ y ∈ Metric.ball q₀.2 R,
          (IsMinOn (coordCenterEnergy {x | (s, x) ∈ Ω} (fun x => G (s, x)) w p)
            (Metric.ball q₀.2 R) y ↔ y = cm (s, p, w))) ∧ ContDiffAt ℝ ∞ cm (s, p, w)

/-- **G1 from its small-ball form.** -/
theorem paramCenterOfMassSmooth_of_local (h : ParamCenterLocalStatement) :
    ParamCenterOfMassSmoothStatement := by
  intro E P _ _ _ _ _ _ Ω hΩ G hG ι _ q₀ hq₀
  classical
  obtain ⟨ρ, R, hρ, hρR, hsub, cm, hcm⟩ := h E P Ω hΩ G hG ι q₀ hq₀
  have hx₀ : q₀.2 ∈ Metric.ball q₀.2 ρ := Metric.mem_ball_self hρ
  -- move the inactive points to `x₀`
  let fill : (ι → E) → (ι → ℝ) → ι → E := fun p w i => if w i = 0 then q₀.2 else p i
  have hfill : ∀ (p : ι → E) (w : ι → ℝ), (∀ i, w i ≠ 0 → p i ∈ Metric.ball q₀.2 ρ) →
      ∀ i, fill p w i ∈ Metric.ball q₀.2 ρ := by
    intro p w hp i
    by_cases hi : w i = 0
    · simp [fill, hi, hx₀]
    · simpa [fill, hi] using hp i hi
  have hfillE : ∀ (s : P) (p : ι → E) (w : ι → ℝ),
      coordCenterEnergy {x | (s, x) ∈ Ω} (fun x => G (s, x)) w p =
        coordCenterEnergy {x | (s, x) ∈ Ω} (fun x => G (s, x)) w (fill p w) :=
    fun s p w => coordCenterEnergy_congr _ _ w fun i hi => by simp [fill, hi]
  let A : Set (ι → E) := Set.pi univ fun _ => Metric.ball q₀.2 ρ
  have hAopen : IsOpen A := isOpen_set_pi finite_univ fun _ _ => Metric.isOpen_ball
  let cm' : P × (ι → E) × (ι → ℝ) → E := fun z =>
    if z.2.1 ∈ A then cm z else cm (z.1, fill z.2.1 z.2.2, z.2.2)
  have hcm'A : ∀ z : P × (ι → E) × (ι → ℝ), z.2.1 ∈ A → cm' z = cm z :=
    fun z hz => by simp [cm', hz]
  have hmemA : ∀ p : ι → E, p ∈ A ↔ ∀ i, p i ∈ Metric.ball q₀.2 ρ := by
    intro p; simp [A]
  have hball : Metric.ball q₀.2 ρ ⊆ Metric.ball q₀.2 R := Metric.ball_subset_ball hρR
  refine ⟨ρ, R, hρ, hρR, hsub, cm', ?_, ?_, ?_⟩
  · intro s hs p w hw hw1 hp
    have hf := hfill p w hp
    have key := (hcm s hs (fill p w) hf w hw hw1).1
    by_cases hpA : p ∈ A
    · rw [hcm'A (s, p, w) hpA]
      exact (hcm s hs p ((hmemA p).1 hpA) w hw hw1).1
    · have hc : cm' (s, p, w) = cm (s, fill p w, w) := by simp [cm', hpA]
      rw [hc, hfillE s p w]
      exact key
  · intro s hs x hx w hw hw1
    have hpA : (fun _ : ι => x) ∈ A := (hmemA _).2 fun _ => hx
    rw [hcm'A (s, fun _ => x, w) hpA]
    have hxR : x ∈ Metric.ball q₀.2 R := hball hx
    have hxΩ : x ∈ {x | (s, x) ∈ Ω} :=
      hsub ⟨Metric.ball_subset_ball hρR hs, hxR⟩
    refine (((hcm s hs (fun _ => x) (fun _ => hx) w hw hw1).1.2 x hxR).1 ?_).symm
    intro y _
    simp only [Set.mem_ofPred_eq]
    rw [coordCenterEnergy_const_self _ _ w hxΩ]
    exact coordCenterEnergy_nonneg _ _ hw _ y
  · intro s hs p hp w hw hw1
    have hev : cm' =ᶠ[𝓝 (s, p, w)] cm := by
      have hA : ∀ᶠ z : P × (ι → E) × (ι → ℝ) in 𝓝 (s, p, w), z.2.1 ∈ A :=
        (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
          (hAopen.mem_nhds ((hmemA p).2 hp))
      filter_upwards [hA] with z hz using hcm'A z hz
    exact ((hcm s hs p hp w hw hw1).2).congr_of_eventuallyEq hev

end RicciFlow.Analysis.Manifold

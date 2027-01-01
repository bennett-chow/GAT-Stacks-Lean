/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.WindowHeightSelection

/-! # Global real lifts of the limiting heat observable at retained times -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal Topology
namespace BryantBlueprint.SphericalEnd

def circlePhase (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

theorem circlePhase_add (a b : ℝ) : circlePhase (a + b) = circlePhase a * circlePhase b := by
  simp only [circlePhase, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem norm_circlePhase (a : ℝ) : ‖circlePhase a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem continuous_circlePhase : Continuous circlePhase :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul_const _)

namespace ObservableWindow
universe u
variable {W : Set ℝ} {P : ℕ → MetricFlowPair.{u} W} {Q : MetricFlowPair.{u} W}
    {D : ObservableWindow P Q}

private theorem phase_shift (z r : ℂ) (x b a d : ℝ) :
    z - r * circlePhase (x - a + d) = z - circlePhase (x - b) * (r * circlePhase (b - a + d)) := by
  rw [show x - a + d = (x - b) + (b - a + d) by ring, circlePhase_add]
  ring

private theorem tendsto_centered_circle {a t : D.Time} (hat : a.val ≤ t.val)
    (η : ℕ → ℕ) (hη : StrictMono η) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    {H : ∀ n, (P n).flow.Slice (a.source n) → ℝ} {L : ℝ≥0} (hH : ∀ n, LipschitzWith L (H n))
    {p : Q.flow.Slice a.target} (B : HeightLimit a (D.subsequence ∘ η) H L p)
    (q : Q.flow.Slice t.target) (xn : ∀ n, (P (D.subsequence (η (σ n)))).flow.Slice (t.source _))
    (hx : Tendsto (fun n => t.sourceMap _ (xn n)) atTop (𝓝 (t.targetMap q))) :
    Tendsto (fun n => heatCircle ((P (D.subsequence (η (σ n)))).flow.kernel
      (a.source _) (t.source _) hat (xn n)) (fun y => H _ y - H _ (B.anchor (σ n)))) atTop
      (𝓝 (heatCircle (Q.flow.kernel a.target t.target hat q) B.value)) := by
  classical
  let k := fun n => D.subsequence (η (σ n))
  let : SeparableSpace (D.comparison.Space a.ambient) := D.separable _
  let S : Finset ℝ := {a.val, t.val}
  have hS : (S : Set ℝ) ⊆ D.good := by
    intro v hv
    rcases (show v = a.val ∨ v = t.val by simpa [S] using hv) with rfl | rfl
    · exact a.good
    · exact t.good
  have hc := (D.retained S hS).comp (hη.comp hσ).tendsto_atTop
  apply D.comparison.tendsto_heatCircle (fun o => (sequenceFamily P Q o).conjugate)
    (fun n => some (k n)) none a.ambient t.ambient
    (fun n => (D.source_times _).symm ▸ a.source_mem _)
    (fun n => (D.source_times _).symm ▸ t.source_mem _)
    (D.limit_times.symm ▸ a.target_mem) (D.limit_times.symm ▸ t.target_mem) hat
    (J := (S : Set ℝ)) (by simp [S]) (by simp [S]) hc (L := L)
    (fun n y => H _ y - H _ (B.anchor (σ n))) _ B.value _ q _ xn hx
  · intro n
    change LipschitzWith L (fun y : (P (k n)).flow.Slice (a.source _) =>
      H _ y - H _ (B.anchor (σ n)))
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using (hH (k n)).dist_le_mul x y
  · intro y
    obtain ⟨yn, hyn⟩ := a.exists_points η hη y
    exact ⟨fun n => yn (σ n), hyn.comp hσ.tendsto_atTop, (B.tendsto y yn hyn).comp hσ.tendsto_atTop⟩
  · change q ∈ (Q.conjugate.probability t.target : Measure _).support
    rw [Q.fullSupport]
    exact mem_univ _

/-- A uniform two-time heat-kernel estimate for the stage heights produces a real
height on every good later slice. The earlier initial observable is the same for all
these slices. Divergence of the deterministic time-dependent phase is permitted. -/
theorem exists_simultaneous_heat_lifts
    (H : ∀ n (s : (P n).times), (P n).flow.Slice s → ℝ) {L : ℝ≥0}
    (hH : ∀ n s, LipschitzWith L (H n s)) (r : ℝ → ℝ → ℝ)
    (hr : ∀ s t, s < t → 0 ≤ r s t) (drift : ℕ → ℝ → ℝ → ℝ)
    (hrow : ∀ (a t : D.Time) (hat : a.val < t.val) (k : ℕ → ℕ), StrictMono k →
      ∀ (o : ∀ n, (P (k n)).flow.Slice (a.source _))
        (x : ∀ n, (P (k n)).flow.Slice (t.source _)),
      Tendsto (fun n => heatCircle ((P (k n)).flow.kernel (a.source _) (t.source _) hat.le (x n))
        (fun y => H _ _ y - H _ _ (o n)) - (r a.val t.val : ℂ) *
        circlePhase (H _ _ (x n) - H _ _ (o n) + drift (k n) a.val t.val)) atTop (𝓝 0))
    (a : D.Time) (p : Q.flow.Slice a.target) :
    ∃ b : Q.flow.Slice a.target → ℝ, LipschitzWith L b ∧ b p = 0 ∧
      ∀ (t : D.Time) (hat : a.val < t.val) (q : Q.flow.Slice t.target),
      ∃ v : Q.flow.Slice t.target → ℝ, LipschitzWith L v ∧ v q = 0 ∧
        let z := fun x => heatCircle (Q.flow.kernel a.target t.target hat.le x) b
        ‖z q‖ = r a.val t.val ∧ ∀ x, z x = circlePhase (v x) * z q := by
  obtain ⟨η, hη, ⟨B⟩⟩ := a.exists_heightLimit id strictMono_id (fun n => H n (a.source n))
    (fun n => hH n _) p
  refine ⟨B.value, B.lipschitz, B.zero, ?_⟩
  intro t hat q
  obtain ⟨σ, hσ, ⟨T⟩⟩ := t.exists_heightLimit η hη (fun n => H n (t.source n))
    (fun n => hH n _) q
  let k := D.subsequence ∘ η ∘ σ
  let o := fun n => B.anchor (σ n)
  let z := fun x => heatCircle (Q.flow.kernel a.target t.target hat.le x) B.value
  let U := fun (x : ∀ n, (P (k n)).flow.Slice (t.source _)) n =>
    heatCircle ((P (k n)).flow.kernel (a.source _) (t.source _) hat.le (x n))
      (fun y => H _ _ y - H _ _ (o n))
  let c := fun n => (r a.val t.val : ℂ) * circlePhase
    (H _ _ (T.anchor n) - H _ _ (o n) + drift (k n) a.val t.val)
  have hk := D.strictMono.comp (hη.comp hσ)
  have hV : Tendsto (U T.anchor) atTop (𝓝 (z q)) :=
    tendsto_centered_circle hat.le η hη σ hσ (fun n => hH n _) B q T.anchor T.anchor_tendsto
  have hc (n) : ‖c n‖ = r a.val t.val := by
    simp [c, norm_circlePhase, abs_of_nonneg (hr _ _ hat)]
  have ha := hrow a t hat k hk o T.anchor
  have hboth (y : Q.flow.Slice t.target) : ‖z q‖ = r a.val t.val ∧
      z y = circlePhase (T.value y) * z q := by
    obtain ⟨x, hx⟩ := t.exists_points (η ∘ σ) (hη.comp hσ) y
    have hU : Tendsto (U x) atTop (𝓝 (z y)) :=
      tendsto_centered_circle hat.le η hη σ hσ (fun n => hH n _) B y x hx
    let δ := fun n => circlePhase (H _ _ (x n) - H _ _ (T.anchor n))
    have hd : Tendsto δ atTop (𝓝 (circlePhase (T.value y))) :=
      (continuous_circlePhase.tendsto _).comp (T.tendsto y x hx)
    apply aligned_heatCircle_limit hU hV hd hc ha
    apply (hrow a t hat k hk o x).congr
    intro n
    exact phase_shift (U x n) (r a.val t.val) (H (k n) _ (x n)) (H (k n) _ (T.anchor n))
      (H (k n) _ (o n)) (drift (k n) a.val t.val)
  exact ⟨T.value, T.lipschitz, T.zero, (hboth q).1, fun x => (hboth x).2⟩

end ObservableWindow
end BryantBlueprint.SphericalEnd

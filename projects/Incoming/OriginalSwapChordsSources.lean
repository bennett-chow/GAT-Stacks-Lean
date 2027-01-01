/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSwapChords
import OriginalCircleMixtureSources

/-! # Distance energy for chords in a complex parameter disc -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

/-- Use area in the parameter disc. Each sample gives a possibly
different holomorphic separator. The final almost-everywhere
order permits averaging the distance at both ends of one chord. -/
def nativeParameterChordsContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (y : E) (s : ℝ) (f : E → ℂ),
    AnalyticOnNhd ℂ f (Metric.closedBall y s) →
    let S := {x | x ∈ Metric.ball y s ∧ f x ≠ 0}
    ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
      (p d : X → E) (R : ℝ), Measurable p → Measurable d → 0 < R →
      (∀ᵐ w ∂μ, f (p w) ≠ 0 ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        p w + z • d w ∈ Metric.ball y s) →
      ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
        {W : Type*} [TopologicalSpace W] [ChartedSpace V W] [IsManifold 𝓘(ℝ, V) ∞ W]
        [RegularSpace W] [PreconnectedSpace W] (h : SmoothRiemannianMetric 𝓘(ℝ, V) W)
        (F : E → W),
        let : PseudoMetricSpace W := h.toPseudoMetricSpace
        ∀ (z : Completion W) (u : E → ℝ),
          (∀ x ∈ S, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 F x ∧ u x = dist z (F x : Completion W)) →
          let H := fun x e =>
            let Y := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x e
            h.inner (F x) Y Y
          let L := fun a : E × E => S.indicator (fun x => H x a.2) a.1
          let σ := volume.restrict (Metric.ball (0 : ℂ) R)
          let A := fun w (b : ℂ) => p w + b • d w
          ∀ᵐ a ∂σ.prod σ, ∀ᵐ w ∂μ,
            (u (A w a.2) - u (A w a.1)) ^ 2 ≤
              ∫ t in Icc (0 : ℝ) 1,
                L (A w (a.1 + (t : ℂ) * (a.2 - a.1)), (a.2 - a.1) • d w)

open Metric

/-- Pull the separator back to the parameter disc for each sample.
The line velocity includes the full displacement of the endpoints. -/
theorem native_parameter_chords : nativeParameterChordsContract := by
  intro E _ _ _ _ _ y s f hf S X _ μ _ p d R hp hd hR hw V _ _ W _ _ _ _ _ h F _
    z u hF H L σ A
  have hS : IsOpen S :=
    (hf.continuousOn.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball
      isClosed_singleton.isOpen_compl
  have hσ : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hr : ∀ᵐ w ∂μ, ∀ᵐ a ∂σ.prod σ, ∀ t ∈ Icc (0 : ℝ) 1,
      A w (a.1 + (t : ℂ) * (a.2 - a.1)) ∈ S := by
    filter_upwards [hw] with w hgood
    have han : AnalyticOnNhd ℂ (f ∘ A w) (closedBall (0 : ℂ) R) := by
      intro b hb
      exact (hf (A w b) (ball_subset_closedBall (hgood.2 b hb))).comp (by unfold A; fun_prop)
    have hn : ∃ b ∈ Metric.ball (0 : ℂ) R, (f ∘ A w) b ≠ 0 :=
      ⟨0, mem_ball_self hR, by simpa [A] using hgood.1⟩
    filter_upwards [native_ae_regular_chords volume 0 R (f ∘ A w) han hn] with a ha
    intro t ht
    have ht' := ha t ht
    exact ⟨hgood.2 _ (ball_subset_closedBall ht'.1), ht'.2⟩
  filter_upwards [native_swap_chords S hS μ (σ.prod σ) p d hp hd hr] with a ha
  filter_upwards [ha] with w hw'
  let x := A w a.1
  let b := A w a.2
  let v := (a.2 - a.1) • d w
  have hv : b - x = v := by simp [b, x, A, v, sub_smul]
  have hpath (t : ℝ) : x + t • (b - x) = A w (a.1 + (t : ℂ) * (a.2 - a.1)) := by
    rw [hv]
    change x + (t : ℂ) • v = _
    simp only [x, A, v, add_smul, mul_smul, add_assoc]
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • (b - x) ∈ S :=
    (hpath t).symm ▸ hw' t ht
  have hx : x ∈ S := by simpa using hs 0 (left_mem_Icc.mpr zero_le_one)
  have hb : b ∈ S := by simpa [add_comm x] using hs 1 (right_mem_Icc.mpr zero_le_one)
  have hm := native_metric_chord h F x b (fun t ht => (hF _ (hs t ht)).1)
  change (u b - u x) ^ 2 ≤ _
  rw [(hF _ hb).2, (hF _ hx).2]
  refine (hm.2 z).trans_eq ?_
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change H (x + t • (b - x)) (b - x) =
    S.indicator (fun q => H q v) (A w (a.1 + (t : ℂ) * (a.2 - a.1)))
  rw [indicator_of_mem (hw' t ht), hpath, hv]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_parameter_chords))

end DifferentialGeometry.PDE.RicciFlow
end

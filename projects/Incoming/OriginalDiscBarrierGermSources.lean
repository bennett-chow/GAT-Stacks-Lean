/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscBarrierGerm
import OriginalDiscCoordinateGermSources

/-! # Assemble one complete projected sheet -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Unprojected local inputs for one choice of charts. All
times here are in the shifted clock. The center bounds use
the barrier already defined on the actual open sheet. -/
def nativeDiscAtlasFlow {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (S : X → OpenPartialHomeomorph X E) (U : X → Set E)
    (f : X → ℝ → E → ℝ) (u : ℝ → X → ℝ) (b F c A N d : ℝ) : Prop :=
  nativeDiscOverlapData S U f b F ∧
  ∀ t ∈ Ioc 0 b, ∀ x,
    ∃ (a : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
      (D : ℝ → E → ℝ) (G : E → E →L[ℝ] E →L[ℝ] ℝ),
      nativeDiscLocalFlow (f x) D G a (U x) t ∧ ContinuousOn G (U x) ∧
      (∀ p ∈ U x, ∀ v, G p v v = nativeDiscLevi (f x t) p v) ∧
      nativeDiscCenterData a (G (S x x)) (fun l => u l ∘ (S x).symm) (S x x)
        t c A (N * Real.exp (d * u t x))

/-- Assemble the projected sheet without any projected
evolution, harmonic correction or projected trace hypothesis. -/
def nativeDiscSheetAssemblyContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (q : X → ℝ) (u : ℝ → X → ℝ) (y : X → E) (I : X → E → X)
    (S : X → OpenPartialHomeomorph X E) (U : X → Set E)
    (f : X → ℝ → E → ℝ) (p : ℕ) (b F c A N d M κ r : ℝ),
    0 < c → 0 ≤ A → 0 ≤ N → 0 < κ →
    Continuous q → (∀ x, q x ∈ Ioc (0 : ℝ) 1) →
    (∀ l : ℝ, 0 < l → IsCompact {x | l ≤ q x}) →
    ContinuousOn (Function.uncurry u) (Ioc 0 b ×ˢ univ) →
    (∀ t ∈ Ioc 0 b, ∀ x, 1 - κ * Real.log (q x) ≤ u t x) →
    nativeDiscAtlasFlow S U f u b F c A N d →
    let R := fun x => r * q x ^ p
    nativeDiscLifts R y I →
    (∀ x, let W := ball (y x) (2 * R x)
          let Z := S x ∘ I x
          (∀ w ∈ W, I x w ∈ (S x).source ∧ Z w ∈ U x) ∧
          (∃ (s : E → ℂ) (B : E → E), nativeDiscSectionBranch Z s B W) ∧
          ‖fderiv ℂ Z (y x)‖ ≤ M / q x) →
    nativeDiscSheetData q u y I (fun x l => f x l ∘ (S x ∘ I x)) p b
      (N * A * M ^ 2) (1 / c) (d + 2 / κ) κ r F

/-- Work throughout with the same lifts. The unprojected
potential is composed with the chart expression of the lift.
The barrier is evaluated on the original open carrier. -/
theorem native_disc_sheet_assembly : nativeDiscSheetAssemblyContract := by
  intro X E _ _ _ _ _ q u y I S U f p b F c A N d M κ r hc ha hn hk hq hq' hs hu hlow
    hf R hl hw
  have hg := (native_disc_overlap R y I hl).1
  refine ⟨hq, hq', hs, hu, hlow, hg, ?_, ?_⟩
  · refine native_disc_coherent_charts R y I S U f b F hl ?_ hf.1
    intro x
    obtain ⟨hr, ⟨_, _, h⟩, _⟩ := hw x
    exact ⟨hr, h.2.1⟩
  intro t ht x v hv
  let Z := S x ∘ I x
  let V := fun l => u l ∘ (S x).symm
  have hR := hl.2.1 x
  have hx : y x ∈ ball (y x) (2 * R x) := mem_ball_self (mul_pos zero_lt_two hR)
  obtain ⟨hr, ⟨s, B, hbranch⟩, hinv⟩ := hw x
  have hi := (hg x).2.1
  have he (l : ℝ) (w : E) (h : w ∈ ball (y x) (2 * R x)) : V l (Z w) = u l (I x w) :=
    congrArg (u l) ((S x).left_inv (hr w h).1)
  have hc₀ (l : ℝ) : V l (Z (y x)) = u l x := (he l _ hx).trans (congrArg (u l) hi)
  obtain ⟨a, D, G, hflow, hg', hlevi, hcent⟩ := hf.2 t ht x
  have heq : Z (y x) = S x x := congrArg (S x) hi
  have hreg := fun z (hz : z ∈ U x) =>
    And.intro ((hf.1.1 x).2 t (Ioc_subset_Icc_self ht) z hz).2 (hlevi z hz)
  have htest := native_disc_local_test Z s B (U x) (f x) D V G a (y x)
    (R x) t c A N d M (q x) κ hbranch (fun w h => (hr w h).2) hflow hg' hreg hR hc ha hn
    (hq' x).1 hk hinv (by rw [hc₀]; exact hlow t ht x)
    (by rw [hc₀, heq]; exact hcent) v hv.le
  refine native_disc_barrier_germ _ (fun l => V l ∘ Z) _ _ _ _ _ _ _ ?_ ?_ htest
  · filter_upwards [isOpen_ball.mem_nhds hx] with w h using he t w h
  · exact fun l => he l _ hx

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_sheet_assembly))

end DifferentialGeometry.PDE.RicciFlow
end

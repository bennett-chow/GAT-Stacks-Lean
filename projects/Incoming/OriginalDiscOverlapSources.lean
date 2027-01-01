/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOverlap
import OriginalDiscInverseSources

/-! # Harmonic changes from the same lifted metric -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The projected quadratic form G is evaluated at the actual
lift. Equality of the forms on overlaps supplies the harmonic
change of potentials needed for the entire closed disc. -/
def nativeDiscRepresentativeContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (R : X → ℝ) (y : X → E) (I : X → E → X)
    (f : X → ℝ → E → ℝ) (G : ℝ → X → E → ℝ) (b F : ℝ),
    nativeDiscLifts R y I →
    (∀ x, ContinuousOn (Function.uncurry (f x)) (Icc 0 b ×ˢ ball (y x) (2 * R x))) →
    (∀ x, ∀ t ∈ Icc 0 b, ∀ w ∈ ball (y x) (2 * R x), |f x t w| ≤ F ∧
      ContDiffAt ℝ 2 (f x t) w ∧ ∀ v, nativeDiscLevi (f x t) w v = G t (I x w) v) →
    nativeDiscBranches R y f b F

private theorem levi_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : E → ℝ) (w v : E) (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w)
    (he : nativeDiscLevi f w v = nativeDiscLevi g w v) :
    nativeDiscLevi (f - g) w v = 0 := by
  have hd : fderiv ℝ (f - g) =ᶠ[𝓝 w] fderiv ℝ f - fderiv ℝ g := by
    filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with z hz hz'
    exact fderiv_sub (hz.differentiableAt (by decide)) (hz'.differentiableAt (by decide))
  have hf' := (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hg' := (hg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  unfold nativeDiscLevi at he ⊢
  dsimp only at he ⊢
  rw [hd.fderiv_eq, fderiv_sub hf' hg']
  simp only [sub_apply]
  linarith only [he]

/-- Compare the same projected direction at the same lift. Its
two Levi forms cancel on the larger disc for every admitted clock. -/
theorem native_disc_representatives : nativeDiscRepresentativeContract := by
  intro X E _ _ _ _ R y I f G b F hl hc hg
  refine ⟨hl.1, hl.2.1, hl.2.2.1, hc, fun x t ht w hw => (hg x t ht w hw).1, ?_⟩
  intro x
  filter_upwards [(native_disc_overlap R y I hl).2 x] with a ha
  intro t ht v hv
  let h := f a t - f x t
  have hd (z : ℂ) (hz : z ∈ ball (0 : ℂ) (3 / 2)) :
      ContDiffAt ℝ 2 h (y a + z • v) ∧ nativeDiscLevi h (y a + z • v) v = 0 := by
    obtain ⟨hma, hmx, he⟩ := ha v hv z hz
    obtain ⟨_, hfa, hga⟩ := hg a t ht _ hma
    obtain ⟨_, hfx, hgx⟩ := hg x t ht _ hmx
    refine ⟨hfa.sub hfx, levi_difference _ _ _ _ hfa hfx ?_⟩
    exact (hga v).trans ((congrArg (fun p => G t p v) he).trans (hgx v).symm)
  refine ⟨fun z => h (y a + z • v), 3 / 2, by norm_num, ?_, ?_⟩
  · exact fun z hz => (native_disc_metric h (y a) v z (hd z hz).1).1.contDiffWithinAt
  · intro z hz
    have h' := hd z (closedBall_subset_ball (by norm_num : (1 : ℝ) < 3 / 2) hz)
    refine ⟨?_, (native_disc_metric h (y a) v z h'.1).2.trans ?_⟩
    · simp only [h, Pi.sub_apply, add_sub_cancel]
    · rw [h'.2, mul_zero]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_representatives))

end DifferentialGeometry.PDE.RicciFlow
end

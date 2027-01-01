/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarReconstruction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingSmoothJets

/-! # Reconstructing all metric derivatives from the level metrics and radial speed -/

noncomputable section
open Manifold Filter Set
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "Dir" => NormalEndChart.radialDirection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

theorem movingGram_of_levelJets (C : NormalEndChart g f)
    {ι : Type*} {L : Filter ι} {R t : ι → ℝ} {y : ι → Cart} {Y : Cart} {n : ℕ}
    (hy : Tendsto y L (𝓝 Y)) (hY : Y ≠ 0) (hpos : ∀ i, 0 < R i)
    (hreg : ∀ i, y i ≠ 0 ∧ C.start < movingHeight (R i) (t i) (Real.log ‖y i‖))
    (hA : ∀ v w : Cart, MovingJetBound L (logPolarParameter ∘ y) n
      (fun i => movingAngularForm C (R i) (t i) v w))
    (hV : SmoothMovingJets L y n (fun i x => (1 - polarOriginalScalar C (R i) (t i) x)⁻¹)) :
    MovingJetBound L y n (fun i => polarGramModel C (R i) (t i)) := by
  have hπ : SmoothMovingJets L y n (fun _ => logPolarParameter) :=
    SmoothMovingJets.fixed hy (logPolarParameter_smooth hY)
      (.of_forall fun i => logPolarParameter_smooth (hreg i).1)
  have ht (s : ι) : (logPolarParameter (y s)).2 ≠ 0 :=
    norm_ne_zero_iff.mp ((NormalEndChart.norm_radialDirection
      (norm_pos_iff.mpr (hreg s).1)).trans_ne
      one_ne_zero)
  apply MovingJetBound.bilinearForm_of_components
    (.of_forall fun i => polarGramModel_smoothAt C (hpos i) (hreg i).1 (hreg i).2)
  intro v w
  have hAng : SmoothMovingJets L (logPolarParameter ∘ y) n
      (fun i => movingAngularForm C (R i) (t i) v w) :=
    ⟨.of_forall fun i => movingAngularForm_smoothAt C v w (hreg i).2 (ht i), hA v w⟩
  have hInner (v : Cart) : SmoothMovingJets L y n (fun _ x => ⟪Dir x,v⟫_ℝ) := by
    have hs {x : Cart} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (fun z => ⟪Dir z,v⟫_ℝ) x :=
      (((contDiffAt_norm (n := ∞) ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul
        contDiffAt_id).inner ℝ contDiffAt_const
    exact SmoothMovingJets.fixed hy (hs hY) (.of_forall fun i => hs (hreg i).1)
  have hnorm : SmoothMovingJets L y n (fun _ x => (‖x‖ ^ 2)⁻¹) := by
    have hs {x : Cart} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (fun z : Cart => (‖z‖ ^ 2)⁻¹) x :=
      ((contDiffAt_norm ℝ hx).pow 2).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
    exact SmoothMovingJets.fixed hy (hs hY) (.of_forall fun i => hs (hreg i).1)
  apply (((hπ.comp hAng).add ((hV.mul (hInner v)).mul (hInner w))).mul hnorm).bound.congr
  apply Eventually.of_forall
  intro i
  have hn := (logPolarParameter_smooth (hreg i).1).continuousAt
  have hHeight : ContinuousAt (fun z : ℝ × Cart => movingHeight (R i) (t i) z.1)
      (logPolarParameter (y i)) := by unfold movingHeight; fun_prop
  have hdom := (hHeight.comp hn).eventually (lt_mem_nhds (hreg i).2)
  filter_upwards [hdom,continuousAt_id.eventually_ne (hreg i).1] with x hx hx'
  symm
  simpa only [div_eq_mul_inv, Function.comp_apply] using
    polarGramModel_reconstruct C (R := R i) (t := t i) (hpos i) (y := x) hx' hx v w

end BryantLaw

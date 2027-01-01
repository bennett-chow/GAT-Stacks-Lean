/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialAffineInputs

/-! # Affine transfer with the exact derivative count -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open ComplexManifold.PotentialCurrent

local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

open ContinuousLinearMap
open private derivative_jets from RicciFlow.Geometry.Flow.RicciFlow.NativeMetricJetLift
open private jet_zero jet_congr from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

private theorem jet_post {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : Y →L[ℝ] Z) {U : Set X} (op : IsOpen U)
    {B : ℝ} {k : ℕ} {f : X → Y} (h : nativeJetBound U B k f) :
    nativeJetBound U (‖T‖ * B) k (T ∘ f) := by
  induction k generalizing f with
  | zero =>
    refine ⟨fun z hz => T.contDiff.contDiffAt.comp z (h.1 z hz), fun z hz =>
      T.le_opNorm_of_le (h.2.1 z hz), ?_⟩
    intro x hx y hy
    rw [Function.comp_apply, Function.comp_apply, ← map_sub, mul_assoc]
    exact T.le_opNorm_of_le (h.2.2 x hx y hy)
  | succ k ih =>
    refine ⟨ih h.1, fun v hv => jet_congr op (ih (h.2 v hv)) ?_⟩
    intro z hz
    dsimp only
    rw [fderiv_comp z T.differentiableAt (((jet_zero h).1 z hz).differentiableAt (by simp)),
      T.hasFDerivAt.fderiv]
    rfl

/-- At every successor compose the derivative on the right by the
same linear map. The two chart domains may live in different universes. -/
theorem spatial_affine_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W F : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set X) (V : Set W)
    (p : X) (L : W →L[ℝ] X) (k : ℕ) (u : ℕ → X → F) (w : ℕ → W → F) :
    SpatialAffineBounds U V p L k u w := by
  induction k generalizing F with
  | zero | succ k ih =>
    rintro op ov maps eq ⟨B, hb, hj⟩
    let T := fun z => p + L z
    have d (j : ℕ) (z : W) (hz : z ∈ V) :
        HasFDerivAt (w j) ((fderiv ℝ (u j) (T z)).comp L) z := by
      have diff := ((jet_zero (hj j)).1 (T z) (maps hz)).differentiableAt (by simp)
      have aff : HasFDerivAt T L z := L.hasFDerivAt.const_add p
      refine (diff.hasFDerivAt.comp z aff).congr_of_eventuallyEq ?_
      exact eventually_of_mem (ov.mem_nhds hz) fun y hy => eq j y hy
    have low : Real.HasFirstBounds V w := by
      refine ⟨⟨B, ?_⟩, fun j z hz => (d j z hz).differentiableAt, ⟨B * ‖L‖, ?_⟩⟩
      · intro j z hz
        rw [eq j z hz]
        exact (jet_zero (hj j)).2.1 _ (maps hz)
      intro j z hz
      rw [(d j z hz).fderiv]
      exact (opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right
          ((jet_zero (derivative_jets op hb (hj j))).2.1 _ (maps hz)) (norm_nonneg L))
    first
    | exact low
    | refine ⟨low, ?_⟩
      let A := (compL ℝ W X F).flip L
      apply ih (fun j => A ∘ fderiv ℝ (u j)) _ op ov maps
      · exact fun j z hz => (d j z hz).fderiv
      exact ⟨‖A‖ * B, mul_nonneg (norm_nonneg _) hb, fun j =>
        jet_post A op (derivative_jets op hb (hj j))⟩


end MMPCheck.Projective
end

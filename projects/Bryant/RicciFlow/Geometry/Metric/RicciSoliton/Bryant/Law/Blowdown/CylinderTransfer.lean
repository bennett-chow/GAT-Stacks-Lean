/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.CylinderGram
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.AxialInvariance
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.CoordinateOperator
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.PullbackOperator
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback

/-! # Transport of the limiting tensor equation to the shrinking cylinder -/

noncomputable section
open Set Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions BryantBlueprint
namespace BryantLaw
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "Cyl" => RoundLink × ℝ
local notation "Φ" => logPolarCylinderDiffeomorph
local notation "UTwo" => Tensor0SField (I := I₄) (M := puncturedBlowdown) (n := ∞) 2
local notation "CTwo" => Tensor0SField (I := P) (M := Cyl) (n := ∞) 2

/-- Tensor on the full cylinder obtained by pulling back a punctured limit. -/
def fromPuncturedTensor (B : UTwo) : CTwo := pullbackTensor02FieldCross Φ B

theorem fromPuncturedTensor_eval (B : UTwo) (q : Cyl) (u v : TangentSpace P q) :
    fromPuncturedTensor B q (vec2 (I := P) u v) =
      B (Φ q) (vec2 (I := I₄) (mfderiv P I₄ Φ q u) (mfderiv P I₄ Φ q v)) := by
  rw [fromPuncturedTensor, pullbackTensor02FieldCross_apply]
  apply congrArg (B (Φ q))
  funext i
  fin_cases i <;> rfl

/-- Naturality in the concrete log-polar identification, evaluated on
arbitrary tangent vectors for the actual shrinking metrics. -/
theorem fromPuncturedTensor_lichnerowicz {t : ℝ} (ht : t < 1) (B : UTwo)
    (q : Cyl) (u v : TangentSpace P q) :
    lichnerowiczValue (roundShrinkingMetric t ht) (fromPuncturedTensor B) q u v =
      lichnerowiczValue (puncturedShrinkingMetric t ht) B (Φ q)
        (mfderiv P I₄ Φ q u) (mfderiv P I₄ Φ q v) := by
  let G := puncturedShrinkingMetric t ht
  let g := Diffeomorph.pullbackMetricCross G Φ
  have hgm : g = roundShrinkingMetric t ht := puncturedShrinkingMetric_pullback ht
  obtain ⟨b,hb⟩ := Tensor0SBundle.exists_orthonormal_basis g q
  rw [← hgm, lichnerowiczValue_eq_frame g _ q b hb,
    lichnerowiczValue_eq_frame G B (Φ q) (imageFrame Φ b) (orthonormal_imageFrame G Φ b hb)]
  exact pullback_frameLichnerowicz G Φ _ B (pullbackTensor02FieldCross_apply Φ B) q b u v

/-- A symmetric solution in the punctured chart satisfies the full
basis-indexed tensor heat equation after pullback to the cylinder. -/
theorem fromPuncturedTensor_solves {s T : ℝ} (B : ℝ → UTwo)
    (hsym : ∀ t ∈ Icc s T, ∀ y u v, B t y (vec2 (I := I₄) u v) = B t y (vec2 (I := I₄) v u))
    (hE : ∀ t ∈ Ioc s T, ∀ ht : t < 1, ∀ y u v,
      HasDerivWithinAt (fun r => B r y (vec2 (I := I₄) u v))
        (lichnerowiczValue (puncturedShrinkingMetric t ht) (B t) y u v) (Icc s T) t) :
    SolvesShrinkingCylinderLichnerowicz (fun r => fromPuncturedTensor (B r)) s T := by
  constructor
  · intro t ht q u v
    rw [fromPuncturedTensor_eval,fromPuncturedTensor_eval]
    exact hsym t ht _ _ _
  · intro t ht ht' g' q ι _ _ b hb i j
    have hd := hE t ht ht' (Φ q) (mfderiv P I₄ Φ q (b i)) (mfderiv P I₄ Φ q (b j))
    rw [← fromPuncturedTensor_lichnerowicz, lichnerowiczValue_eq_indexed
      (roundShrinkingMetric t ht') (fromPuncturedTensor (B t)) q b hb i j] at hd
    have hg : g' = roundShrinkingMetric t ht' := rfl
    rw [hg]
    simp only [fromPuncturedTensor_eval]
    exact hd

set_option backward.isDefEq.respectTransparency false in
/-- The finite-scale stationary drift gives a parallel Euler direction
in punctured coordinates, hence full translation invariance on the cylinder. -/
theorem fromPuncturedTensor_axiallyInvariant {t : ℝ} (ht : t < 1) (B : UTwo)
    (hD : ∀ (y : puncturedBlowdown) (v : Fin 2 → Euc 4),
      covStep (puncturedShrinkingMetric t ht) 2 B y (Fin.cons (y : Euc 4) v) = 0) :
    AxiallyInvariant (fromPuncturedTensor B) := by
  apply axiallyInvariant_of_cov_axis_zero (scaleMetric (4 * (1-t))
    (mul_pos (by norm_num) (sub_pos.mpr ht)) roundLinkMetric)
  intro q v
  have he := Tensor.cov_step_pullback (puncturedShrinkingMetric t ht) Φ
    (fromPuncturedTensor B) B (pullbackTensor02FieldCross_apply Φ B) q (Fin.cons (cylinderAxis q) v)
  rw [puncturedShrinkingMetric_pullback] at he
  apply he.trans
  have hs : (fun i : Fin 3 => mfderiv P I₄ Φ q
      (Fin.cons (α := fun _ => TangentSpace P q) (cylinderAxis q) v i)) =
      Fin.cons (Φ q : Euc 4) (fun i => mfderiv P I₄ Φ q (v i)) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact logPolarCylinderDiffeomorph_axis q
    · rfl
  rw [hs]
  exact hD _ _

end BryantLaw

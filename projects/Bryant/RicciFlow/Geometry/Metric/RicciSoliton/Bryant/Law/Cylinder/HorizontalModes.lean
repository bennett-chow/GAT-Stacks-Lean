/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.ComponentHeat

/-! # Horizontal trace and trace-free heat equations on the stationary round link

The normalized trace evolves by scalar heat. Subtracting its metric multiple
leaves the rough heat equation with damping six. This implements the horizontal
splitting in Brendle's shrinking-cylinder estimate and Law's Proposition 3.4.
-/

noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open BryantBlueprint
namespace BryantLaw
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨by simp⟩
local notation "I₃" => 𝓡 3
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "g₃" => roundLinkMetric
local notation "LField" => Tensor0SField (I := I₃) (M := RoundLink) (n := ∞)
local notation "PField" => Tensor0SField (I := P) (M := RoundLink × ℝ) (n := ∞)

/-- Scalar coefficient of the horizontal metric in the trace decomposition. -/
def horizontalTrace (H : LField 2) : C^∞⟮I₃, RoundLink; ℝ⟯ := (1 / 3 : ℝ) • tensorTrace g₃ H

/-- The horizontal block with its metric trace removed. -/
def horizontalTF (H : LField 2) : LField 2 := H - tensor0SFieldSmulByFun ∞
  (horizontalTrace H : RoundLink → ℝ) (horizontalTrace H).contMDiff (metricTensorField g₃)

theorem horizontalTF_apply (H : LField 2) (x : RoundLink) :
    horizontalTF H x = H x - horizontalTrace H x • metricTensor0S g₃ x := by
  apply tensor0SSpace_ext 2 x
  intro v
  change H x v - horizontalTrace H x * metricTensorField g₃ x v =
    H x v - horizontalTrace H x * metricTensor0S g₃ x v
  rw [metricTensorField_apply, metricTensor0S_apply]

private theorem trace_metric (x : RoundLink) :
    metricTracePair0SAt g₃ (metricTensor0S g₃ x) = 3 := by
  obtain ⟨b,hb⟩ := Tensor0SBundle.exists_orthonormal_basis g₃ x
  rw [trace_link_basis g₃ b hb]
  have h (i) : metricTensor0S g₃ x (vec2 (I := I₃) (b i) (b i)) = 1 := by
    rw [metricTensor0S_apply]
    exact (hb i i).trans (by simp)
  have hdim : Module.finrank ℝ (TangentSpace I₃ x) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    exact finrank_euclideanSpace_fin
  simp [h, hdim]

theorem trace_horizontalTF (H : LField 2) (x : RoundLink) :
    tensorTrace g₃ (horizontalTF H) x = 0 := by
  change metricTracePair0SAt g₃ (horizontalTF H x) = 0
  rw [horizontalTF_apply, metricTracePair0SAt_sub, metricTracePair0SAt_smul, trace_metric]
  change metricTracePair0SAt g₃ (H x) - 1 / 3 * metricTracePair0SAt g₃ (H x) * 3 = 0
  ring

private theorem hasDerivWithinAt_horizontalTrace {H : ℝ → LField 2} {x : RoundLink}
    {D : Tensor0SSpace 2 I₃ x} {J : Set ℝ} {t : ℝ}
    (h : ∀ v, HasDerivWithinAt (fun r => H r x v) (D v) J t) :
    HasDerivWithinAt (fun r => horizontalTrace (H r) x)
      ((1 / 3 : ℝ) * metricTracePair0SAt g₃ D) J t := by
  obtain ⟨b, hb⟩ := Tensor0SBundle.exists_orthonormal_basis g₃ x
  change HasDerivWithinAt (fun r => 1 / 3 * metricTracePair0SAt g₃ (H r x)) _ J t
  simp_rw [trace_link_basis g₃ b hb]
  exact (HasDerivWithinAt.fun_sum (fun i _ => h (vec2 (I := I₃) (b i) (b i)))).const_mul _

/-- The normalized trace of an actual cylinder solution obeys the scalar heat
equation for the stationary link with the shrinking-cylinder clock. -/
theorem SolvesShrinkingCylinderLichnerowicz.trace_heat {s T : ℝ} (hT : T < 1)
    {A : ℝ → PField 2} (sol : SolvesShrinkingCylinderLichnerowicz A s T) {H : ℝ → LField 2}
    (comp : ∀ r ∈ Icc s T, IsCylinderComponent (A r) (H r) horizontalSlots)
    (t : ℝ) (ht : t ∈ Ioc s T) (x : RoundLink) :
    HasDerivWithinAt (fun r => horizontalTrace (H r) x)
      ((4 * (1 - t))⁻¹ * weightedLaplacian g₃ 0 (horizontalTrace (H t)) x) (Icc s T) t := by
  apply (hasDerivWithinAt_horizontalTrace (sol.horizontal_heat hT comp t ht x)).congr_deriv
  simp only [metricTracePair0SAt_smul, metricTracePair0SAt_sub, metricTracePair0SAt_add,
    trace_metric, horizontalTrace, weightedLaplacian_const_smul, weightedLaplacian_trace]
  change (1 / 3 : ℝ) * ((4 * (1 - t))⁻¹ * ((_ + 2 * metricTracePair0SAt g₃ (H t x) * 3) -
      6 * metricTracePair0SAt g₃ (H t x))) = _
  ring

/-- The trace-free block of an actual cylinder solution is a damped tensor
heat solution, with the damping given by the dimensional factor six. -/
theorem SolvesShrinkingCylinderLichnerowicz.tracefree_heat {s T : ℝ} (hT : T < 1)
    {A : ℝ → PField 2} (sol : SolvesShrinkingCylinderLichnerowicz A s T) {H : ℝ → LField 2}
    (comp : ∀ r ∈ Icc s T, IsCylinderComponent (A r) (H r) horizontalSlots) :
    SolvesDampedTensorHeat g₃ (fun r => horizontalTF (H r)) 6 s T (fun r => (4 * (1 - r))⁻¹) := by
  intro t ht x v
  have hH := sol.horizontal_heat hT comp t ht x v
  have hφ := sol.trace_heat hT comp t ht x
  let m := metricTensor0S g₃ x v
  have h := hH.sub (hφ.mul_const m)
  have heq (r) : horizontalTF (H r) x v = H r x v - horizontalTrace (H r) x * m := by
    rw [horizontalTF_apply]
    rfl
  apply (h.congr_of_mem (fun r _ => heq r) ⟨ht.1.le, ht.2⟩).congr_deriv
  change _ = (4 * (1 - t))⁻¹ * (weightedRoughLaplacian0S g₃ 0 (horizontalTF (H t)) x v -
    6 * horizontalTF (H t) x v)
  rw [heq, horizontalTF, weightedRoughLaplacian0S_sub, weightedRoughLaplacian0S_smul_metric]
  have hm : metricTensorField g₃ x v = m := by
    simp only [m, metricTensorField_apply, metricTensor0S_apply]
  let L := weightedRoughLaplacian0S g₃ 0 (H t) x v
  let d := weightedLaplacian g₃ 0 (horizontalTrace (H t)) x
  let tr := tensorTrace g₃ (H t) x
  change (4 * (1 - t))⁻¹ * (L + (2 * tr) * m - 6 * H t x v) -
      (4 * (1 - t))⁻¹ * d * m =
    (4 * (1 - t))⁻¹ * ((L - d * metricTensorField g₃ x v) - 6 * (H t x v - (1 / 3 * tr) * m))
  rw [hm]
  ring

end BryantLaw

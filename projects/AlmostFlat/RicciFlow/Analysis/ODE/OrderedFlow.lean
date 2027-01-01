/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport

/-! # Actual finite ordered compositions of complete smooth flows

The list fixes the order: its head acts last on the initial point. No group
structure, bracket closure or coordinate invertibility is assumed here.
-/

noncomputable section
open Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.Analysis.ODE
variable {F H M ι : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Finite ordered composition of the actual complete integral-curve maps.
The head of the list is the outermost flow. -/
def orderedFlow (V : ι → ∀ x : M, TangentSpace I x)
    (hcomplete : ∀ i, ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (V i)) :
    List ι → (ι → ℝ) → M → M
  | [], _, x => x
  | i :: l, t, x => curveAt (V i) (hcomplete i) (orderedFlow V hcomplete l t x) (t i)

/-- All zero times give the actual identity, including the empty list. -/
theorem orderedFlow_zero (V : ι → ∀ x : M, TangentSpace I x)
    (hcomplete : ∀ i, ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (V i))
    (l : List ι) (x : M) : orderedFlow V hcomplete l 0 x = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change curveAt (V i) (hcomplete i) (orderedFlow V hcomplete l 0 x) 0 = x
    rw [ih, curveAt_zero]

variable [Fintype ι] [FiniteDimensional ℝ F] [CompleteSpace F]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

omit [CompleteSpace F] in
/-- Actual ordered flows depend smoothly on all their real times and the
initial point. Smooth dependence comes from the pinned actual complete-flow
producer, then finite composition. -/
theorem contMDiff_orderedFlow_joint
    (V : ι → ∀ x : M, TangentSpace I x)
    (hV : ∀ i, ContMDiff I I.tangent ∞ (fun x => (⟨x, V i x⟩ : TangentBundle I M)))
    (hcomplete : ∀ i, ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (V i))
    (l : List ι) :
    ContMDiff ((𝓘(ℝ, ι → ℝ)).prod I) I ∞
      (fun q : (ι → ℝ) × M => orderedFlow V hcomplete l q.1 q.2) := by
  induction l with
  | nil => exact contMDiff_snd
  | cons i l ih =>
    exact (contMDiff_curveAt (V i) (hV i) (hcomplete i)).comp
      (((contDiff_apply ℝ ℝ i).contMDiff.comp contMDiff_fst).prodMk ih)

end DifferentialGeometry.Analysis.ODE

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
import Mathlib.Topology.Homeomorph.Defs

/-! # Actual complete flows as groups of global homeomorphisms -/

noncomputable section
open Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.Analysis.ODE
variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (V : ∀ x : M, TangentSpace I x)
  (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
    (fun x : M => (⟨x, V x⟩ : TangentBundle I M)))
  (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ V)

/-- The actual complete flow, bundled as a homomorphism into the ordinary
composition group of global homeomorphisms. Its members are smooth in both
directions. The additive time parameter is represented by `Multiplicative`. -/
def completeFlowHomeomorph : Multiplicative ℝ →* (M ≃ₜ M) where
  toFun t := (Classical.choose (globalFlow_diffeomorph_of_complete V hV hc t.toAdd)).toHomeomorph
  map_one' := by
    ext x
    exact ((Classical.choose_spec
      (globalFlow_diffeomorph_of_complete V hV hc (0 : ℝ))).1 x).trans (curveAt_zero V hc x)
  map_mul' s t := by
    ext x
    have happly (a : ℝ) (y : M) :=
      (Classical.choose_spec (globalFlow_diffeomorph_of_complete V hV hc a)).1 y
    change Classical.choose (globalFlow_diffeomorph_of_complete V hV hc (s.toAdd + t.toAdd)) x =
      Classical.choose (globalFlow_diffeomorph_of_complete V hV hc s.toAdd)
        (Classical.choose (globalFlow_diffeomorph_of_complete V hV hc t.toAdd) x)
    rw [happly, happly, happly, add_comm]
    exact curveAt_add V (hV.of_le (by simp)) hc x t.toAdd s.toAdd

/-- Evaluation is the original selected complete integral curve. -/
theorem completeFlowHomeomorph_apply (t : Multiplicative ℝ) (x : M) :
    completeFlowHomeomorph V hV hc t x = curveAt V hc x t.toAdd :=
  (Classical.choose_spec (globalFlow_diffeomorph_of_complete V hV hc t.toAdd)).1 x

/-- Every member of the actual flow homomorphism is a smooth map. -/
theorem contMDiff_completeFlowHomeomorph (t : Multiplicative ℝ) :
    ContMDiff I I ∞ (completeFlowHomeomorph V hV hc t) :=
  (Classical.choose (globalFlow_diffeomorph_of_complete V hV hc t.toAdd)).contMDiff

end DifferentialGeometry.Analysis.ODE

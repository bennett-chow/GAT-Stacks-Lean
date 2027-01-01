/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Differential chain rule for actual chart transitions -/
noncomputable section
open Manifold Set
open scoped Manifold ContDiff Topology

namespace PartialDiffeomorph
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The derivative of an actual overlap transition reconstructs the first
chart differential after applying the second chart differential. -/
theorem mfderiv_trans_symm_apply
    (Fx Fy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    {z : E} (hz : z ∈ (Fx.trans Fy.symm).source) (w : E) :
    (mfderiv 𝓘(ℝ, E) I Fy ((Fx.trans Fy.symm) z)
      (fderiv ℝ (Fx.trans Fy.symm) z w) : E) =
        mfderiv 𝓘(ℝ, E) I Fx z w := by
  let T := Fx.trans Fy.symm
  have heq : (Fy ∘ T) =ᶠ[𝓝 z] Fx := by
    filter_upwards [T.open_source.mem_nhds hz] with a ha
    have hmem : Fx a ∈ Fy.target := ha.2
    exact Fy.apply_symm_apply hmem
  have hTy : T z ∈ Fy.source := Fy.toPartialEquiv.map_target hz.2
  have hchain := mfderiv_comp_apply z (Fy.mdifferentiableAt (by simp) hTy)
    (T.mdifferentiableAt (by simp) hz) w
  have hsame := congrArg (fun L => L w)
    (heq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := I))
  change (mfderiv 𝓘(ℝ, E) I (Fy ∘ T) z w : E) =
    mfderiv 𝓘(ℝ, E) I Fx z w at hsame
  rw [mfderiv_eq_fderiv] at hchain
  exact hchain.symm.trans hsame

end PartialDiffeomorph
end

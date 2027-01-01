/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.SpinFourQuaternion
/-! # The actual Spin action identifies a frame-evaluation product with a projection. -/
public section
noncomputable section
open TauCeti
namespace Smoothability
local notation "G" => spinGroup (realCliffordForm 4 0)
local notation "V" => Fin 4 → ℝ
variable (B : Type*) [TopologicalSpace B]

/-- Include the frame action in the vector coordinate of the genuine local product. -/
@[expose] def spinFourFrameProductHomeomorph : (B × G) × V ≃ₜ G × (B × V) where
  toFun p := (p.1.2, (p.1.1, p.1.2 • p.2))
  invFun p := ((p.2.1, p.1), p.1⁻¹ • p.2.2)
  left_inv p := by simp only [inv_smul_smul, Prod.mk.eta]
  right_inv p := by simp only [smul_inv_smul, Prod.mk.eta]
  continuous_toFun := by
    have hc : Continuous (fun p : G × V => p.1 • p.2) := by
      simpa only [CliffordAlgebra.spinGroup_smul_apply] using
        CliffordAlgebra.continuous_spinVectorAction (realCliffordForm 4 0)
    exact continuous_fst.snd.prodMk
      (continuous_fst.fst.prodMk (hc.comp (continuous_fst.snd.prodMk continuous_snd)))
  continuous_invFun := by
    have hc : Continuous (fun p : G × V => p.1 • p.2) := by
      simpa only [CliffordAlgebra.spinGroup_smul_apply] using
        CliffordAlgebra.continuous_spinVectorAction (realCliffordForm 4 0)
    exact (continuous_snd.fst.prodMk continuous_fst).prodMk
      (hc.comp (continuous_fst.inv.prodMk continuous_snd.snd))

/-- The transformed vector is nonzero exactly when the original vector is nonzero. -/
theorem spinFourFrameProductHomeomorph_nonzero (p : (B × G) × V) :
    (spinFourFrameProductHomeomorph B p).2.2 ≠ 0 ↔ p.2 ≠ 0 := by
  change p.1.2 • p.2 ≠ 0 ↔ p.2 ≠ 0
  rw [CliffordAlgebra.spinGroup_smul_apply,
    ← CliffordAlgebra.coe_spinToOrthogonal_apply]
  exact (((CliffordAlgebra.spinToOrthogonal (realCliffordForm 4 0) p.1.2 :
    QuadraticMap.orthogonalGroup (realCliffordForm 4 0)) : V ≃ₗ[ℝ] V)).map_ne_zero_iff
end Smoothability

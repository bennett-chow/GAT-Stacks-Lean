/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CentralExtensionCechObstruction
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Covering
public import Mathlib.Topology.Instances.ZMod

/-! # Continuous Čech lifting obstructions for the actual compact Spin extension -/

public section
noncomputable section
open Topology TauCeti

namespace Smoothability

/-- The original two-element kernel is topologically embedded in the original
Clifford Spin group. -/
theorem realSpinKernel_isEmbedding (n : ℕ) [NeZero n] :
    IsEmbedding (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).inl :=
  (continuous_of_discreteTopology.isClosedEmbedding
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).inl_injective).isEmbedding

/-- The kernel of the original compact Spin double cover is central. -/
theorem realSpinKernel_central (n : ℕ) [NeZero n] :
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).inl.range ≤
      Subgroup.center (spinGroup (realCliffordForm n 0)) := by
  intro s hs
  rw [(CliffordAlgebra.realCliffordSpinDoubleCoverZero n).range_inl_eq_ker_rightHom,
    CliffordAlgebra.realCliffordSpinDoubleCoverZero_rightHom] at hs
  rcases (CliffordAlgebra.mem_ker_spinToSpecialOrthogonal_iff _
    (nondegenerate_realCliffordForm n 0) s).mp hs with rfl | rfl
  · exact Subgroup.one_mem _
  · apply Subgroup.mem_center_iff.mpr
    intro t
    apply Subtype.ext
    simp

variable {X ι : Type*} [TopologicalSpace X] (U : ι → Set X) (n : ℕ) [NeZero n]
  (g : CechContinuousCochain U (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1)
  (hg : IsCechOneCocycle U g)
  (l : CechContinuousCochain U (spinGroup (realCliffordForm n 0)) 1)
  (hl : ∀ (a : Fin 2 → ι) (x : cechOverlap U a),
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (l a x) = g a x)

/-- The fixed-cover Spin lifting obstruction, in actual continuous Čech cohomology with
constant discrete two-element coefficients. No identification with singular characteristic
classes is part of this definition. -/
@[expose] def spinCechObstructionClass : CechContinuousCohomology (R := ℤ) (A := ZMod 2) U 2 :=
  cechLiftObstructionClass U (CliffordAlgebra.realCliffordSpinDoubleCoverZero n)
    (realSpinKernel_isEmbedding n) (realSpinKernel_central n) g hg l hl

/-- The actual Spin obstruction does not depend on the chosen continuous lifts. -/
theorem spinCechObstructionClass_independent
    (l' : CechContinuousCochain U (spinGroup (realCliffordForm n 0)) 1)
    (hl' : ∀ (a : Fin 2 → ι) (x : cechOverlap U a),
      (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (l' a x) = g a x) :
    spinCechObstructionClass U n g hg l' hl' = spinCechObstructionClass U n g hg l hl :=
  cechLiftObstructionClass_independent U _ _ _ g hg l hl l' hl'

/-- The fixed-cover obstruction vanishes exactly when the given SO transitions have a continuous
Spin cocycle lift on those same overlaps. -/
theorem spinCechObstructionClass_eq_zero_iff :
    spinCechObstructionClass U n g hg l hl = 0 ↔
      ∃ m : CechContinuousCochain U (spinGroup (realCliffordForm n 0)) 1,
        (∀ (a : Fin 2 → ι) (x : cechOverlap U a),
          (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (m a x) = g a x) ∧
            IsCechOneCocycle U m :=
  cechLiftObstructionClass_eq_zero_iff U _ _ _ g hg l hl

end Smoothability

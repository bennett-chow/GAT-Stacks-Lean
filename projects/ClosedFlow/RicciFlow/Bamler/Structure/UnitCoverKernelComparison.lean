/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.UnitSplitStaticReduction
import RicciFlow.Analysis.Heat.Evolving.KernelTwoSheet

/-! # The proved double-cover density field on literal closed source rows

This discharges the two-pole kernel-law slot of an unscaled
`ParabolicCoverComparison` from actual kernels and timewise cover geometry.
Construction of the lifted source row and the other comparison fields remains
separate. The full kernel slab is used explicitly; metric control merely on
the Ricci carrier would not control arbitrary out-of-carrier kernel times.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The exact existential in the double-cover branch of `kernel_lift_law`,
for scale one, follows from the two actual source kernels. It is not an input
kernel identity. The separate orientation-cover theorem supplies canonical
projection and deck geometry when that lifted source is constructed. -/
theorem ParabolicCoverComparison.unscaled_two_pole_kernel_lift_law
    (X Y : ClosedUnitRicciSource.{u} E)
    (htime : Y.time = X.time) (hstart : Y.kernelStart = X.kernelStart)
    (π : Y.data.M → X.data.M) (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hpole : π Y.data.basepoint = X.data.basepoint)
    (hmetric : ∀ r ∈ Icc X.kernelStart X.time, ∀ y, ∀ v w : TangentSpace 𝓘(ℝ, E) y,
      (Y.data.S.base.metric r).inner y v w =
        (X.data.S.base.metric r).inner (π y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π y v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π y w))
    (d : Y.data.M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ Y.data.M)
    (hinv : Function.Involutive d) (hfree : ∀ y, d y ≠ y)
    (hproj : ∀ y, π (d y) = π y)
    (hfiber : ∀ x y, π x = π y → y = x ∨ y = d x)
    (hdeckmetric : ∀ r ∈ Icc X.kernelStart X.time, ∀ y,
      ∀ v w : TangentSpace 𝓘(ℝ, E) y,
        (Y.data.S.base.metric r).inner y v w =
          (Y.data.S.base.metric r).inner (d y)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) d y v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) d y w)) :
    ∃ p' : Y.data.M, p' ≠ Y.data.basepoint ∧ π p' = X.data.basepoint ∧
      ∀ s ∈ Ico Y.kernelStart Y.time, ∀ y : Y.data.M,
        Y.kernel Y.data.basepoint Y.time y s + Y.kernel p' Y.time y s =
          (1 : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            X.kernel X.data.basepoint X.time (π y)
              (X.time + (s - Y.time) / 1) := by
  have hLift : IsEvolvingHeatKernel Y.data.S.base.metric X.kernelStart X.time Y.kernel := by
    simpa only [hstart, htime] using Y.isKernel
  refine ⟨d Y.data.basepoint, hfree _, (hproj _).trans hpole, ?_⟩
  intro s hs y
  have hs' : s ∈ Ico X.kernelStart X.time := by simpa only [hstart, htime] using hs
  have heq := X.isKernel.two_pole_sum_of_two_sheet_local_isometry hLift
    hs'.1 hs'.2 le_rfl hπ hmetric d hinv hfree hproj hfiber hdeckmetric Y.data.basepoint y
  have hclock : X.time + (s - Y.time) / 1 = s := by rw [htime]; ring
  rw [hclock, Real.one_rpow, one_mul]
  simpa only [htime, hpole] using heq

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative

/-! # Smooth local inverse from invertibility at one point -/
set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Manifold
variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- Invertibility at one point suffices for a smooth local inverse. Invertibility
throughout a neighborhood is derived from the first-order local inverse. -/
theorem isLocalDiffeomorphAt_of_smooth_on_open
    {f : M → N} {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I J ∞ f U)
    {x : M} (hx : x ∈ U) (hinv : (mfderiv I J f x).IsInvertible) :
    IsLocalDiffeomorphAt I J ∞ f x := by
  have hfx := (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  obtain ⟨Ψ, hxΨ, hΨU, hEqΨ⟩ :=
    DifferentialGeometry.Coordinates.exists_partialDiffeomorph_of_contMDiffOn
      (n := 1) le_rfl (by exact_mod_cast (WithTop.one_ne_top : (1 : ℕ∞) ≠ ⊤))
      hU hx (hf.of_le (by exact_mod_cast le_top)) (hfx.isInvertible_mfderiv_iff.mp hinv)
  have hnear : ∀ y ∈ Ψ.source,
      (fderiv ℝ (writtenInExtChartAt I J y f) (extChartAt I y y)).IsInvertible := by
    intro y hy
    have hloc : IsLocalDiffeomorphAt I J 1 f y := ⟨Ψ, hy, hEqΨ⟩
    exact ((hf.contMDiffAt (hU.mem_nhds (hΨU hy))).mdifferentiableAt
      (by simp)).isInvertible_mfderiv_iff.mp (hloc.isInvertible_mfderiv one_ne_zero)
  obtain ⟨Φ, hxΦ, -, hEqΦ⟩ :=
    DifferentialGeometry.Coordinates.exists_partialDiffeomorph_of_contMDiffOn_infty
      Ψ.open_source hxΨ (hf.mono hΨU) hnear
  exact ⟨Φ, hxΦ, hEqΦ⟩

end RicciFlow.Analysis.Manifold

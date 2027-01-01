/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.CompactCutoffChengYau
import Mathlib.Topology.Order.Compact

/-! # Local harmonic gradient estimate using smooth lower supports -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Elliptic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- A continuous compact cutoff with actual smooth lower supports gives the
local harmonic gradient estimate. This interface permits distance cutoffs at
the cut locus; all supports are supplied for the actual cutoff function. -/
theorem positive_harmonic_gradient_bound_of_lower_supports
    (g : SmoothRiemannianMetric I M) {u η : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hη : Continuous η)
    (hηc : HasCompactSupport η) (hsupp : tsupport η ⊆ U)
    (hpos : ∀ y ∈ U, 0 < u y)
    (hharm : ∀ y ∈ U, laplacian (LeviCivita g) g u y = 0)
    {κ A B : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hRic : ∀ y ∈ U, ∀ v : TangentSpace I y,
      -κ * g.inner y v v ≤ ricciTensor g y v v)
    (hηone : ∀ y ∈ U, η y ≤ 1)
    (hsupport : ∀ x ∈ U, 0 < η x → ∃ ζ : M → ℝ,
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ζ x ∧ ζ x = η x ∧
      (∀ᶠ y in 𝓝 x, ζ y ≤ η y) ∧
      g.inner x (gradientFun g ζ x) (gradientFun g ζ x) ≤ A * ζ x ∧
      -B ≤ laplacian (LeviCivita g) g ζ x)
    (o : M) (hηo : η o = 1) :
    g.inner o (gradientFun g (fun z => Real.log (u z)) o)
      (gradientFun g (fun z => Real.log (u z)) o) ≤
      (Module.finrank ℝ E : ℝ) * (2 * κ + B + ((Module.finrank ℝ E : ℝ) + 2) * A) := by
  let f := fun z => Real.log (u z)
  let W := fun y => g.inner y (gradientFun g f y) (gradientFun g f y)
  let F := fun y => η y * W y
  have hWnonneg (y : M) : 0 ≤ W y := by
    by_cases hz : gradientFun g f y = 0
    · dsimp only [W]
      rw [hz]
      simp only [map_zero]
      exact le_rfl
    · exact (g.pos y _ hz).le
  change W o ≤ _
  by_cases hWo : W o = 0
  · rw [hWo]
    positivity
  have hWop : 0 < W o := lt_of_le_of_ne (hWnonneg o) (Ne.symm hWo)
  have hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U := hu.log (fun y hy => (hpos y hy).ne')
  have hW := gradient_energy_contMDiffOn g hU hf
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ tsupport η
    · exact hη.continuousAt.mul (hW.continuousOn.continuousAt (hU.mem_nhds (hsupp hy)))
    · have heq : F =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hy] with z hz
        dsimp only [F]
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      exact continuousAt_const.congr_of_eventuallyEq heq
  have ho : o ∈ tsupport η := subset_tsupport η (by
    change η o ≠ 0
    rw [hηo]
    exact one_ne_zero)
  obtain ⟨x, hx, hmax⟩ := hηc.exists_isMaxOn ⟨o, ho⟩ hF.continuousOn
  have hFo : F o = W o := by simp only [F, hηo, one_mul]
  have hFx : 0 < F x := lt_of_lt_of_le (hFo.symm ▸ hWop) (hmax ho)
  have hηx : 0 < η x := by
    by_contra hn
    exact (not_le_of_gt hFx) (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (hWnonneg x))
  have hmaxglobal : ∀ y, F y ≤ F x := by
    intro y
    by_cases hy : y ∈ tsupport η
    · exact hmax hy
    · dsimp only [F]
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      exact hFx.le
  obtain ⟨ζ, hζ, hζx, hζlower, hζgrad, hζlap⟩ := hsupport x (hsupp hx) hηx
  have hmaxζ : IsLocalMax (fun y => ζ y * W y) x := by
    filter_upwards [hζlower] with y hy
    change ζ y * W y ≤ ζ x * W x
    rw [hζx]
    exact (mul_le_mul_of_nonneg_right hy (hWnonneg y)).trans (hmaxglobal y)
  have hb := positive_harmonic_cutoff_max_bound g hU hu hζ hpos hharm (hsupp hx)
    hκ hA hB (hRic x (hsupp hx)) (hζx.symm ▸ hηx) (hζx.symm ▸ hηone x (hsupp hx))
    hζgrad hζlap hmaxζ
  rw [hζx] at hb
  exact (hFo.symm ▸ hmaxglobal o).trans hb

end RicciFlow.Analysis.Elliptic

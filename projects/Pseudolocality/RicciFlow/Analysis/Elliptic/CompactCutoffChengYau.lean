/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.CutoffChengYau
import Mathlib.Topology.Order.Compact

/-! # Local harmonic gradient estimate from an actual compact cutoff -/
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

/-- A compactly supported cutoff turns the actual local maximum estimate into
a pointwise logarithmic gradient bound. The maximum and all operator identities
are proved internally; no completeness or global curvature assumption is used. -/
theorem positive_harmonic_gradient_bound_of_compact_cutoff
    (g : SmoothRiemannianMetric I M) {u η : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hη : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η U)
    (hηc : HasCompactSupport η) (hsupp : tsupport η ⊆ U)
    (hpos : ∀ y ∈ U, 0 < u y)
    (hharm : ∀ y ∈ U, laplacian (LeviCivita g) g u y = 0)
    {κ A B : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hRic : ∀ y ∈ U, ∀ v : TangentSpace I y,
      -κ * g.inner y v v ≤ ricciTensor g y v v)
    (hηone : ∀ y ∈ U, η y ≤ 1)
    (hgrad : ∀ y ∈ U, 0 < η y →
      g.inner y (gradientFun g η y) (gradientFun g η y) ≤ A * η y)
    (hlap : ∀ y ∈ U, 0 < η y → -B ≤ laplacian (LeviCivita g) g η y)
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
  have hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F := by
    have hFc : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F (tsupport η)ᶜ := by
      apply (contMDiffOn_const (c := (0 : ℝ))).congr
      intro y hy
      dsimp only [F]
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    apply contMDiff_of_contMDiffOn_union_of_isOpen (hη.mul hW) hFc ?_ hU
      (isOpen_compl_iff.mpr (isClosed_tsupport η))
    rw [eq_univ_iff_forall]
    intro y
    by_cases hy : y ∈ tsupport η
    · exact Or.inl (hsupp hy)
    · exact Or.inr hy
  have ho : o ∈ tsupport η := subset_tsupport η (by
    change η o ≠ 0
    rw [hηo]
    exact one_ne_zero)
  obtain ⟨x, hx, hmax⟩ := hηc.exists_isMaxOn ⟨o, ho⟩ hF.continuous.continuousOn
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
  have hb := positive_harmonic_cutoff_max_bound g hU hu
    (hη.contMDiffAt (hU.mem_nhds (hsupp hx))) hpos hharm (hsupp hx)
    hκ hA hB (hRic x (hsupp hx)) hηx (hηone x (hsupp hx))
    (hgrad x (hsupp hx) hηx) (hlap x (hsupp hx) hηx)
    (Filter.Eventually.of_forall hmaxglobal)
  exact (hFo.symm ▸ hmaxglobal o).trans hb

end RicciFlow.Analysis.Elliptic

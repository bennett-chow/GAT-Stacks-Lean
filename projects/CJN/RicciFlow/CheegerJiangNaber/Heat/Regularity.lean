/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Heat.Equation

/-! Positive-time regularity needed for differentiation of the entropy density.
The kernel remains explicit data; no existence or global estimate is asserted. -/

noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection
  Analysis.Parabolic.Harnack Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Joint smoothness on the positive-time domain gives smooth spatial slices. -/
theorem spatial_smooth_of_joint {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
  intro y
  have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (t, y) :=
    hu.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)
  exact hat.comp (x := y) (contMDiffAt_const.prodMk contMDiffAt_id)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Joint smoothness gives the ordinary time derivative at every positive time. -/
theorem time_differentiable_of_joint {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (y : M) : DifferentiableAt ℝ (fun s => u s y) t := by
  have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (t, y) :=
    hu.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)
  have hh : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => u s y) t :=
    hat.comp (x := t) (contMDiffAt_id.prodMk contMDiffAt_const)
  exact hh.mdifferentiableAt (by simp) |>.differentiableAt

omit [I.Boundaryless] in
/-- The positive kernel has a jointly smooth logarithm. -/
theorem PositiveHeatKernel.log_joint_smooth (K : PositiveHeatKernel g) (x : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Real.log (K.density p.1 x p.2)) (Ioi 0 ×ˢ univ) := by
  intro p hp
  exact ((Real.contDiffAt_log.2 (K.density_ne_zero hp.1 x p.2)).comp_contMDiffAt
    (x := p) ((K.joint_smooth x).contMDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp))).contMDiffWithinAt

/-- The Li–Yau quantity is jointly smooth locally, without a Ricci sign or
compactness hypothesis. This is regularity, not a Li–Yau bound. -/
theorem PositiveHeatKernel.liYau_joint_smooth (K : PositiveHeatKernel g) (x : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => liYauQuantity g (fun s y => Real.log (K.density s x y)) p.1 p.2)
      (Ioi 0 ×ˢ univ) := by
  let D := RealTimeInterval.openInfinite 0 1 (by norm_num)
  exact liYauQuantity_contMDiff (D := D) g (fun s y => K.density s x y)
    (K.joint_smooth x) (fun s hs => K.spatial_smooth s hs x)
    (fun s hs => K.positive s hs x)

/-- The Li–Yau quantity equals minus the actual spatial Laplacian of the
logarithmic kernel. -/
theorem PositiveHeatKernel.liYau_eq (K : PositiveHeatKernel g)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    liYauQuantity g (fun s z => Real.log (K.density s x z)) t y =
      -laplacian (LeviCivita g) g (fun z => Real.log (K.density t x z)) y := by
  have hh := K.log_evolution ht x y
  unfold liYauQuantity
  rw [gradient_eq_gradFun]
  linarith only [hh]

end CheegerJiangNaber

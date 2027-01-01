/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.Dissipation
import RicciFlow.Analysis.Integration.CompactSmoothFamily

/-! Joint positive-time smoothness for the actual entropy and product density. -/

noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Analysis.Parabolic.Harnack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

/-- The actual entropy density is jointly smooth at positive times. -/
theorem PositiveHeatKernel.entropyDensity_joint_smooth (K : PositiveHeatKernel g)
    (n : ℕ) (x : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => pointedEntropyDensity g n K.density p.1 x p.2) (Ioi 0 ×ˢ univ) := by
  let D := RealTimeInterval.openInfinite 0 1 (by norm_num)
  have hq := K.liYau_joint_smooth x
  have hh := K.log_joint_smooth x
  have hG := normGradSqFun_contMDiffOn (D := D) g
    (fun s y => Real.log (K.density s x y)) hh
  have hc : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (n : ℝ) / 2 * Real.log (4 * Real.pi * p.1)) (Ioi 0 ×ˢ univ) := by
    intro p hp
    have harg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => 4 * Real.pi * q.1) p := contMDiffAt_const.mul contMDiffAt_fst
    have hlog := (Real.contDiffAt_log.2
      (show 4 * Real.pi * p.1 ≠ 0 by
        have ht : 0 < p.1 := hp.1
        positivity)).comp_contMDiffAt (x := p) harg
    exact (contMDiffAt_const.mul hlog).contMDiffWithinAt
  have hform : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => 2 * p.1 *
        liYauQuantity g (fun s z => Real.log (K.density s x z)) p.1 p.2 -
        p.1 * normGradSqFun g (fun z => Real.log (K.density p.1 x z)) p.2 -
        Real.log (K.density p.1 x p.2) - (n : ℝ) / 2 * Real.log (4 * Real.pi * p.1) - n)
      (Ioi 0 ×ˢ univ) :=
    (((((contMDiffOn_const.mul contMDiffOn_fst).mul hq).sub
      (contMDiffOn_fst.mul hG)).sub hh).sub hc).sub contMDiffOn_const
  exact hform.congr (fun p hp => K.entropyDensity_eq_liYau n hp.1 x p.2)

/-- Joint smoothness of the density whose integral defines pointed entropy. -/
theorem PositiveHeatKernel.entropyProduct_joint_smooth (K : PositiveHeatKernel g)
    (n : ℕ) (x : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => pointedEntropyDensity g n K.density p.1 x p.2 *
        K.density p.1 x p.2) (Ioi 0 ×ˢ univ) :=
  (K.entropyDensity_joint_smooth n x).mul (K.joint_smooth x)

end CheegerJiangNaber

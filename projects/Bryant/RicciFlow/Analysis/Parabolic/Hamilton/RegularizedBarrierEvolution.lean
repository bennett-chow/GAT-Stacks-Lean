/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.RegularizedBarrier

/-! # Differential cancellation for the exact regularized Hamilton barrier -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem time_diff {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ)) (x : M) :
    DifferentiableAt ℝ (fun r => f r x) t := by
  have h := (hf.contMDiffAt (x := (t, x))
    ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp t
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := x)))
  exact (contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)

/-- The regularized barrier is a subsolution for its correctly adjusted
potential. All information and entropy inputs are the actual functions. -/
theorem regularized_hamilton_barrier_evolution_le
    {U : Set ℝ} (hU : IsOpen U) {t ε A K G Q T a : ℝ} (ht : t ∈ U)
    (hε : 0 < ε) (hK : 0 ≤ K) (hG : 0 ≤ G) (hQ : 0 ≤ Q)
    (helapsed : t - a ∈ Icc 0 T)
    (g : ℝ → SmoothRiemannianMetric I M) (hg : LocallySmoothOn g U)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (U ×ˢ univ))
    (hpos : ∀ r ∈ U, ∀ y : M, 0 ≤ u r y)
    (q : M → ℝ) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hheat : ∀ y : M, HasDerivAt (fun r => u r y)
      (laplacian (metricCov (g t)) (g t) (u t) y - q y * u t y) t)
    (x : M) (S : Tensor0SSpace 2 I x)
    (hgdot : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * S (vec2 X Y)) t)
    (hS : ∀ v : TangentSpace I x,
      S (vec2 v v) - metricRicciAt (g t) x (vec2 v v) ≤ K * (g t).inner x v v)
    (hqabs : |q x| ≤ Q)
    (hqgrad : (g t).inner x (gradientFun (g t) q x) (gradientFun (g t) q x) ≤ G) :
    deriv (fun r => regularizedHamiltonBarrier g u ε A K G Q T a r x) t -
      laplacian (metricCov (g t)) (g t) (regularizedHamiltonBarrier g u ε A K G Q T a t) x +
      regularizedPotential q (u t) ε x * regularizedHamiltonBarrier g u ε A K G Q T a t x ≤ 0 := by
  let w := fun r y => u r y + ε
  let e := regularizedInformation g u ε
  let s := fun r y => hamiltonEntropy (A + ε) (w r y)
  have hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry w) (U ×ˢ univ) := hu.add contMDiffOn_const
  have he := regularizedInformation_contMDiffOn g hg hu hε hpos
  have hwpos (r : ℝ) (hr : r ∈ U) (y : M) : 0 < w r y :=
    add_pos_of_nonneg_of_pos (hpos r hr y) hε
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry s) (U ×ˢ univ) :=
    hw.mul ((contMDiffOn_const (c := Real.log (A + ε))).sub
      (hw.log (fun p hp => (hwpos p.1 hp.1 p.2).ne')))
  have slice (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry f) (U ×ˢ univ)) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t) :=
    hf.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨ht, mem_univ y⟩)
  have heq := regularized_heat_equation (g t) u q ((slice u hu).of_le (by simp)) x
    (hwpos t ht x).ne' (hheat x)
  have hinfo := regularized_information_evolution_le hU ht hε g (hu.of_le (by simp))
    (slice u hu) q hq hpos x S hgdot hheat hQ hS hqabs hqgrad
  have hent := potential_hamilton_entropy_evolution (g t) w (A + ε)
    (slice w hw) (regularizedPotential q (u t) ε) x (hwpos t ht x) heq
  have hqb : -Q ≤ regularizedPotential q (u t) ε x :=
    (abs_le.mp (regularizedPotential_abs_le q (u t) hε x (hpos t ht x) hqabs)).1
  apply hamilton_barrier_evolution_le (g t) e s w
    (by positivity : 0 ≤ 2 * K + 1 + 2 * Q ^ 2) (mul_nonneg (by norm_num) hG)
    helapsed x (regularizedPotential q (u t) ε x) hqb
    ((slice e he).of_le (by simp)) ((slice s hs).of_le (by simp))
    ((slice w hw).of_le (by simp)) (time_diff hU ht he x) (time_diff hU ht hs x)
    heq.differentiableAt
    (div_nonneg (metric_inner_self_nonneg (g t) x _) (hwpos t ht x).le)
    (hwpos t ht x).le hinfo
  · change deriv (fun r => s r x) t - laplacian (LeviCivita (g t)) (g t) (s t) x =
      e t x - regularizedPotential q (u t) ε x * s t x +
        regularizedPotential q (u t) ε x * w t x at hent
    linarith only [hent]
  · rw [heq.deriv]
    ring

end RicciFlow.Analysis.Parabolic

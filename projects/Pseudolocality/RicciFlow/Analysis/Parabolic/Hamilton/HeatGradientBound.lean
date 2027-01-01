/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.ForwardRicciFlow
import RicciFlow.Geometry.Flow.RicciFlow.HamiltonGeometry

/-! # Complete forward Ricci-flow Hamilton estimate from actual curvature bounds -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- The entropy expression in Hamilton's estimate is at most the amplitude.
This scalar inequality retains the quadratic amplitude scaling after multiplying
by the positive solution. -/
theorem hamiltonEntropy_add_le_amplitude {A z : ℝ} (hA : 0 < A) (hz : 0 < z) :
    hamiltonEntropy A z + z ≤ A := by
  have he := Real.log_le_sub_one_of_pos (div_pos hA hz)
  rw [Real.log_div hA.ne' hz.ne'] at he
  have hh := mul_le_mul_of_nonneg_left he hz.le
  dsimp only [hamiltonEntropy]
  have hd : z * (A / z - 1) = A - z := by field_simp
  rw [hd] at hh
  linarith

/-- A bounded nonnegative forward heat solution has a global gradient bound
with quadratic amplitude scaling, including zero values of the solution.
No positive lower bound or initial gradient bound is assumed. -/
theorem forward_heat_gradient_square_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a b T B A : ℝ}
    (hab : a < b) (hT : b - a ≤ T) (hn : 2 ≤ Module.finrank ℝ E) (hB : 0 ≤ B)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hc : ∀ t ∈ Icc a b, RiemannianMetricComplete (g t))
    (hRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 0 (g t) x ≤ B)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Icc a b ×ˢ univ))
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x)
    (hA : ∀ t ∈ Icc a b, ∀ x, u t x ≤ A)
    (hheat : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (metricCov (g t)) (g t) (u t) x) t) :
    ∀ t ∈ Ioc a b, ∀ x,
      (t - a) * (g t).inner x (gradientFun (g t) (u t) x)
        (gradientFun (g t) (u t) x) ≤ Real.exp T * A ^ 2 := by
  intro t ht x
  have ht' : t ∈ Icc a b := Ioc_subset_Icc_self ht
  have hAnonneg : 0 ≤ A := (hpos t ht' x).trans (hA t ht' x)
  have hreg (ε : ℝ) (hε : 0 < ε) :
      (t - a) * (g t).inner x (gradientFun (g t) (u t) x)
        (gradientFun (g t) (u t) x) ≤ Real.exp T * (ε + A)^2 := by
    let w := fun r y => ε + u r y
    have hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry w)
        (Icc a b ×ˢ univ) := contMDiffOn_const.add hu
    have hws (r : ℝ) (hr : r ∈ Icc a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨hr, mem_univ y⟩)
    have hweq (r : ℝ) (hr : r ∈ Ioo a b) (y : M) : HasDerivAt (fun q => w q y)
        (laplacian (metricCov (g r)) (g r) (w r) y) r := by
      have hd := (hheat r hr y).const_add ε
      change HasDerivAt (fun q => ε + u q y) _ r
      rw [laplacian_add_const (metricCov (g r)) (g r) ε
        (Filter.Eventually.of_forall ((hws r (Ioo_subset_Icc_self hr)).mdifferentiable (by simp)))
        (gradientFun_mdiffAt (g r) (hws r (Ioo_subset_Icc_self hr)) y)]
      exact hd
    have hh := forward_ricci_flow_hamilton g hab hT hn hB hflow hc hRm w hw
      (fun r hr y => add_nonneg hε.le (hpos r hr y))
      (fun r hr y => add_le_add le_rfl (hA r hr y)) hweq t ht x
      (add_pos_of_pos_of_nonneg hε (hpos t ht' x))
    have hwpos : 0 < w t x := add_pos_of_pos_of_nonneg hε (hpos t ht' x)
    have hwe := hamiltonEntropy_add_le_amplitude (add_pos_of_pos_of_nonneg hε hAnonneg) hwpos
    have hi := hh.trans (mul_le_mul_of_nonneg_left hwe (Real.exp_pos T).le)
    have him := mul_le_mul_of_nonneg_right hi hwpos.le
    have hg : gradientFun (g t) (w t) x = gradientFun (g t) (u t) x := by
      change gradientFun (g t) (fun y => ε + u t y) x = _
      rw [gradientFun_add (g t) mdifferentiableAt_const
        ((hws t ht').mdifferentiable (by simp) x), gradientFun_const, zero_add]
    rw [hg] at him
    have hwa : w t x ≤ ε + A := add_le_add le_rfl (hA t ht' x)
    calc
      _ = ((t - a) * ((g t).inner x (gradientFun (g t) (u t) x)
          (gradientFun (g t) (u t) x) / w t x)) * w t x := by field_simp
      _ ≤ (Real.exp T * (ε + A)) * w t x := him
      _ ≤ (Real.exp T * (ε + A)) * (ε + A) :=
        mul_le_mul_of_nonneg_left hwa (mul_nonneg (Real.exp_pos T).le (by positivity))
      _ = _ := by ring
  have he : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      (t - a) * (g t).inner x (gradientFun (g t) (u t) x)
        (gradientFun (g t) (u t) x) ≤ Real.exp T * (ε + A)^2 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hreg ε hε
  have hl : Tendsto (fun ε : ℝ => Real.exp T * (ε + A)^2) (𝓝[>] 0)
      (𝓝 (Real.exp T * A^2)) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_add] using (tendsto_const_nhds.mul ((hid.add_const A).pow 2) :
      Tendsto (fun ε : ℝ => Real.exp T * (ε + A)^2) (𝓝[>] 0) (𝓝 (Real.exp T * (0 + A)^2)))
  exact ge_of_tendsto hl he

end RicciFlow.Analysis.Parabolic

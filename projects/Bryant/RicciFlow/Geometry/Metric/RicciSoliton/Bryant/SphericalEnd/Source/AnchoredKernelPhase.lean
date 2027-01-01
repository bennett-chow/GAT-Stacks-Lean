/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.KernelCirclePhase
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure
import RicciFlow.Geometry.Operator.Gradient.Affine
import DifferentialGeometry.Geometry.Operator.HessianAlgebra

/-!
# The height determined up to a constant phase on a regular slice

A single unit complex factor accounts for an arbitrary anchor. Choosing its
argument shifts the original height by a constant and preserves its gradient
and Hessian. The heat equations are tested only on chart times after the
initial slice, which may lie in a conull time domain with gaps.
-/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Topology Manifold ContDiff
namespace Bamler.MetricFlow.RegularChart

universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A height on the actual metric slice becomes a smooth affine function in
every regular chart when the kernel phase agrees up to a fixed rotation.
Only a time-almost-everywhere modulus on the chart after `a` is needed. -/
theorem parallel_lift_of_anchored_kernel_phase (φ : F.RegularChart)
    (a : I) (b : F.Slice a → ℝ) (hb : Measurable b) (K : ℝ)
    (hmod : ∀ᵐ r : ℝ, ∀ (hr : r ∈ φ.times) (har : (a : ℝ) < r) (y : φ.Carrier),
      ‖F.kernelHeightPhase a b ⟨r, φ.times_subset hr⟩ har.le (φ.slice ⟨r, hr⟩ y)‖ ^ 2 =
        Real.exp (-2 * K * (r - (a : ℝ))))
    {t : ℝ} (ht : t ∈ interior φ.times) (hat : (a : ℝ) < t)
    (f : F.Slice ⟨t, φ.times_subset (interior_subset ht)⟩ → ℝ) (hf : Continuous f)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hphase : ∀ y, Complex.exp (((f (φ.slice ⟨t, interior_subset ht⟩ y) : ℝ) : ℂ) * Complex.I) =
      ξ * ((Real.exp (K * (t - (a : ℝ))) : ℂ) *
        F.kernelHeightPhase a b _ hat.le (φ.slice ⟨t, interior_subset ht⟩ y))) :
    let v := f ∘ φ.slice ⟨t, interior_subset ht⟩
    ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ v ∧ ∀ y, normGradSqFun (φ.metric t) v y = K ∧
      ∀ u w : TangentSpace (𝓡 φ.dim) y, hessFun (φ.metric t) v y u w = 0 := by
  let J := φ.times ∩ Ioi (a : ℝ)
  have hJ : J ⊆ I := inter_subset_left.trans φ.times_subset
  have htJ : t ∈ interior J := by
    rw [interior_inter, isOpen_Ioi.interior_eq]
    exact ⟨ht,hat⟩
  let v := f ∘ φ.slice ⟨t,interior_subset ht⟩
  let u := fun y => v y - ξ.arg
  have hv : Continuous v := hf.comp (φ.continuous_slice _)
  have he : Complex.exp ((ξ.arg : ℂ) * Complex.I) = ξ := by
    simpa [hξ] using Complex.norm_mul_exp_arg_mul_I ξ
  have hn : ξ ≠ 0 := by intro h; simp [h] at hξ
  have hm : ∀ᵐ r : ℝ, ∀ (hr : r ∈ J) (hrφ : r ∈ φ.times) (y : φ.Carrier),
      ‖F.kernelHeightPhase a b ⟨r,hJ hr⟩ hr.2.le (φ.slice ⟨r,hrφ⟩ y)‖ ^ 2 =
        Real.exp (-2 * K * (r - (a : ℝ))) := by
    filter_upwards [hmod] with r hr h₁ h₂ y
    exact hr h₂ h₁.2 y
  have hp (y) : Complex.exp ((u y : ℂ) * Complex.I) =
      (Real.exp (K * (t - (a : ℝ))) : ℂ) *
        F.kernelHeightPhase a b _ hat.le (φ.slice ⟨t,interior_subset ht⟩ y) := by
    change Complex.exp (((v y - ξ.arg : ℝ) : ℂ) * Complex.I) = _
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, he]
    change Complex.exp (((f (φ.slice ⟨t,interior_subset ht⟩ y) : ℝ) : ℂ) * Complex.I) / ξ = _
    rw [hphase]
    field_simp
  obtain ⟨hs,h⟩ := φ.parallel_lift_of_kernel_height_phase hJ a (fun r hr => hr.2.le)
    b hb K hm htJ ht u (hv.sub continuous_const) hp
  have hu : (fun y => u y + ξ.arg) = v := funext fun y => sub_add_cancel _ _
  have hs' : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ v := hu ▸ hs.add contMDiff_const
  refine ⟨hs',fun y => ⟨?_, fun z w => ?_⟩⟩
  · exact (normGradSqFun_sub_const (φ.metric t) (hs'.mdifferentiable (by simp) y) ξ.arg).symm.trans
      (h y).1
  · have hh := hessFun_add_const (φ.metric t) (⟨u,hs⟩ : C^∞⟮𝓡 φ.dim, φ.Carrier; ℝ⟯)
      ξ.arg y z w
    change hessFun (φ.metric t) (fun p => u p + ξ.arg) y z w = _ at hh
    rw [hu] at hh
    exact hh.trans ((h y).2 z w)

end Bamler.MetricFlow.RegularChart

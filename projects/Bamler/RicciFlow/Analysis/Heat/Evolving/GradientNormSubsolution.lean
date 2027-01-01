/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientComparison
import RicciFlow.Analysis.Parabolic.HeatSquare
import RicciFlow.Geometry.Operator.Gradient.RegularizedLength
import RicciFlow.Geometry.Operator.Hessian.Kato

/-! # Regularized heat-gradient lengths are subsolutions

Bochner and Kato control the actual regularized length, including critical
points. The identity for its square avoids differentiating the norm at zero.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]

/-- The positive regularized gradient length of an actual heat solution
is a subsolution on a super-Ricci background. No compactness, kernel or
entropy assumption is required. -/
theorem heat_sqrt_gradient_energy_subsolution_of_superRicci
    {g : ℝ → SmoothRiemannianMetric I M} {a b s d t η : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (hdb : d ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s d ×ˢ univ))
    (ht : t ∈ Ioo s d) (hη : 0 < η)
    (hheat : ∀ y, HasDerivAt (fun r => u r y) (sliceLaplacian g t (u t) y) t)
    (hSR : ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g t) y V V ≤ deriv (fun r => (g r).inner y V V) t)
    (x : M) :
    deriv (fun r => Real.sqrt (normGradSqFun (g r) (u r) x + η)) t ≤
      sliceLaplacian g t (fun y => Real.sqrt (normGradSqFun (g t) (u t) y + η)) x := by
  let Q := fun r y => normGradSqFun (g r) (u r) y
  let w := fun r y => Real.sqrt (Q r y + η)
  have hmetric := hg.contMDiffOn.mono (prod_mono
    (show Ioo s d ⊆ Icc a b from fun r hr => ⟨has.trans hr.1.le, hr.2.le.trans hdb⟩)
    Subset.rfl)
  have hQ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry Q) (Ioo s d ×ˢ univ) :=
    RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within_normed
      g hmetric hu
  have hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Ioo s d ×ˢ univ) :=
    sqrt_gradient_energy_contMDiffOn_family g hmetric hu hη
  have hwat : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (t, x) :=
    hw.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hQt : DifferentiableAt ℝ (fun r => Q r x) t :=
    ((hQ.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp t
      (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt (by simp)
  have hus : ContMDiff I 𝓘(ℝ) ∞ (u t) := contMDiffOn_univ.mp
    (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun y _ => ⟨ht, mem_univ y⟩))
  have hQs : ContMDiff I 𝓘(ℝ) ∞ (Q t) := normGradSqFun_contMDiff (g t) hus
  have hsquare (r : ℝ) (y : M) : w r y ^ 2 = Q r y + η :=
    Real.sq_sqrt (add_nonneg (normGradSqFun_nonneg (g r) (u r) y) hη.le)
  have hid := heat_residual_sq_at (g t) (hwat.of_le (by simp))
  simp_rw [hsquare] at hid
  have hL : laplacian (LeviCivita (g t)) (g t) (fun y => Q t y + η) x =
      laplacian (LeviCivita (g t)) (g t) (Q t) x := by
    simpa only [sub_neg_eq_add] using laplacian_sub_const (LeviCivita (g t)) (g t) (-η)
      (hQs.mdifferentiable (by simp)) x
  rw [(hQt.hasDerivAt.add_const η).deriv, hL] at hid
  have hb := heat_gradient_sq_evolution hg has hdb u hu ht hheat x
  have hsr := hSR x (gradientFun (g t) (u t) x)
  have hk := normGradSq_sqrt_normGradSq_add_const_le_hessian (g t) hus hη x
  have hpos : 0 < 2 * w t x := mul_pos (by norm_num)
    (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (normGradSqFun_nonneg (g t) (u t) x) hη))
  change deriv (fun r => w r x) t ≤ laplacian (LeviCivita (g t)) (g t) (w t) x
  by_contra hbad
  have hpositive := mul_pos hpos (sub_pos.mpr (lt_of_not_ge hbad))
  change deriv (fun r => Q r x) t - laplacian (LeviCivita (g t)) (g t) (Q t) x = _ at hb
  change normGradSqFun (g t) (w t) x ≤ _ at hk
  linarith only [hid, hb, hsr, hk, hpositive]

end RicciFlow.Analysis.Heat.Evolving

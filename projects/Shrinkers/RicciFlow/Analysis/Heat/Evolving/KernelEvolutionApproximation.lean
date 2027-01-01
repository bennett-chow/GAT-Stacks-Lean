/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ConjugateEnergyBound
import RicciFlow.Analysis.Heat.Evolving.HeatTestVariance
import RicciFlow.Analysis.Parabolic.HeatResidualDifference

/-! # Energy approximation by the actual heat evolution

Evolve the initial value of a bounded smooth test. The difference has
zero initial data, is bounded by twice the test bound and has the negative
of its residual at interior times. The endpoint values of that residual
do not affect the spacetime integral.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual heat evolution of a bounded smooth test's initial value
has final square error plus twice its spacetime gradient error bounded by
four times the test bound times its L1 heat residual. Smoothness and
integrability of the evolution and difference are derived. No Ricci
equation or initial-endpoint heat equation is assumed. -/
theorem kernelEvolution_square_energy_error_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hbound : ∀ t ∈ Icc s d, ∀ x, |u t x| ≤ C) :
    let v := kernelEvolution g K s (u s)
    let ν := fun t => conjugateKernelMeasure g K T p t
    (∫ x, (v d x - u d x) ^ 2 ∂ν d) +
        2 * (∫ t in s..d, ∫ x, normGradSqFun (g t) (fun y => v t y - u t y) x ∂ν t) ≤
      4 * C * (∫ t in s..d, ∫ x,
        |derivWithin (fun r => u r x) (Icc s d) t -
          laplacian (LeviCivita (g t)) (g t) (u t) x| ∂ν t) := by
  dsimp only
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp
  let v := kernelEvolution g K s (u s)
  let w := fun t x => v t x - u t x
  let ν := fun t => conjugateKernelMeasure g K T p t
  have hsb : s < b := hsd.trans_lt (hdT.trans_le hTb)
  have hus (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
    contMDiffOn_univ.mp (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩))
  have hu₀ := hus s ⟨le_rfl, hsd⟩
  have hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ) :=
    (hK.smoothInitial s ⟨has, hsb⟩ (u s) hu₀).mono
      (prod_mono (Icc_subset_Icc le_rfl (hdT.le.trans hTb)) Subset.rfl)
  have hvs (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (v t) :=
    contMDiffOn_univ.mp (hv.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩))
  have hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s d ×ˢ univ) :=
    hv.sub hu
  have hwbound (t : ℝ) (ht : t ∈ Icc s d) (x : M) : |w t x| ≤ 2 * C := by
    have hvbound := kernelEvolution_abs_le hK has ht.1 (ht.2.trans (hdT.le.trans hTb))
      hu₀.continuous (hbound s ⟨le_rfl, hsd⟩) x
    exact (abs_sub _ _).trans (by linarith only [hvbound, hbound t ht x])
  have he := conjugate_square_energy_le_of_abs_le hK hg has hsd hdT hTb p w hw hwbound
  have hres : (∫ t in s..d, ∫ x,
      |derivWithin (fun r => w r x) (Icc s d) t -
        laplacian (LeviCivita (g t)) (g t) (w t) x| ∂ν t) =
      ∫ t in s..d, ∫ x,
        |derivWithin (fun r => u r x) (Icc s d) t -
          laplacian (LeviCivita (g t)) (g t) (u t) x| ∂ν t := by
    apply intervalIntegral.integral_congr_Ioo_of_le hsd
    intro t ht
    apply integral_congr_ae
    filter_upwards with x
    have hveq := (hK.solvesContinuousData s ⟨has, hsb⟩ (u s) hu₀.continuous).equation t
      ⟨ht.1, ht.2.trans (hdT.trans_le hTb)⟩ x
    have huat : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (t, x) :=
      (hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).contMDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
    have hut : DifferentiableAt ℝ (fun r => u r x) t :=
      (huat.comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt
        (by simp)
    have hh := heat_residual_sub_linear_time (g t) v u (hvs t (Ioo_subset_Icc_self ht))
      (hus t (Ioo_subset_Icc_self ht)) hveq.differentiableAt hut T 0
    simp only [zero_mul, sub_zero, add_zero] at hh
    dsimp only [w]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), hh]
    have hveq' : deriv (fun r => v r x) t -
        laplacian (LeviCivita (g t)) (g t) (v t) x = 0 := sub_eq_zero.mpr hveq.deriv
    rw [hveq', zero_sub, abs_neg]
  change (∫ x, w d x ^ 2 ∂ν d) +
    2 * (∫ t in s..d, ∫ x, normGradSqFun (g t) (w t) x ∂ν t) ≤
    (∫ x, w s x ^ 2 ∂ν s) + 2 * (2 * C) * _ at he
  rw [hres] at he
  have hw₀ : w s = 0 := by funext x; simp [w, v]
  rw [hw₀] at he
  simpa only [Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), integral_zero,
    zero_add, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using he

end RicciFlow.Analysis.Heat.Evolving

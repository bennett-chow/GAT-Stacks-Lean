/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569KernelSplit
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelPositive
import DifferentialGeometry.Geometry.Operator.GradientPairingRegularity

/-! # Theorem 15.69, (15.71): the two continuity leaves (K-C-L) and (K-C-R)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), identity (15.71) (l.5589). The last sentence of its
proof (l.5723, "since `u^∞` was arbitrary") needs the two sides of the defect of (15.71) to be
continuous in the second point. Both are classical consequences of Bamler II, Theorem 9.12(f)
(`K` is smooth and positive on `{(x; y) ∈ ℛ × ℛ : 𝔱(x) > 𝔱(y)}`).

## Results

* `contMDiff_thm1569Potential_slice`: `f = -log K(x₀; ·) - (n/2) log(4πτ)` is smooth on every
  chart slice before `𝔱(x₀)` (`K(x₀; ·) > 0` on `ℛ`, `MetricFlowPair.regularPartHeatKernel_pos`).
* `thm1569KernelDefectLeftContinuous : Thm1569KernelDefectLeftContinuousStatement E` (K-C-L):
  the time derivative is `continuous_deriv_chartValue_kernel_left`; the pairing of `∇f(p₁)` with
  the first-variable gradient of the jointly smooth `K(c₁(·, s₁); c₀(p, s₀))` is continuous in
  `p` (`contMDiffOn_inner_gradient_prod_of_isOpen` on `c₀ × c₁`).
* `thm1569KernelDefectRightContinuous : Thm1569KernelDefectRightContinuousStatement E` (K-C-R):
  the time derivative is `-(ΔK - RK)` (`hasDerivAt_chartValue_kernel_right_eq`), and `∇f · ∇K`
  is the pairing of two smooth slice functions.

No hypothesis of the setting beyond `R.times = Iic 0` (from `IsLimitRowSlabLimit`) is used:
neither (15.70) nor case (b) enters the continuity.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **The potential `f` of `ν_{x₀}` is smooth on chart slices before `𝔱(x₀)`**: the slice
`K(x₀; c(·, s))` is smooth (conjugate heat equation, `hasDerivAt_chartValue_kernel_right_eq`)
and positive (`MetricFlowPair.regularPartHeatKernel_pos`), so its logarithm is smooth. -/
theorem contMDiff_thm1569Potential_slice {I₀ : Set ℝ} (P : MetricFlowPair.{u} I₀)
    (hI : P.times.OrdConnected) (hIl : ∀ t ∈ P.times, ∃ s ∈ P.times, s < t) (n : ℕ)
    (x₀ : P.flow.SpaceTime) (c : P.flow.RegularChart) {s : ℝ} (hs : s ∈ interior c.times)
    (hsx : s < x₀.time) :
    ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞
      (fun q => thm1569Potential P.flow n x₀ (c.toSpaceTime (q, ⟨s, interior_subset hs⟩))) := by
  have hk := (hasDerivAt_chartValue_kernel_right_eq hI hIl x₀ c hs hsx).1
  have hk' : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞
      (fun q => P.flow.regularPartHeatKernel x₀ (c.toSpaceTime (q, ⟨s, interior_subset hs⟩))) :=
    hk.congr fun q => (c.chartValue_of_mem _ (interior_subset hs) q).symm
  have hpos : ∀ q : c.Carrier,
      0 < P.flow.regularPartHeatKernel x₀ (c.toSpaceTime (q, ⟨s, interior_subset hs⟩)) :=
    fun q => P.regularPartHeatKernel_pos hI hIl
      ⟨c, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs),
        ⟨(q, ⟨s, interior_subset hs⟩), rfl⟩⟩ hsx
  have hlog : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => Real.log
      (P.flow.regularPartHeatKernel x₀ (c.toSpaceTime (q, ⟨s, interior_subset hs⟩)))) :=
    fun q => (Real.contDiffAt_log.mpr (hpos q).ne').contMDiffAt.comp q (hk' q)
  have hconst : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q : c.Carrier => (n : ℝ) / 2 *
      Real.log (4 * Real.pi * ((x₀.time : ℝ) -
        ((c.toSpaceTime (q, ⟨s, interior_subset hs⟩)).time : ℝ)))) := by
    simp only [RegularChart.toSpaceTime_time]
    exact contMDiff_const
  exact hlog.neg.sub hconst

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Leaf (K-C-L)**: `p ↦ τ₁ ((∂_𝔱 - ∇f)_{x₁} K)(x₁; c₀(p, s₀))` is continuous (Bamler II,
Theorem 9.12(f)). -/
theorem thm1569KernelDefectLeftContinuous :
    Thm1569KernelDefectLeftContinuousStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ R.times := by rw [hRt]; exact mem_Iic.2 le_rfl
  have hs₁0 : s₁ < 0 := hx₀ ▸ h1x
  have hO₁ : s₁ ∈ c₁.openTimes :=
    ⟨interior_subset h₁, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₁)⟩
  have hO₀ : s₀ ∈ c₀.openTimes :=
    ⟨interior_subset h₀, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₀)⟩
  have hD := continuous_deriv_chartValue_kernel_left hRo hRl c₁ c₀ h₁ h₀ h0 hs₁0 h01 p₁
  -- the potential on the slice `c₁(·, s₁)`
  have hf := contMDiff_thm1569Potential_slice R hRo hRl (Module.finrank ℝ E) x₀ c₁ h₁ h1x
  -- the kernel, jointly in `(p, q) ∈ c₀ × c₁`
  let H : c₀.Carrier → c₁.Carrier → ℝ := fun p q => R.flow.regularPartHeatKernel
    (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩)) (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))
  have hH : ContMDiff ((𝓡 c₀.dim).prod (𝓡 c₁.dim)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry H) := by
    have hj := contMDiffOn_regularPartHeatKernel_chartProd hRo hRl c₁ c₀ h0
    have hι : ContMDiff ((𝓡 c₀.dim).prod (𝓡 c₁.dim))
        ((𝓘(ℝ, ℝ).prod (𝓡 c₁.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))) ∞
        (fun z : c₀.Carrier × c₁.Carrier => ((s₁, z.2), (s₀, z.1))) :=
      (contMDiff_const.prodMk contMDiff_snd).prodMk (contMDiff_const.prodMk contMDiff_fst)
    refine contMDiffOn_univ.1 ((hj.comp hι.contMDiffOn ?_).congr ?_)
    · rintro z -
      exact ⟨hO₁, hO₀, h01, hs₁0⟩
    · rintro ⟨p, q⟩ -
      simp only [Function.comp_apply, Function.uncurry_apply_pair, H,
        c₀.chartValue_of_mem _ (interior_subset h₀), c₁.chartValue_of_mem _ (interior_subset h₁)]
  have hP := contMDiffOn_inner_gradient_prod_of_isOpen (IP := 𝓡 c₀.dim) (c₁.metric s₁)
    (f := fun _ q => thm1569Potential R.flow (Module.finrank ℝ E) x₀
      (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))) (h := H) isOpen_univ
    (hf.comp contMDiff_snd).contMDiffOn hH.contMDiffOn
  have hinner := (contMDiffOn_univ.1 hP).continuous.comp
    (continuous_id.prodMk continuous_const : Continuous fun p : c₀.Carrier => (p, p₁))
  unfold thm1569KernelDefectLeft
  exact continuous_const.mul (hD.sub hinner)

/-- **Leaf (K-C-R)**: `p ↦ τ₀ ((∂_𝔱 - ∇f)_x K)(x₁; x) - (n/2) K(x₁; x)` at `x = c₀(p, s₀)` is
continuous (Bamler II, Theorem 9.12(f)). -/
theorem thm1569KernelDefectRightContinuous :
    Thm1569KernelDefectRightContinuousStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have : T2Space c₀.Carrier := c₀.t2Space
  let x₁ := c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩)
  have hs₀x : s₀ < x₁.time := h01
  obtain ⟨hk, hder⟩ := hasDerivAt_chartValue_kernel_right_eq hRo hRl x₁ c₀ h₀ hs₀x
  have hk' : ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞
      (fun q => R.flow.regularPartHeatKernel x₁ (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) :=
    hk.congr fun q => (c₀.chartValue_of_mem _ (interior_subset h₀) q).symm
  have hD : Continuous fun p => deriv (fun σ => c₀.chartValue
      (fun z => R.flow.regularPartHeatKernel x₁ z) σ p) s₀ := by
    have hc : Continuous fun p => -(sliceLaplacian c₀.metric s₀
        (c₀.chartValue (R.flow.regularPartHeatKernel x₁) s₀) p -
          metricScalarAt (c₀.metric s₀) p *
            c₀.chartValue (R.flow.regularPartHeatKernel x₁) s₀ p) :=
      ((contMDiff_laplacian_leviCivita (c₀.metric s₀) hk).continuous.sub
        ((metricScalar_smooth (c₀.metric s₀)).continuous.mul hk.continuous)).neg
    exact hc.congr fun p => (hder p).deriv.symm
  have hf := contMDiff_thm1569Potential_slice R hRo hRl (Module.finrank ℝ E) x₀ c₀ h₀
    (h01.trans h1x)
  have hP := contMDiffOn_inner_gradient_prod_of_isOpen (IP := 𝓘(ℝ, ℝ)) (P := ℝ) (c₀.metric s₀)
    (f := fun _ q => thm1569Potential R.flow (Module.finrank ℝ E) x₀
      (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩)))
    (h := fun _ q => R.flow.regularPartHeatKernel x₁
      (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) isOpen_univ
    (hf.comp contMDiff_snd).contMDiffOn (hk'.comp contMDiff_snd).contMDiffOn
  have hinner := (contMDiffOn_univ.1 hP).continuous.comp
    (continuous_const.prodMk continuous_id : Continuous fun p : c₀.Carrier => ((0 : ℝ), p))
  unfold thm1569KernelDefectRight
  exact (continuous_const.mul (hD.sub hinner)).sub (continuous_const.mul hk'.continuous)

/-- **(K-C)**: the defect of (15.71) is continuous in the second point. -/
theorem thm1569KernelDefectContinuous : Thm1569KernelDefectContinuousStatement.{u} E :=
  thm1569KernelDefectContinuous_of_sides thm1569KernelDefectLeftContinuous
    thm1569KernelDefectRightContinuous

/-- **`hK` over the two weak leaves** (K-W-L), (K-W-R) alone. -/
theorem thm1569Kernel_of_weakLeaves (hL : Thm1569KernelWeakLeftStatement.{u} E)
    (hR : Thm1569KernelWeakRightStatement.{u} E) : Thm1569KernelStatement.{u} E :=
  thm1569Kernel_of_leaves hL hR thm1569KernelDefectLeftContinuous
    thm1569KernelDefectRightContinuous

end RicciFlow.Bamler.Structure

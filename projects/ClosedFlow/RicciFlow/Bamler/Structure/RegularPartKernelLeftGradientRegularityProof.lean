/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550KernelIdentityChildren
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelTwoVariableJoint
import RicciFlow.Geometry.Manifold.ParameterDerivatives

/-! # The first-variable gradient of the heat kernel is continuous in the second variable

Proof of the generic child `RegularPartKernelLeftGradientRegularityStatement`
(`Thm1550KernelIdentityChildren.lean`) of Bamler III, Theorem 15.50 (iv); the spatial analogue
of `continuous_deriv_chartValue_kernel_left`. The kernel is jointly smooth on chart products
(`contMDiffOn_regularPartHeatKernel_chartProd`, Bamler II, Theorem 9.12(f)), so
`G(q, p) = K(c₁(q, s₁); c₀(p, s₀))` is smooth on `c₁ × c₀`. The pairing
`⟨∇_q G(·, p)|_{p₁}, w⟩ = dG(·, p)_{p₁}(w)` is, in the extended chart of `c₁` at `p₁`, the
first-variable Fréchet derivative of a jointly smooth function applied to the fixed vector `w`
(`ContMDiffAt.fderiv_fst`), hence continuous in `p`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **`RegularPartKernelLeftGradientRegularityStatement` holds.** For regular charts `c₁`, `c₀`
and interior chart times `s₀ < s₁ < T ∈ I`, the map
`p ↦ ⟨∇_q K(c₁(q, s₁); c₀(p, s₀))|_{q = p₁}, w⟩_{g_{s₁}}` is continuous. -/
theorem regularPartKernelLeftGradientRegularity :
    RegularPartKernelLeftGradientRegularityStatement.{u} := by
  intro I F hI hIl c₁ c₀ s₁ s₀ T h₁ h₀ hT hs₁T h01 p₁ w
  have hO₁ : s₁ ∈ c₁.openTimes :=
    ⟨interior_subset h₁, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₁)⟩
  have hO₀ : s₀ ∈ c₀.openTimes :=
    ⟨interior_subset h₀, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₀)⟩
  let G : c₁.Carrier × c₀.Carrier → ℝ := fun q => F.regularPartHeatKernel
    (c₁.toSpaceTime (q.1, ⟨s₁, interior_subset h₁⟩))
    (c₀.toSpaceTime (q.2, ⟨s₀, interior_subset h₀⟩))
  -- joint smoothness of the kernel on the product of the two chart slices
  have hG : ContMDiff ((𝓡 c₁.dim).prod (𝓡 c₀.dim)) 𝓘(ℝ, ℝ) ∞ G := by
    have hj := contMDiffOn_regularPartHeatKernel_chartProd hI hIl c₁ c₀ hT
    have hι : ContMDiff ((𝓡 c₁.dim).prod (𝓡 c₀.dim))
        ((𝓘(ℝ, ℝ).prod (𝓡 c₁.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))) ∞
        (fun q : c₁.Carrier × c₀.Carrier => ((s₁, q.1), (s₀, q.2))) :=
      (contMDiff_const.prodMk contMDiff_fst).prodMk (contMDiff_const.prodMk contMDiff_snd)
    refine ContMDiff.congr (hj.comp_contMDiff hι fun _ => ⟨hO₁, hO₀, h01, hs₁T⟩) fun q => ?_
    simp only [Function.comp_apply, G, c₁.chartValue_of_mem _ (interior_subset h₁),
      c₀.chartValue_of_mem _ (interior_subset h₀)]
  -- the same function in the extended chart of `c₁` at `p₁`
  let e₁ := extChartAt (𝓡 c₁.dim) p₁ p₁
  let Φ : EuclideanSpace ℝ (Fin c₁.dim) × c₀.Carrier → ℝ :=
    fun q => G ((extChartAt (𝓡 c₁.dim) p₁).symm q.1, q.2)
  have hΦ : ContMDiffOn ((𝓡 c₁.dim).prod (𝓡 c₀.dim)) 𝓘(ℝ, ℝ) ∞ Φ
      ((extChartAt (𝓡 c₁.dim) p₁).target ×ˢ univ) := by
    have hm : ContMDiffOn ((𝓡 c₁.dim).prod (𝓡 c₀.dim)) ((𝓡 c₁.dim).prod (𝓡 c₀.dim)) ∞
        (fun q : EuclideanSpace ℝ (Fin c₁.dim) × c₀.Carrier =>
          ((extChartAt (𝓡 c₁.dim) p₁).symm q.1, q.2))
        ((extChartAt (𝓡 c₁.dim) p₁).target ×ˢ univ) :=
      ((contMDiffOn_extChartAt_symm p₁).comp contMDiffOn_fst fun _ hq => hq.1).prodMk
        contMDiffOn_snd
    exact hG.comp_contMDiffOn hm
  have he₁ : e₁ ∈ (extChartAt (𝓡 c₁.dim) p₁).target := mem_extChartAt_target p₁
  have hopen : IsOpen ((extChartAt (𝓡 c₁.dim) p₁).target ×ˢ (univ : Set c₀.Carrier)) :=
    (isOpen_extChartAt_target p₁).prod isOpen_univ
  have hD : Continuous fun p : c₀.Carrier => fderiv ℝ (fun z => Φ (z, p)) e₁ := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have h := (hΦ.contMDiffAt (hopen.mem_nhds (mk_mem_prod he₁ (mem_univ p)))).fderiv_fst
      (m := ∞) (by simp)
    exact h.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  refine (hD.clm_apply (continuous_const (y := (w : EuclideanSpace ℝ (Fin c₁.dim))))).congr
    fun p => ?_
  -- the pairing with the gradient is the chart derivative
  rw [inner_gradientFun]
  have hmd : MDifferentiableAt (𝓡 c₁.dim) 𝓘(ℝ, ℝ) (fun q => G (q, p)) p₁ :=
    (hG.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) p₁
  change fderiv ℝ (fun z => Φ (z, p)) e₁ w =
    mfderiv (𝓡 c₁.dim) 𝓘(ℝ, ℝ) (fun q => G (q, p)) p₁ w
  rw [hmd.mfderiv_abuse, (𝓡 c₁.dim).range_eq_univ, fderivWithin_univ]
  rfl

end RicciFlow.Bamler.Structure

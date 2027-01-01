/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMixedHeatGradientResidual
import RicciFlow.Geometry.Flow.RicciFlow.ConjugateHeatGradientEnergy
import RicciFlow.Analysis.Heat.Evolving.AbsoluteResidualIntegral
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # Directional differentiation of heat tests on the original closed flows

Bamler III v2, proof of Theorem `Thm_limit_from_strong_splitting`, before
`eq_K_infty_spatial_symm`. Evolve the directional derivative of the initial
test by the same heat equation as the test. The discrepancy from the pairing
at the final time is controlled by the splitting coordinate's Hessian
energy and the test's initial gradient energy, on the prescribed kernel.
-/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Comparing the evolved initial directional derivative with the final
gradient pairing only costs the Hessian of the strong coordinate and the
initial gradient of the test. All three heat solutions are on one closed row. -/
theorem closedLine_heat_directional_commutator_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a B s d T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a B K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a B)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTB : T ≤ B)
    (hflow : Ioo s d ⊆ J.regular) (hcarrier : Icc s d ⊆ J.carrier)
    (p : M) (y u v : ℝ → M → ℝ) :
    let g := S.base.metric
    let ν := fun t => conjugateKernelMeasure g K T p t
    let heat := fun (w : ℝ → M → ℝ) =>
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s d ×ˢ univ) ∧
        ∀ t ∈ Ioo s d, ∀ x, HasDerivAt (fun q => w q x) (sliceLaplacian g t (w t) x) t
    let P := fun t x => (g t).inner x (gradientFun (g t) (y t) x) (gradientFun (g t) (u t) x)
    heat y → heat u → heat v → (∀ x, v s x = P s x) →
      (∫ x, |v d x - P d x| ∂ν d) ≤
        2 * Real.sqrt (∫ t in s..d, ∫ x, normSq0S (g t) x 2
          (hessTensorAt (g t) (y t) x) ∂ν t) *
        Real.sqrt ((∫ x, normGradSqFun (g s) (u s) x ∂ν s) / 2) := by
  intro g ν heat P hy hu hv hseed
  let W := fun t x => v t x - P t x
  have htime : Icc s d ⊆ Icc a B := Icc_subset_Icc has (hdT.le.trans hTB)
  have hP : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry P) (Icc s d ×ˢ univ) :=
    gradient_pairing_contMDiffOn_family g (hg.contMDiffOn.mono (prod_mono htime subset_rfl))
      y u hy.1 hu.1
  have hW : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry W) (Icc s d ×ˢ univ) :=
    hv.1.sub hP
  let residual (w : ℝ → M → ℝ) (t : ℝ) (x : M) :=
    derivWithin (fun q => w q x) (Icc s d) t - sliceLaplacian g t (w t) x
  have he (t : ℝ) (ht : t ∈ Ioo s d) (x : M) : |residual W t x| = |residual P t x| := by
    have hnhds := Icc_mem_nhds ht.1 ht.2
    have hpt : DifferentiableAt ℝ (fun q => P q x) t :=
      ((hP.comp (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun q hq => ⟨hq, mem_univ x⟩)).contDiffOn.contDiffAt hnhds).differentiableAt (by simp)
    have slice {f : ℝ → M → ℝ} (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (Function.uncurry f) (Icc s d ×ˢ univ)) : ContMDiff I 𝓘(ℝ) ∞ (f t) :=
      contMDiffOn_univ.mp (hf.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun z _ => ⟨Ioo_subset_Icc_self ht, mem_univ z⟩))
    have hl := laplacian_sub_at_of_contMDiffAt (LeviCivita (g t)) (g t)
      (x := x) (slice hv.1).contMDiffAt (slice hP).contMDiffAt
    have hw := ((hv.2 t ht x).sub hpt.hasDerivAt).deriv
    change deriv (fun q => v q x - P q x) t = _ at hw
    dsimp only [W, residual]
    rw [derivWithin_of_mem_nhds hnhds, derivWithin_of_mem_nhds hnhds, hw]
    simp only [sliceLaplacian, hl]
    calc
      _ = |-(deriv (fun q => P q x) t - laplacian (LeviCivita (g t)) (g t) (P t) x)| :=
        congrArg abs (by ring)
      _ = _ := abs_neg _
  have hb := conjugate_integral_abs_le_initial_add_heat_residual hK hg has hsd hdT hTB p W hW
  have hi : (∫ x, |W s x| ∂ν s) = 0 := by simp only [W, hseed, sub_self, abs_zero, integral_zero]
  change (∫ x, |W d x| ∂ν d) ≤ (∫ x, |W s x| ∂ν s) +
    ∫ t in s..d, ∫ x, |residual W t x| ∂ν t at hb
  rw [hi, zero_add] at hb
  have hsame : (∫ t in s..d, ∫ x, |residual W t x| ∂ν t) =
      ∫ t in s..d, ∫ x, |residual P t x| ∂ν t :=
    intervalIntegral.integral_congr_Ioo_of_le hsd fun t ht =>
      integral_congr_ae (ae_of_all _ (he t ht))
  have hR := mixed_heatGradient_residual_integral_le S hS hK hg has hsd hdT hTB hflow hcarrier
    p y u hy.1 hu.1 hy.2 hu.2
  have hbochner := conjugate_heat_gradient_energy S hS hK hg has hsd hdT hTB hflow hcarrier
    p u hu.1 hu.2
  have hfinal : 0 ≤ ∫ x, normGradSqFun (g d) (u d) x ∂ν d :=
    integral_nonneg fun x => normGradSqFun_nonneg _ _ _
  apply ((hb.trans_eq hsame).trans hR).trans
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  linarith only [hbochner, hfinal]

end RicciFlow.VolumeDichotomy

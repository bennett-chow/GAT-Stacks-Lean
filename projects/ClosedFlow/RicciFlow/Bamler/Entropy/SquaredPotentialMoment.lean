/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PotentialMomentEvolution
import RicciFlow.Bamler.Entropy.PointedScalarSoliton
import RicciFlow.Analysis.Parabolic.HeatSquare

/-! # Evolution of the scaled squared-test potential moment

This is the combined-integrand form of Bamler III
`eq_ddtau_f_n2_W_u2`, before centering the gradient energy.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The derivative of the actual scaled squared-test potential moment,
with exact bracket and scalar-trace errors. The test is only locally smooth
in time; no selfsimilarity, entropy bound, or derivative identity is assumed. -/
theorem integral_scaled_sq_kernelPotential_hasDerivAt_on
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    {V : Set ℝ} (hVo : IsOpen V) (hV : V ⊆ Ioo a T) (ht : t ∈ V)
    (hTb : T ≤ b) (p : M) (W : ℝ) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (V ×ˢ univ)) :
    let f := fun r => kernelPotential S.base.metric K r T p
    let c := (Module.finrank ℝ E : ℝ) / 2 + W
    let g := S.base.metric t
    let τ := T - t
    HasDerivAt (fun r => ∫ x, (T - r)⁻¹ * u r x ^ 2 * (f r x - c)
      ∂conjugateKernelMeasure S.base.metric K T p r)
      ((τ ^ 2)⁻¹ * (∫ x, u t x ^ 2 *
        (perelmanDifferentialBracket g τ (f t) x - W -
          2 * kernelSolitonTrace S.base.metric K t T p x) +
        2 * τ * (u t x * (deriv (fun r => u r x) t - sliceLaplacian S.base.metric t (u t) x) -
          normGradSqFun g (u t) x) * (f t x - c)
        ∂conjugateKernelMeasure S.base.metric K T p t)) t := by
  let c := (Module.finrank ℝ E : ℝ) / 2 + W
  let ψ := fun r x => (T - r)⁻¹ * u r x ^ 2
  have hψ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry ψ) (V ×ˢ univ) :=
    ((contMDiffOn_const.sub contMDiff_fst.contMDiffOn).inv₀
      (fun z hz => ne_of_gt (sub_pos.mpr (hV hz.1).2))).mul (hu.pow 2)
  have hd := integral_kernelPotential_test_hasDerivAt_on S hS hflow hg hK
    hVo hV ht hTb p c hψ
  apply hd.congr_deriv
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hτ : T - t ≠ 0 := ne_of_gt (sub_pos.mpr (hV ht).2)
  have hut : ContMDiff I 𝓘(ℝ) ∞ (u t) := contMDiffOn_univ.mp
    (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
  have hua : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (t, x) :=
    hu.contMDiffAt ((hVo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hdu : DifferentiableAt ℝ (fun r => u r x) t :=
    (hua.comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt
      (by simp)
  have hdus := hdu.hasDerivAt.pow 2
  simp only [Pi.pow_def] at hdus
  have hi : HasDerivAt (fun r : ℝ => (T - r)⁻¹) ((T - t) ^ 2)⁻¹ t := by
    simpa only [neg_neg, one_div, Pi.inv_def, id_eq] using
      ((hasDerivAt_id t).const_sub T).inv hτ
  have hdp := hi.mul hdus
  simp only [Pi.mul_def] at hdp
  have hl := laplacian_const_smul (LeviCivita (S.base.metric t)) (S.base.metric t) (T - t)⁻¹
    ((hut.pow 2).mdifferentiable (by simp))
    ((gradFun_contMDiff_total (S.base.metric t) (hut.pow 2)).mdifferentiableAt (x := x)
      (by simp))
  simp only [Pi.smul_def, smul_eq_mul] at hl
  have hsq := heat_residual_sq_at (S.base.metric t) (hua.of_le (by simp))
  rw [hdus.deriv] at hsq
  norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at hsq
  have hl2 : laplacian (LeviCivita (S.base.metric t)) (S.base.metric t)
      (fun y => u t y ^ 2) x =
      2 * u t x * laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (u t) x +
        2 * normGradSqFun (S.base.metric t) (u t) x := by
    linarith only [hsq]
  change ((deriv (fun r => ψ r x) t -
    laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (ψ t) x) *
      (kernelPotential S.base.metric K t T p x - c) - (T - t)⁻¹ * u t x ^ 2 * _) = _
  rw [show ψ = (fun r x => (T - r)⁻¹ * u r x ^ 2) from rfl, hdp.deriv, hl]
  rw [hl2]
  unfold perelmanDifferentialBracket kernelSolitonTrace sliceLaplacian
  dsimp only [c]
  field_simp [hτ]
  ring

end RicciFlow.Bamler.Entropy

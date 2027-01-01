/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.SquaredPotentialMoment
import RicciFlow.Geometry.Manifold.WithinParameterDerivative

/-! # A derivative majorant for the squared-test potential moment -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The potential-moment derivative is controlled by the four actual
weighted errors and the signed potential mean. The derivative is asserted
only at interior times; the test is smooth on its original closed band. -/
theorem abs_deriv_integral_scaled_sq_kernelPotential_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (has : a ≤ s) (hdT : d < T) (hTb : T ≤ b) (ht : t ∈ Ioo s d)
    (p : M) (W : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ)) :
    let ν := fun r => conjugateKernelMeasure S.family.metric K T p r
    let f := fun r => kernelPotential S.family.metric K r T p
    let z := fun r x => f r x - ((Module.finrank ℝ E : ℝ) / 2 + W)
    let q := normGradSqFun (S.family.metric t) (u t)
    let Q := ∫ x, q x ∂ν t
    let v := fun x => deriv (fun r => u r x) t -
      laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t) x
    let τ := T - t
    |deriv (fun r => ∫ x, (T - r)⁻¹ * u r x ^ 2 * z r x ∂ν r) t| ≤
      (τ ^ 2)⁻¹ * ((∫ x, u t x ^ 2 *
        |perelmanDifferentialBracket (S.family.metric t) τ (f t) x - W| ∂ν t) +
          2 * ∫ x, u t x ^ 2 * |kernelSolitonTrace S.family.metric K t T p x| ∂ν t) +
      2 * τ⁻¹ * ((∫ x, |u t x * v x| * |z t x| ∂ν t) +
        (∫ x, |q x - Q| * |z t x| ∂ν t) + Q * |∫ x, z t x ∂ν t|) := by
  dsimp only
  let g := S.family.metric t
  let ν := conjugateKernelMeasure S.family.metric K T p t
  let f := kernelPotential S.family.metric K t T p
  let τ := T - t
  let z := fun x => f x - ((Module.finrank ℝ E : ℝ) / 2 + W)
  let q := normGradSqFun g (u t)
  let Q := ∫ x, q x ∂ν
  let v := fun x => deriv (fun r => u r x) t - laplacian (LeviCivita g) g (u t) x
  let A := fun x => perelmanDifferentialBracket g τ f x - W
  let B := kernelSolitonTrace S.family.metric K t T p
  let G := fun x => u t x ^ 2 * (A x - 2 * B x) +
    2 * τ * (u t x * v x - (q x - Q)) * z x
  let U := fun x => u t x ^ 2 * |A x|
  let V := fun x => u t x ^ 2 * |B x|
  let P := fun x => |u t x * v x| * |z x|
  let R := fun x => |q x - Q| * |z x|
  have htT := ht.2.trans hdT
  have hat := has.trans ht.1.le
  have hτ : 0 < τ := sub_pos.mpr htT
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat htT.le hTb p
  have hut : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨⟨ht.1.le, ht.2.le⟩, mem_univ x⟩)
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := kernelPotential_contMDiff hK hat htT hTb p
  have hzc : Continuous z := hf.continuous.sub continuous_const
  have hqc : Continuous q := (normGradSqFun_contMDiff g hut).continuous
  have hAc : Continuous A :=
    (perelmanDifferentialBracket_contMDiff g τ hf).continuous.sub continuous_const
  have hBc : Continuous B := (continuous_const.mul ((metricScalar_smooth g).continuous.add
    (contMDiff_laplacian_leviCivita g hf).continuous)).sub continuous_const
  have hDc : Continuous (fun x => deriv (fun r => u r x) t) := by
    have hD := hu.derivWithin_fst (uniqueDiffOn_Icc (ht.1.trans ht.2)) (m := ∞) (by simp)
    have hDw : Continuous (fun x => derivWithin (fun r => u r x) (Icc s d) t) :=
      continuousOn_univ.mp (hD.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id)
        (fun x _ => ⟨⟨ht.1.le, ht.2.le⟩, mem_univ x⟩))
    apply hDw.congr
    intro x
    exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have hvc : Continuous v := hDc.sub (contMDiff_laplacian_leviCivita g hut).continuous
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v ν :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzi : Integrable z ν := hi hzc
  have hUi : Integrable U ν := hi ((hut.continuous.pow 2).mul hAc.abs)
  have hVi : Integrable V ν := hi ((hut.continuous.pow 2).mul hBc.abs)
  have hPi : Integrable P ν := hi ((hut.continuous.mul hvc).abs.mul hzc.abs)
  have hRi : Integrable R ν := hi ((hqc.sub continuous_const).abs.mul hzc.abs)
  have hGc : Continuous G := ((hut.continuous.pow 2).mul
    (hAc.sub (hBc.const_mul 2))).add
      ((continuous_const.mul ((hut.continuous.mul hvc).sub
        (hqc.sub continuous_const))).mul hzc)
  have hGi : Integrable G ν := hi hGc
  have hQ : 0 ≤ Q := integral_nonneg (fun x => normGradSqFun_nonneg g (u t) x)
  have hpoint (x : M) : |G x| ≤ U x + 2 * V x + 2 * τ * (P x + R x) := by
    have h₁ : |A x - 2 * B x| ≤ |A x| + 2 * |B x| := by
      simpa only [sub_eq_add_neg, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        using abs_add_le (A x) (-(2 * B x))
    have h₂ : |u t x * v x - (q x - Q)| ≤ |u t x * v x| + |q x - Q| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (u t x * v x) (-(q x - Q))
    have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (u t x))
    have h₄ := mul_le_mul_of_nonneg_left h₂
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hτ.le) (abs_nonneg (z x)))
    have hh := abs_add_le (u t x ^ 2 * (A x - 2 * B x))
      (2 * τ * (u t x * v x - (q x - Q)) * z x)
    simp only [abs_mul, abs_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hτ] at hh
    dsimp only [G, U, V, P, R]
    simp only [abs_mul] at h₄ ⊢
    nlinarith only [hh, h₃, h₄]
  have hUV : Integrable (fun x => U x + 2 * V x) ν := hUi.add (hVi.const_mul 2)
  have hPR : Integrable (fun x => P x + R x) ν := hPi.add hRi
  have hm := integral_mono (hi hGc.abs) (hUV.add (hPR.const_mul (2 * τ))) hpoint
  dsimp only [Pi.add_apply] at hm
  rw [integral_add hUV (hPR.const_mul (2 * τ)), integral_add hUi (hVi.const_mul 2),
    integral_const_mul, integral_const_mul, integral_add hPi hRi] at hm
  have hGbound := abs_integral_le_integral_abs.trans hm
  have heq : (∫ x, u t x ^ 2 * (A x - 2 * B x) +
      2 * τ * (u t x * v x - q x) * z x ∂ν) =
      (∫ x, G x ∂ν) - (2 * τ * Q) * ∫ x, z x ∂ν := by
    rw [← integral_const_mul, ← integral_sub hGi (hzi.const_mul (2 * τ * Q))]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [G]
    ring
  have hd := integral_scaled_sq_kernelPotential_hasDerivAt_on S hS hflow hg hK
    isOpen_Ioo (fun r hr => ⟨has.trans_lt hr.1, hr.2.trans hdT⟩) ht hTb p W
    (hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
  have hd' : deriv (fun r => ∫ x, (T - r)⁻¹ * u r x ^ 2 *
      (kernelPotential S.family.metric K r T p x -
        ((Module.finrank ℝ E : ℝ) / 2 + W))
      ∂conjugateKernelMeasure S.family.metric K T p r) t =
      (τ ^ 2)⁻¹ * (∫ x, u t x ^ 2 * (A x - 2 * B x) +
        2 * τ * (u t x * v x - q x) * z x ∂ν) := hd.deriv
  rw [hd']
  change |(τ ^ 2)⁻¹ * (∫ x, u t x ^ 2 * (A x - 2 * B x) +
    2 * τ * (u t x * v x - q x) * z x ∂ν)| ≤ _
  rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg τ))]
  have hb : |(∫ x, G x ∂ν) - (2 * τ * Q) * ∫ x, z x ∂ν| ≤
      (∫ x, U x ∂ν) + 2 * (∫ x, V x ∂ν) +
        2 * τ * ((∫ x, P x ∂ν) + (∫ x, R x ∂ν)) +
        (2 * τ * Q) * |∫ x, z x ∂ν| := by
    have hh := abs_add_le (∫ x, G x ∂ν) (-((2 * τ * Q) * ∫ x, z x ∂ν))
    simp only [← sub_eq_add_neg, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hτ, abs_of_nonneg hQ] at hh
    exact hh.trans (add_le_add hGbound le_rfl)
  apply (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (sq_nonneg τ))).trans_eq
  dsimp only [U, V, P, R, A, B, v, z, q, Q, g, ν]
  field_simp [hτ.ne']
  ring

end RicciFlow.Bamler.Entropy

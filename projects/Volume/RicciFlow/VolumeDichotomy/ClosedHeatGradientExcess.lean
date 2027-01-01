/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Heat.Evolving.GradientNormSubsolution

/-! # Transport of the positive gradient excess by the original closed heat kernel

Bamler III, arXiv v2, proof of Theorem 15.28(c), estimate preceding
`eq_ur_dnuxpxpp`. The error is controlled in ordinary slice volume.
-/
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The length of the evolved gradient is at most the earlier mean gradient length
under this pole's conjugate kernel, including at critical points of the seed. -/
theorem closedHeat_gradient_length_le_kernel_mean
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (φ : M → ℝ) (sφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (super : ∀ r ∈ Ioo s t, ∀ (y : M) (v : TangentSpace I y),
      -2 * ricciTensor (g r) y v v ≤ deriv (fun q => (g q).inner y v v) r) (x : M) :
    Real.sqrt (normGradSqFun (g t) (kernelEvolution g K s φ t) x) ≤
      ∫ y, Real.sqrt (normGradSqFun (g s) φ y) ∂conjugateKernelMeasure g K t x s := by
  let ν := conjugateKernelMeasure g K t x s
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let u := kernelEvolution g K s φ
  let v (r : ℝ) (y : M) := Real.sqrt (normGradSqFun (g r) (u r) y)
  have init : u s = φ := funext (kernelEvolution_self g K s φ)
  have hs : s ∈ Ico a b := ⟨has,hst.trans_le htb⟩
  have hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s t ×ˢ univ) :=
    (hK.smoothInitial s hs φ sφ).mono (prod_mono (Icc_subset_Icc le_rfl htb) Subset.rfl)
  have hmetric := hg.contMDiffOn.mono (prod_mono (Icc_subset_Icc has htb) Subset.rfl)
  have hv0 : Continuous (v s) := by
    dsimp only [v]
    rw [init]
    exact (normGradSqFun_contMDiff (g s) sφ).continuous.sqrt
  have iv := hv0.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  suffices claim : v t x ≤ ∫ y, v s y ∂ν by simpa only [v,init] using claim
  apply le_of_forall_pos_le_add
  intro ε hε
  let w (q : ℝ) (y : M) := Real.sqrt (normGradSqFun (g q) (u q) y + ε^2)
  have sw := sqrt_gradient_energy_contMDiffOn_family g hmetric hu (sq_pos_of_pos hε)
  have bound := subsolution_le_kernelEvolution hK hg has hst htb w
    (sw.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) sw.continuousOn
    (fun r hr y => sub_nonpos.mpr (heat_sqrt_gradient_energy_subsolution_of_superRicci
      hg has htb u (hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) hr (sq_pos_of_pos hε)
      (fun z => (hK.solvesContinuousData s hs φ sφ.continuous).equation r
        ⟨hr.1,hr.2.trans_le htb⟩ z) (super r hr) y)) x
  rw [hK.kernelEvolution_eq_integral has hst.le htb] at bound
  have cw : Continuous (w s) := continuousOn_univ.mp (sw.continuousOn.uncurry_left s
    (show s ∈ Icc s t from ⟨le_rfl,hst.le⟩))
  calc
    v t x ≤ w t x := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
    _ ≤ ∫ y, w s y ∂ν := bound
    _ ≤ ∫ y, v s y + ε ∂ν := by
      apply integral_mono (cw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (iv.add (integrable_const ε))
      intro y
      apply Real.sqrt_le_iff.mpr
      have pos := Real.sqrt_nonneg (normGradSqFun (g s) (u s) y)
      have sq := Real.sq_sqrt (normGradSqFun_nonneg (g s) (u s) y)
      refine ⟨add_nonneg pos hε.le, ?_⟩
      change normGradSqFun (g s) (u s) y + ε^2 ≤
        (Real.sqrt (normGradSqFun (g s) (u s) y) + ε)^2
      nlinarith [mul_nonneg pos hε.le]
    _ = (∫ y, v s y ∂ν) + ε := by simp [integral_add iv (integrable_const ε)]

/-- A pointwise bound for the actual kernel at a later pole times the ordinary
earlier integral of the positive gradient excess controls its evolved gradient. -/
theorem closedHeat_gradient_excess_le_kernel_bound_mul_volume_integral
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (φ : M → ℝ) (sφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (super : ∀ r ∈ Ioo s t, ∀ (y : M) (v : TangentSpace I y),
      -2 * ricciTensor (g r) y v v ≤ deriv (fun q => (g q).inner y v v) r) (x : M)
    {C : ℝ} (bound : ∀ y, K x t y s ≤ C) :
    Real.sqrt (normGradSqFun (g t) (kernelEvolution g K s φ t) x) ≤
      1 + C * ∫ y, max (Real.sqrt (normGradSqFun (g s) φ y) - 1) 0 ∂sliceVolume g s := by
  let ν := conjugateKernelMeasure g K t x s
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let G (y : M) := Real.sqrt (normGradSqFun (g s) φ y)
  let e (y : M) := max (G y - 1) 0
  have hG : Continuous G := (normGradSqFun_contMDiff (g s) sφ).continuous.sqrt
  have he : Continuous e := (hG.sub continuous_const).max continuous_const
  have ie := he.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  have k : Continuous (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  let : IsFiniteMeasure (sliceVolume g s) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  calc
    _ ≤ ∫ y, G y ∂ν := closedHeat_gradient_length_le_kernel_mean hK hg has hst htb φ sφ super x
    _ ≤ ∫ y, 1 + e y ∂ν := integral_mono
      (hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((integrable_const _).add ie) (fun y => by dsimp only [e]; linarith [le_max_left (G y-1) 0])
    _ = 1 + ∫ y, K x t y s * e y ∂sliceVolume g s := by
      rw [integral_add (integrable_const _) ie]
      simp only [integral_const,probReal_univ,one_smul]
      rw [← hK.kernelEvolution_eq_integral has hst.le htb x e]
      simp [kernelEvolution,hst.ne']
    _ ≤ _ := by
      rw [← integral_const_mul]
      refine add_le_add le_rfl ?_
      apply integral_mono
        ((k.mul he).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul he).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      exact fun y => mul_le_mul_of_nonneg_right (bound y) (le_max_right _ _)

end RicciFlow.VolumeDichotomy

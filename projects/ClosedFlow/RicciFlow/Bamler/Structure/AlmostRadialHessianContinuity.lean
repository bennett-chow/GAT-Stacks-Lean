/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialHessian
import RicciFlow.Geometry.Operator.Hessian.IntrinsicFamilyContinuity
import RicciFlow.Geometry.Metric.Family.TensorNormContinuity
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel

/-! # Original-band continuity of the almost-radial Hessian error

The exact tensor cancellation removes differential-product terms. Joint
continuity follows on the actual closed coordinate domain, without an extension.
This supplies genuine integrability for Bamler III `eq_almost_radial_1`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

private theorem radial_hessian_residual_identity
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hTb : T ≤ b) (ht : t ∈ Ico a T)
    {k : ℕ} {y : Fin k → ℝ → M → ℝ} (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i t))
    (r : ℝ) (z x : M) :
    (4 * (T - t)) • hessTensorAt (g t) (kernelPotential g K t T z) x +
      (-2 : ℝ) • metricTensorField (g t) x +
      (-2 : ℝ) • ∑ i : Fin k, y i t x • hessTensorAt (g t) (y i t) x =
      hessTensorAt (g t) (almostRadialPotential g K T r z y t) x - (2 : ℝ) •
        (metricTensor0S (g t) x - ∑ i : Fin k,
          (differential1FormFun (I := I) (y i t) x).product
            (differential1FormFun (I := I) (y i t) x)) := by
  unfold almostRadialPotential
  rw [hessTensorAt_affine_sub_sum_sq (g t)
    (kernelPotential_contMDiff hK ht.1 ht.2 hTb z) hy, Finset.sum_add_distrib]
  ext V
  simp only [smul_apply, add_apply, sub_apply, smul_eq_mul,
    metricTensorField_apply, metricTensor0S_apply]
  ring

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem radial_tensor_family_continuous
    (g : ℝ → SmoothRiemannianMetric I M) {s d T : ℝ} (f : ℝ → M → ℝ)
    {k : ℕ} (y : Fin k → ℝ → M → ℝ)
    (hmetric : tensor0SFamilyContinuousOnSet 2 (Icc s d)
      (fun t x => metricTensorField (g t) x))
    (hF : tensor0SFamilyContinuousOnSet 2 (Icc s d)
      (fun t x => hessTensorAt (g t) (f t) x))
    (hY : ∀ i, tensor0SFamilyContinuousOnSet 2 (Icc s d)
      (fun t x => hessTensorAt (g t) (y i t) x))
    (hyc : ∀ i, ContinuousOn (Function.uncurry (y i)) (Icc s d ×ˢ univ)) :
    tensor0SFamilyContinuousOnSet 2 (Icc s d) (fun t x =>
      (4 * (T - t)) • hessTensorAt (g t) (f t) x +
        (-2 : ℝ) • metricTensorField (g t) x +
        (-2 : ℝ) • ∑ i : Fin k, y i t x • hessTensorAt (g t) (y i t) x) := by
  classical
  have hcoeff (i : Fin k) : Continuous (fun p : {t : ℝ // t ∈ Icc s d} × M =>
      y i p.1.1 p.2) := by
    exact (hyc i).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.2, mem_univ _⟩)
  have hsum (F : Finset (Fin k)) : tensor0SFamilyContinuousOnSet 2 (Icc s d)
      (fun t x => ∑ i ∈ F, y i t x • hessTensorAt (g t) (y i t) x) := by
    induction F using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, zero_smul] using hmetric.const_smul 0
    | @insert i F hi ih =>
      simpa only [Finset.sum_insert hi] using
        (tensor0SFamilyContinuousOnSet.smul (hcoeff i) (hY i)).add ih
  have htau : Continuous (fun p : {t : ℝ // t ∈ Icc s d} × M => 4 * (T - p.1.1)) :=
    continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
  exact ((tensor0SFamilyContinuousOnSet.smul
    (f := fun t (_ : M) => 4 * (T - t)) htau hF).add
    (hmetric.const_smul (-2))).add ((hsum Finset.univ).const_smul (-2))

/-- Joint continuity of the actual squared Hessian error on the original
closed band, including both faces. No coordinate extension is required. -/
theorem almostRadialPotential_hessian_error_sq_continuousOn
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsd : s < d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc s d ×ˢ univ)) (r : ℝ) (z : M) :
    ContinuousOn (fun p : ℝ × M => normSq0S (S.base.metric p.1) p.2 2
      (hessTensorAt (S.base.metric p.1)
        (almostRadialPotential S.base.metric K T r z y p.1) p.2 - (2 : ℝ) •
        (metricTensor0S (S.base.metric p.1) p.2 - ∑ i : Fin k,
          (differential1FormFun (I := I) (y i p.1) p.2).product
            (differential1FormFun (I := I) (y i p.1) p.2)))) (Icc s d ×ˢ univ) := by
  classical
  let g := S.base.metric
  have htime : Icc s d ⊆ Ico a T := fun t ht => ⟨has.trans ht.1, ht.2.trans_lt hdT⟩
  have hm := hg.contMDiffOn.mono (prod_mono
    (show Icc s d ⊆ Icc a b from fun t ht => ⟨(htime ht).1, (htime ht).2.le.trans hTb⟩)
    Subset.rfl)
  have hmetric := hS.smoothMetric.metricTensor_cont.mono hcarrier
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb z).mono (prod_mono htime Subset.rfl)
  have hHf := hessTensorAt_family_continuousOn g (uniqueDiffOn_Icc hsd) hm
    (fun t => kernelPotential g K t T z) hf
  have hHy (i : Fin k) := hessTensorAt_family_continuousOn g (uniqueDiffOn_Icc hsd)
    hm (y i) (hy i)
  have hA := radial_tensor_family_continuous g (fun t => kernelPotential g K t T z)
    y hmetric hHf hHy (fun i => (hy i).continuousOn) (T := T)
  have hA' : tensor0SFamilyContinuousOnSet 2 (Icc s d) (fun t x =>
      hessTensorAt (g t) (almostRadialPotential g K T r z y t) x - (2 : ℝ) •
        (metricTensor0S (g t) x - ∑ i : Fin k,
          (differential1FormFun (I := I) (y i t) x).product
            (differential1FormFun (I := I) (y i t) x))) := by
    apply hA.congr
    intro t ht x
    have hy' (i : Fin k) : ContMDiff I 𝓘(ℝ) ∞ (y i t) := contMDiffOn_univ.mp
      ((hy i).comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun w _ => ⟨ht, mem_univ w⟩))
    exact radial_hessian_residual_identity hK hTb (htime ht) hy' r z x
  exact continuousOn_normSq0S_family (s := 2) (J := Icc s d) S.base.metric
    (fun t x => hessTensorAt (S.base.metric t)
      (almostRadialPotential S.base.metric K T r z y t) x - (2 : ℝ) •
        (metricTensor0S (S.base.metric t) x - ∑ i : Fin k,
          (differential1FormFun (I := I) (y i t) x).product
            (differential1FormFun (I := I) (y i t) x))) hmetric hA'

end RicciFlow.Bamler.Structure

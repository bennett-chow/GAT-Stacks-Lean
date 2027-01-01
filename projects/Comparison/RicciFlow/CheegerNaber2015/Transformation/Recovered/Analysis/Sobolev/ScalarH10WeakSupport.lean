/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.ScalarH10WeakGradient
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.WeakGradientUniqueness
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.TensorH1WeakEnergy
import RicciFlow.CheegerNaber2015.Transformation.Recovered.MeasureTheory.LpVariance
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactTensorH1Norm

/-! Canonical H1 zero functions and their actual weak gradients vanish off the domain. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every canonical H1 zero element has an actual finite-energy weak gradient;
both its scalar representative and gradient vanish almost everywhere off the
measurable support domain. This includes the boundary, not just its exterior. -/
theorem scalarH10_exists_weak_gradient_zero_off
    (g : SmoothRiemannianMetric I M) {Ω : Set M} (hΩ : MeasurableSet Ω)
    (u : TensorH1Compl g 0 0) (hu : u ∈ scalarH10 g Ω) :
    ∃ G : ∀ x : M, TangentSpace I x,
      HasWeakRiemannianGradLp g (tensorH1ScalarLpNoncompact g u) G ∧
      MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
        (riemannianVolumeMeasure I M g) ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I M g,
        x ∉ Ω → tensorH1ScalarLpNoncompact g u x = 0 ∧ G x = 0) ∧
      ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 =
        ∫ x in Ω, g.inner x (G x) (G x) ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨G, hG, hGmem, S, hsupport, hSlim, hGlim⟩ :=
    scalarH10_exists_supported_weak_gradient g u hu
  let f (n : ℕ) := TensorRSField.scalar0 (S n).toCcTensor.toSection
  have hfzero (n : ℕ) (x : M) (hx : x ∉ Ω) : f n x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hsupport n h))
  have hgzero (n : ℕ) (x : M) (hx : x ∉ Ω) : gradFun g (f n) x = 0 :=
    gradFun_eq_zero_of_eventuallyEq_zero g
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hsupport n h)))
  have hscalar : Tendsto (fun n => eLpNorm
      (fun x => f n x - tensorH1ScalarLpNoncompact g u x) 2 μ) atTop (𝓝 0) := by
    have hlim := (tensorH1ScalarLpNoncompact g).continuous.continuousAt.tendsto.comp hSlim
    have he (n : ℕ) : eLpNorm (fun x => f n x - tensorH1ScalarLpNoncompact g u x) 2 μ =
        edist (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 (S n)))
          (tensorH1ScalarLpNoncompact g u) := by
      rw [Lp.edist_def, tensorH1ScalarLpNoncompact_smooth]
      apply eLpNorm_congr_ae
      filter_upwards [MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2)]
        with x hx
      simp only [Pi.sub_apply, hx, f]
    simpa only [he, Function.comp_apply] using tendsto_iff_edist_tendsto_0.mp hlim
  have hdom : μ.restrict Ωᶜ ≤ (1 : ℝ≥0∞) • μ := by
    simpa only [one_smul] using μ.restrict_le_self
  have hsout := tendsto_eLpNorm_zero_of_measure_le_smul (by norm_num) hdom hscalar
  have hsEq (n : ℕ) : eLpNorm (fun x => f n x - tensorH1ScalarLpNoncompact g u x) 2
      (μ.restrict Ωᶜ) = eLpNorm (tensorH1ScalarLpNoncompact g u) 2 (μ.restrict Ωᶜ) := by
    rw [← eLpNorm_neg]
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem (μ := μ) hΩ.compl] with x hx
    simp only [hfzero n x hx, zero_sub, Pi.neg_apply, neg_neg]
  simp_rw [hsEq] at hsout
  have hsNorm : eLpNorm (tensorH1ScalarLpNoncompact g u) 2 (μ.restrict Ωᶜ) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hsout
  have hsAE := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hsNorm
  have hgout := tendsto_eLpNorm_zero_of_measure_le_smul (by norm_num) hdom hGlim
  have hgEq (n : ℕ) : eLpNorm (fun x => Real.sqrt (g.inner x
      (gradFun g (f n) x - G x) (gradFun g (f n) x - G x))) 2 (μ.restrict Ωᶜ) =
      eLpNorm (fun x => Real.sqrt (g.inner x (G x) (G x))) 2 (μ.restrict Ωᶜ) := by
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem (μ := μ) hΩ.compl] with x hx
    simp only [hgzero n x hx, zero_sub, map_neg, neg_apply, neg_neg]
  change Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
    (gradFun g (f n) x - G x) (gradFun g (f n) x - G x))) 2 (μ.restrict Ωᶜ))
    atTop (𝓝 0) at hgout
  simp_rw [hgEq] at hgout
  have hgNorm : eLpNorm (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (μ.restrict Ωᶜ) = 0 := tendsto_nhds_unique tendsto_const_nhds hgout
  have hgAE := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hgNorm
  have hout : ∀ᵐ x ∂μ, x ∉ Ω → tensorH1ScalarLpNoncompact g u x = 0 ∧ G x = 0 := by
    filter_upwards [(ae_restrict_iff' hΩ.compl).mp hsAE,
      (ae_restrict_iff' hΩ.compl).mp hgAE] with x hs hg
    intro hx
    refine ⟨hs hx, ?_⟩
    have hz : Real.sqrt (g.inner x (G x) (G x)) = 0 := hg hx
    have hinner : g.inner x (G x) (G x) = 0 := by
      have hsq := Real.sq_sqrt (metric_inner_self_nonneg g x (G x))
      rw [hz] at hsq
      simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hsq.symm
    by_contra hn
    exact (g.pos x (G x) hn).ne' hinner
  refine ⟨G, hG, hGmem, hout, ?_⟩
  obtain ⟨J, hJ, hJmem, henergy⟩ := tensorH1_exists_weak_gradient_energy_noncompact g u
  have hJG := hJ.ae_eq_noncompact hG (Lp.memLp (tensorH1ScalarLpNoncompact g u)) hJmem hGmem
  rw [henergy]
  calc
    (∫ x, g.inner x (J x) (J x) ∂μ) = ∫ x, g.inner x (G x) (G x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hJG] with x hx
      rw [hx]
    _ = ∫ x in Ω, g.inner x (G x) (G x) ∂μ := by
      symm
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [hout] with x hx
      intro hxΩ
      rw [(hx hxΩ).2, map_zero]
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

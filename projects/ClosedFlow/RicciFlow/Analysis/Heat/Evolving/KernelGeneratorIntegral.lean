/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.GeneratorIntegral
import RicciFlow.Analysis.Heat.Evolving.ParametrixCoefficients

/-!
# Differentiating a fixed-measure smooth kernel integral

The earlier measure and input are fixed. The actual later time derivative equals
the canonical generator on the actual integral plus the integral of the actual
heat-operator residual. This theorem does not construct a heat kernel or assert
a diagonal estimate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
namespace HeatParametrix
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]

/-- A jointly smooth kernel and continuous input produce an actual later-time
scalar derivative. The canonical generator and residual are obtained by commuting
actual derivatives with a fixed compact integral. No output derivative law is an
assumption, and neither metric-family derivatives nor potential regularity are
needed for this pointwise identity. -/
theorem hasDerivAt_kernel_integral_eq_generator_add_residual
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (μ : Measure M) [IsFiniteMeasure μ] {T : Set ℝ} (hT : IsOpen T)
    (k : ℝ × (M × M) → ℝ)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ k
      (T ×ˢ univ))
    (φ : M → ℝ) (hφ : Continuous φ) {t : ℝ} (ht : t ∈ T) (x : M) :
    Integrable (fun y => coefficientHeatOperator g Q k (t, y, x) * φ y) μ ∧
      HasDerivAt (fun r => ∫ y, k (r, y, x) * φ y ∂μ)
        (scalarGenerator (g t) (Q t) (fun z => ∫ y, k (t, y, z) * φ y ∂μ) x +
          ∫ y, coefficientHeatOperator g Q k (t, y, x) * φ y ∂μ) t := by
  let f : ℝ × M → ℝ := fun p => k (p.1, p.2, x)
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (T ×ˢ univ) :=
    hk.comp (contMDiffOn_fst.prodMk (contMDiffOn_snd.prodMk contMDiffOn_const))
      (fun _ hp => ⟨hp.1, mem_univ _⟩)
  have hfd : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞
      (fun p => fderiv ℝ (fun r => f (r, p.2)) p.1) (T ×ˢ univ) := by
    intro p hp
    exact ((hf.contMDiffAt ((hT.prod isOpen_univ).mem_nhds hp)).fderiv_fst
      (m := ∞) (by simp)).contMDiffWithinAt
  have hFd := (hφ.comp continuous_snd).continuousOn.smul hfd.continuousOn
  have hFc := (hφ.comp continuous_snd).continuousOn.mul hf.continuousOn
  have htime := hasFDerivAt_integral_compactOn μ hT
    (fun r y => φ y * f (r, y))
    (fun r y => φ y • fderiv ℝ (fun v => f (v, y)) r) hFc hFd
    (fun r hr y => by
      have hs := (hf.comp (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun _ hp => ⟨hp, mem_univ y⟩)).contDiffOn.contDiffAt (hT.mem_nhds hr)
      exact (hs.differentiableAt (by simp)).hasFDerivAt.const_mul (φ y)) t ht
  have hcD : Continuous (fun y => φ y • fderiv ℝ (fun r => f (r, y)) t) :=
    hFd.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨ht, mem_univ y⟩)
  have hiD := integrableOn_univ.mp (hcD.continuousOn.integrableOn_compact
    (μ := μ) isCompact_univ)
  have hd : HasDerivAt (fun r => ∫ y, φ y * k (r, y, x) ∂μ)
      (∫ y, φ y * deriv (fun r => k (r, y, x)) t ∂μ) t := by
    have h := htime.hasDerivAt
    rw [ContinuousLinearMap.integral_apply hiD] at h
    exact h
  have hiDt : Integrable (fun y => φ y * deriv (fun r => k (r, y, x)) t) μ :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).integrable_comp hiD
  have hks : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : M × M => k (t, p.2, p.1)) := by
    apply contMDiffOn_univ.mp
    exact hk.comp (contMDiffOn_const.prodMk (contMDiffOn_snd.prodMk contMDiffOn_fst))
      (fun _ _ => ⟨ht, mem_univ _⟩)
  have hgi := scalarGenerator_integral_mul (g t) (Q t) μ isOpen_univ
    (fun p : M × M => k (t, p.2, p.1))
    (by simpa only [univ_prod_univ] using hks.contMDiffOn) φ hφ (mem_univ x)
  have he (y : M) :
      φ y * deriv (fun r => k (r, y, x)) t =
        φ y * scalarGenerator (g t) (Q t) (fun z => k (t, y, z)) x +
          φ y * coefficientHeatOperator g Q k (t, y, x) := by
    simp only [coefficientHeatOperator, scalarGenerator]
    ring
  have hiR : Integrable (fun y => φ y * coefficientHeatOperator g Q k (t, y, x)) μ := by
    apply (hiDt.sub hgi.1).congr
    exact Eventually.of_forall fun y => by
      change φ y * deriv (fun r => k (r, y, x)) t -
        φ y * scalarGenerator (g t) (Q t) (fun z => k (t, y, z)) x = _
      linarith [he y]
  have heI : (∫ y, φ y * deriv (fun r => k (r, y, x)) t ∂μ) =
      scalarGenerator (g t) (Q t) (fun z => ∫ y, φ y * k (t, y, z) ∂μ) x +
        ∫ y, φ y * coefficientHeatOperator g Q k (t, y, x) ∂μ := by
    rw [integral_congr_ae (Eventually.of_forall he), integral_add hgi.1 hiR, ← hgi.2]
  rw [heI] at hd
  simpa only [mul_comm] using And.intro hiR hd

end HeatParametrix

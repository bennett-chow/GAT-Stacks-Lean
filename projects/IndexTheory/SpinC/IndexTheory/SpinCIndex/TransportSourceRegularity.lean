import IndexTheory.Connection.ConnectionLaplacianSmoothness
import DifferentialGeometry.Bundle.Section

/-!
# Continuity of the actual radial transport source

This supplies the convergence premise needed for additivity of the existing
coefficient recursion. All regularity is local to the supplied coordinate
domain; no global smooth frame or arbitrary integrability axiom is introduced.
-/

noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- Smooth lower coefficient, potential and inverse frame give a continuous
actual source. Positivity of the density is unnecessary for this continuity
statement, since the real square-root function is continuous everywhere. -/
theorem continuousOn_transportCoefficientSource
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {D : Set M} (hD : IsOpen D) {σ : ∀ q, V q}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun q => (⟨q, σ q⟩ : TotalSpace F V)) D)
    {K : ∀ q, V q →L[ℝ] V q}
    (hK : ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun q => (⟨q, K q⟩ : TotalSpace (F →L[ℝ] F) (fun q => V q →L[ℝ] V q))) D)
    {T : ∀ q, F ≃L[ℝ] V q}
    (hTi : ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun q => (⟨q, (T q).symm.toContinuousLinearMap⟩ :
        TotalSpace (F →L[ℝ] F) (fun q => V q →L[ℝ] F))) D)
    {U : Set E} {Φ : E → M} (hΦ : ContinuousOn Φ U) (hΦD : MapsTo Φ U D)
    {J : E → ℝ} (hJ : ContinuousOn J U) :
    ContinuousOn (fun z => Real.sqrt (J z) • (T (Φ z)).symm
      (rawBundleConnLap g cov σ (Φ z) - K (Φ z) (σ (Φ z)))) U := by
  have hΔ := contMDiffOn_rawBundleConnLap g cov hcov hD hσ
  have hpot := hK.clm_bundle_apply hσ
  have hsource : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun q => (⟨q, rawBundleConnLap g cov σ q - K q (σ q)⟩ : TotalSpace F V)) D := by
    simpa only [neg_one_smul, sub_eq_add_neg] using
      hΔ.add_bundle ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle hpot)
  have hback : ContMDiffOn I 𝓘(ℝ, F) ∞
      (fun q => (T q).symm (rawBundleConnLap g cov σ q - K q (σ q))) D := by
    have h := hTi.clm_bundle_apply (F₂ := F) (E₂ := Trivial M F) hsource
    intro q hq
    simpa using (contMDiffWithinAt_totalSpace.mp (h q hq)).2
  exact (Real.continuous_sqrt.comp_continuousOn hJ).smul
    (hback.continuousOn.comp hΦ hΦD)


/-- Smooth lower coefficient, potential, inverse frame and positive density
give a smooth actual source, on the same supplied coordinate domain. -/
theorem contMDiffOn_transportCoefficientSource
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {D : Set M} (hD : IsOpen D) {σ : ∀ q, V q}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun q => (⟨q, σ q⟩ : TotalSpace F V)) D)
    {K : ∀ q, V q →L[ℝ] V q}
    (hK : ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun q => (⟨q, K q⟩ : TotalSpace (F →L[ℝ] F) (fun q => V q →L[ℝ] V q))) D)
    {T : ∀ q, F ≃L[ℝ] V q}
    (hTi : ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun q => (⟨q, (T q).symm.toContinuousLinearMap⟩ :
        TotalSpace (F →L[ℝ] F) (fun q => V q →L[ℝ] F))) D)
    {U : Set E} {Φ : E → M} (hΦ : ContMDiffOn 𝓘(ℝ, E) I ∞ Φ U) (hΦD : MapsTo Φ U D)
    {J : E → ℝ} (hJ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ J U)
    (hJpos : ∀ v ∈ U, 0 < J v) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun z => Real.sqrt (J z) • (T (Φ z)).symm
      (rawBundleConnLap g cov σ (Φ z) - K (Φ z) (σ (Φ z)))) U := by
  have hΔ := contMDiffOn_rawBundleConnLap g cov hcov hD hσ
  have hpot := hK.clm_bundle_apply hσ
  have hsource : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun q => (⟨q, rawBundleConnLap g cov σ q - K q (σ q)⟩ : TotalSpace F V)) D := by
    simpa only [neg_one_smul, sub_eq_add_neg] using
      hΔ.add_bundle ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle hpot)
  have hback : ContMDiffOn I 𝓘(ℝ, F) ∞
      (fun q => (T q).symm (rawBundleConnLap g cov σ q - K q (σ q))) D := by
    have h := hTi.clm_bundle_apply (F₂ := F) (E₂ := Trivial M F) hsource
    intro q hq
    simpa using (contMDiffWithinAt_totalSpace.mp (h q hq)).2
  have hsqrt : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun v => Real.sqrt (J v)) U := by
    intro v hv
    exact (Real.contDiffAt_sqrt (hJpos v hv).ne').contMDiffAt.comp_contMDiffWithinAt v (hJ v hv)
  exact hsqrt.smul (hback.comp hΦ hΦD)

end IndexTheory.SpinCIndex

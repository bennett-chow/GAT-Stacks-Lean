/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Integration
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import RicciFlow.Analysis.Integration.Measure.CoordinateInverseDensity

/-! # Weighted integration on an actual coordinate inverse branch

Retain the square root of the original gradient Gram determinant in the
Riemannian integral. The actual inverse density cancels this factor, and the
exact `toEuclidean` pushforward transports model Haar measure to Euclidean volume.
This is the local branch dependency for the corrected weighted area identity in
Bamler III, arXiv:2009.03243v2, `Lem_lower_bound_WW`, after `eq_nab_w_bound`
and in `Cl_m_12`.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
  MeasureTheory Set
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Integral.Measure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Weighted change of variables on the actual coordinate inverse branch, with
its original gradient Gram determinant, for arbitrary signed continuous weights. -/
theorem integral_coordinateLocalInverse_image_mul_sqrt_gram_det
    (g : SmoothRiemannianMetric I M) (y : Fin (Module.finrank ℝ E) → M → ℝ)
    (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) {p : M}
    (h : IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      (fun q => WithLp.toLp 2 (fun i => y i q)) p)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hK : MeasurableSet K) (hKs : K ⊆ h.localInverse.source)
    (w : M → ℝ) (hw : Continuous w) :
    let G : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
      fun q i j => g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q)
    (∫ q in h.localInverse '' K, w q * Real.sqrt (G q).det
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ z in K, w (h.localInverse z) ∂volume := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let T := toEuclidean (E := E)
  let Ψ : E → M := fun z => h.localInverse (T z)
  let K' : Set E := T ⁻¹' K
  let U' : Set E := T ⁻¹' h.localInverse.source
  let G : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun q i j => g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q)
  let φ : M → ℝ := fun q => w q * Real.sqrt (G q).det
  have hentry (i j : Fin (Module.finrank ℝ E)) : Continuous (fun q => G q i j) :=
    (contMDiff_g_inner_of_smooth_sections g
      ⟨gradientFun g (y i), gradientFun_smooth g (hy i)⟩
      ⟨gradientFun g (y j), gradientFun_smooth g (hy j)⟩).continuous
  have hG : Continuous G := continuous_pi (fun i => continuous_pi (fun j => hentry i j))
  have hφ : Continuous φ := hw.mul hG.matrix_det.sqrt
  have hU : IsOpen U' := h.localInverse.open_source.preimage T.continuous
  have hK' : MeasurableSet K' := hK.preimage T.continuous.measurable
  have hKU : K' ⊆ U' := fun _ hx => hKs hx
  have hΨ : ContMDiffOn 𝓘(ℝ, E) I 1 Ψ U' :=
    (h.localInverse.contMDiffOn_toFun.of_le (by simp)).comp
      (T.toContinuousLinearMap.contMDiff (n := 1)).contMDiffOn (fun _ hx => hx)
  have hinj : InjOn Ψ K' := by
    intro x hx z hz heq
    exact T.injective (h.localInverse.toPartialEquiv.injOn (hKs hx) (hKs hz) heq)
  have himage : Ψ '' K' = h.localInverse '' K := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨T x, hx, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨T.symm z, ?_, ?_⟩
      · simpa only [K', mem_preimage, T.apply_symm_apply] using hz
      · simp only [Ψ, T.apply_symm_apply]
  change (∫ q in h.localInverse '' K, φ q ∂riemannianVolumeMeasure (I := I) (M := M) g) = _
  rw [← himage, integral_image_eq_integral_paramDensity_smul g hU hK' hKU hΨ hinj φ
    hφ.aestronglyMeasurable]
  calc
    (∫ x in K', paramDensity g Ψ x • φ (Ψ x) ∂modelHaar) =
        ∫ x in K', w (Ψ x) ∂modelHaar := by
      apply setIntegral_congr_fun hK'
      intro x hx
      have hd : paramDensity g Ψ x * Real.sqrt (G (Ψ x)).det = 1 :=
        coordinateLocalInverse_paramDensity_mul_sqrt_gram_det g y hy h (hKs hx)
      change paramDensity g Ψ x * (w (Ψ x) * Real.sqrt (G (Ψ x)).det) = w (Ψ x)
      calc
        _ = w (Ψ x) * (paramDensity g Ψ x * Real.sqrt (G (Ψ x)).det) := by ring
        _ = w (Ψ x) := by rw [hd, mul_one]
    _ = ∫ z in K, w (h.localInverse z) ∂volume := by
      rw [← map_toEuclidean_modelHaar_eq_volume (E := E)]
      exact (T.toHomeomorph.measurableEmbedding.setIntegral_map
        (fun z => w (h.localInverse z)) K).symm

end DifferentialGeometry.Integral.Measure

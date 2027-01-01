/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Measure.ProductMetric
import DifferentialGeometry.Geometry.Metric.WarpedProduct
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Geometry.Coordinates.Frame.Chart
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Riemannian volume of a warped product

For a warped product `B ×_f F` with metric `g_B + f(b)² g_F`, `f > 0` smooth and
`dim F = k`, the Riemannian volume measure is the product of the weighted base measure
`f^k dvol_B` with `dvol_F`. This is the volume formula used for the cone metric
`dr² + r² g_N` over a link `N` in the link-volume computation of Bamler III
(arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, near `eq_vol_link`); see also
the project notes.

The proof compares with the product metric `g_B × g_F`: in every chart the Gram matrix of
the warped metric is the conjugate of the product Gram matrix by `id × f(b) • id`, so the
chart densities differ by the factor `f(b)^k`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Manifold Bundle DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

/-- On a product of manifolds the product of the Borel σ-algebras is the Borel σ-algebra. -/
theorem prod_borel_eq_borel_of_model {F G M N : Type*} [TopologicalSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
    [TopologicalSpace N] [ChartedSpace G N] [SigmaCompactSpace N]
    (J : ModelWithCorners ℝ F G) :
    @Prod.instMeasurableSpace M N (borel M) (borel N) = borel (M × N) := by
  have := J.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact G N
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  exact BorelSpace.measurable_eq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

/-- Conjugating the inner product by a linear map scales the chart Gram determinant by the
square of its determinant. -/
private theorem gram_det_conjugate' {E' H' X : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {K : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X]
    [IsManifold K ∞ X] (g h : SmoothRiemannianMetric K X)
    (p : X) {x : X} (hx : x ∈ (trivializationAt E' (TangentSpace K) p).baseSet)
    (A : TangentSpace K x →ₗ[ℝ] TangentSpace K x)
    (hinner : ∀ v w, h.inner x v w = g.inner x (A v) (A w)) :
    (Tensor.Coordinates.chartGramMatrix h p x).det =
      A.det ^ 2 * (Tensor.Coordinates.chartGramMatrix g p x).det := by
  classical
  let b := Tensor.Coordinates.chartBasisFamily (I := K) p hx
  have hmat (q : SmoothRiemannianMetric K X) :
      Tensor.Coordinates.chartGramMatrix q p x =
        LinearMap.toMatrix₂ b b (q.inner x).toBilinForm := by
    ext i j
    simp only [Tensor.Coordinates.chartGramMatrix_apply, LinearMap.toMatrix₂_apply,
      ContinuousLinearMap.toBilinForm_apply, b, Tensor.Coordinates.chartBasisFamily_apply]
  have hb : (h.inner x).toBilinForm = (g.inner x).toBilinForm.compl₁₂ A A := by
    ext v w
    exact hinner v w
  rw [hmat h, hb, LinearMap.toMatrix₂_compl₁₂ b b b b,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix, ← hmat g]
  ring

/-- Pointwise chart-density identity: in any chart of `M × N`, the warped density is
`f(b)^k` times the product density, where `k = dim F`. -/
theorem chartDensity_warpedProduct (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hpos : ∀ x, 0 < f x) (p : M × N) {z : M × N}
    (hz : z ∈ (trivializationAt (E × F) (TangentSpace (I.prod J)) p).baseSet) :
    chartDensity (I := I.prod J) (g.warpedProduct h f hf hpos) p z =
      f z.1 ^ Module.finrank ℝ F * chartDensity (I := I.prod J) (g.prod h) p z := by
  let A : TangentSpace (I.prod J) z →ₗ[ℝ] TangentSpace (I.prod J) z :=
    (LinearMap.id : E →ₗ[ℝ] E).prodMap (f z.1 • (LinearMap.id : F →ₗ[ℝ] F))
  have hdet : A.det = f z.1 ^ Module.finrank ℝ F := by
    change ((LinearMap.id : E →ₗ[ℝ] E).prodMap (f z.1 • (LinearMap.id : F →ₗ[ℝ] F))).det = _
    rw [LinearMap.det_prodMap, LinearMap.det_smul]
    simp
  have hinner : ∀ v w, (g.warpedProduct h f hf hpos).inner z v w =
      (g.prod h).inner z (A v) (A w) := by
    intro v w
    rw [SmoothRiemannianMetric.warpedProduct_inner, SmoothRiemannianMetric.prod_inner]
    let B : F →L[ℝ] F →L[ℝ] ℝ := h.inner z.2
    let v' : E × F := v
    let w' : E × F := w
    change g.inner z.1 v'.1 w'.1 + f z.1 ^ 2 * B v'.2 w'.2 =
      g.inner z.1 v'.1 w'.1 + B (f z.1 • v'.2) (f z.1 • w'.2)
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  have hd := gram_det_conjugate' (g.prod h) (g.warpedProduct h f hf hpos) p hz A hinner
  rw [hdet] at hd
  change Real.sqrt _ = _ * Real.sqrt _
  rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (hpos z.1).le _)]

section Volume

variable [SigmaCompactSpace M] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

private theorem cast_measure_withDensity' {X : Type*} {m₁ m₂ : MeasurableSpace X}
    (hm : m₁ = m₂) (μ : @Measure X m₁) (φ : X → ℝ≥0∞) :
    (@Measure.withDensity X m₂
        (cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ) φ)
      = cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm)
          (@Measure.withDensity X m₁ μ φ) := by
  cases hm
  rfl

/-- **Warped-product volume formula.** For `B ×_f F` with `f > 0` smooth and `k = dim F`,
`dvol_{g_B + f² g_F} = (f^k dvol_B) ⊗ dvol_F`, the product being transported to the Borel
σ-algebra of `B × F`. -/
theorem riemannianVolumeMeasure_warpedProduct (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hpos : ∀ x, 0 < f x) :
    riemannianVolumeMeasure (I := I.prod J) (M := M × N) (g.warpedProduct h f hf hpos) =
      cast (congrArg (fun m : MeasurableSpace (M × N) => @Measure (M × N) m)
          (prod_borel_eq_borel_of_model (M := M) (N := N) J))
        (((riemannianVolumeMeasure (I := I) (M := M) g).withDensity
            (fun b => ENNReal.ofReal (f b ^ Module.finrank ℝ F))).prod
          (riemannianVolumeMeasure (I := J) (M := N) h)) := by
  have hdens : (fun z : M × N => ENNReal.ofReal
      (riemannianVolumeDensity (I := I.prod J) (g.prod h) (g.warpedProduct h f hf hpos) z)) =
      fun z => ENNReal.ofReal (f z.1 ^ Module.finrank ℝ F) := by
    funext z
    rw [riemannianVolumeDensity_apply_of_mem_chart_source (I := I.prod J) _ _ z
        (mem_chart_source _ z),
      chartDensity_warpedProduct g h f hf hpos z (mem_chart_source _ z),
      mul_div_cancel_right₀ _ (chartDensity_pos (I := I.prod J) (g.prod h) z
        (mem_chart_source _ z)).ne']
  have hσ := riemannianVolumeMeasure_sigmaFinite (I := J) (M := N) h
  have hmeas : Measurable (fun b : M => ENNReal.ofReal (f b ^ Module.finrank ℝ F)) :=
    ENNReal.measurable_ofReal.comp ((hf.continuous.pow _).measurable)
  rw [riemannianVolumeMeasure_eq_withDensity (I := I.prod J) (g.prod h), hdens,
    riemannianVolumeMeasure_prod, cast_measure_withDensity', prod_withDensity_left hmeas]
  exact prod_borel_eq_borel_of_model (M := M) (N := N) J

end Volume

end RicciFlow.Bamler.Structure

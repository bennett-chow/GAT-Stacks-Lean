/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RiemannianVolumeConformalImageSplit
import RicciFlow.Analysis.Manifold.ImageVolumeBound

/-! # (Vi-1): chart change of variables for a conformal injective map, over one child (Vj-2a)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (l.750–771), behind l.770.
Target: (Vi-1) `RiemannianVolumeConformalImageLocalStatement`
(`RiemannianVolumeConformalImageSplit.lean`).

* (Vj-1, generic, PROVED: `chartVolumeImage`) `ChartVolumeImageStatement`: on a chart source
  the Riemannian volume of a Borel set `B` is `∫_{x(B)} √det G ∘ x⁻¹ d(modelHaar)`.
* (Vj-2, child, pointwise) `ConformalChartJacobianStatement`: at a point `p` where
  `Φ^* g = λ² g`, the chart expression `Φ̃ = y ∘ Φ ∘ x⁻¹` is differentiable at `x p` and
  `|det DΦ̃| · √det G_y(Φ p) = λⁿ · √det G_x(p)`.
* (glue, PROVED: `riemannianVolumeConformalImageLocal_of_children`) with
  `V = U ∩ x.source ∩ Φ⁻¹ y.source`, Mathlib's `measurable_image_of_fderivWithin` and
  `lintegral_image_eq_lintegral_abs_det_fderiv_mul` on `x(B)`; in fact equality
  `vol (Φ B) = λⁿ vol B` holds. `riemannianVolumeConformalImageLocal_of_jacobian`: (Vi-1) over
  (Vj-2) alone.
* (Vj-2a, child) `ConformalChartGramStatement`: `Φ̃` is differentiable at `x p` and
  `Aᵀ G_b(Φ p) A = λ² G_a(p)` for its Jacobian matrix `A` in the chart model basis. (Vj-2) over
  (Vj-2a) is PROVED (`conformalChartJacobian_of_gram`, via the linear algebra lemma
  `abs_det_mul_sqrt_det_of_transpose_mul_mul`), so `riemannianVolumeConformalImageLocal_of_gram`
  gives (Vi-1) over (Vj-2a) alone.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- **Child (Vj-1): the chart formula for the Riemannian volume of a Borel set.**
For a Borel `B` inside the source of the chart `x = extChartAt α`,
`vol B = ∫_{x(B)} √det G(x⁻¹ z) d(modelHaar) z`, where `G = chartGramMatrix g α` is the Gram
matrix in the chart model basis and `modelHaar` its Haar measure.
*Why true:* `riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict` gives
`vol = chartLocalMeasure g α` on compact subsets of the source; the source is open in the
σ-compact manifold, hence a countable increasing union of compacts `K_j`, and both measures
agree on `B ∩ K_j`, hence on `B` (continuity from below). On the chart side,
`chartLocalMeasure g α B = ∫_{x.target ∩ x⁻¹⁻¹ B} ρ ∘ x⁻¹ = ∫_{x(B)} ρ ∘ x⁻¹` (as in
`lintegral_extChartAt_image_le`, `ImageVolumeBound.lean`).
*Size:* 50–80 lines. -/
def ChartVolumeImageStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (α : M) (B : Set M),
    B ⊆ (extChartAt (𝓡 n) α).source → MeasurableSet[borel M] B →
    riemannianVolumeMeasure (𝓡 n) M g B =
      ∫⁻ z in extChartAt (𝓡 n) α '' B,
        ENNReal.ofReal (chartDensity g α ((extChartAt (𝓡 n) α).symm z))
          ∂(modelHaar (E := EuclideanSpace ℝ (Fin n)))

/-- **Child (Vj-2): the pointwise Jacobian identity of a conformal map in charts.**
If `Φ` is differentiable at `p` with `Φ^* g = λ² g` at `p`, `p` lies in the source of
`x = extChartAt a` and `Φ p` in that of `y = extChartAt b`, then `Φ̃ = y ∘ Φ ∘ x⁻¹` is
differentiable at `x p` and `|det DΦ̃(x p)| · √det G_b(Φ p) = λⁿ · √det G_a(p)`.
*Why true:* with `eᵢ = D(x⁻¹)(bᵢ)` (`chartBasisVecFiber_eq_mfderiv_extChartAt_symm`) and
`A = [DΦ̃]` in the chart model basis, `DΦ(eᵢ) = Σ_k A_{ki} e'_k` (chain rule for
`Φ ∘ x⁻¹ = y⁻¹ ∘ Φ̃` near `x p`), so `Aᵀ G_b(Φ p) A = λ² G_a(p)`; taking determinants,
`(det A)² det G_b = λ^{2n} det G_a` with both Gram determinants positive; take square roots
(`λ > 0`). *Size:* 60–100 lines (the chain rule in charts and the Gram matrix product). -/
def ConformalChartJacobianStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (lam : ℝ), 0 < lam → ∀ (Φ : M → M) (a b p : M),
    p ∈ (extChartAt (𝓡 n) a).source → Φ p ∈ (extChartAt (𝓡 n) b).source →
    MDifferentiableAt (𝓡 n) (𝓡 n) Φ p →
    (∀ v w : TangentSpace (𝓡 n) p,
      g.inner (Φ p) (mfderiv (𝓡 n) (𝓡 n) Φ p v) (mfderiv (𝓡 n) (𝓡 n) Φ p w) =
        lam ^ 2 * g.inner p v w) →
    DifferentiableAt ℝ (extChartAt (𝓡 n) b ∘ Φ ∘ (extChartAt (𝓡 n) a).symm)
        (extChartAt (𝓡 n) a p) ∧
      |(fderiv ℝ (extChartAt (𝓡 n) b ∘ Φ ∘ (extChartAt (𝓡 n) a).symm)
          (extChartAt (𝓡 n) a p)).det| * chartDensity g b (Φ p) =
        lam ^ n * chartDensity g a p

section Glue

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The inverse chart maps Borel subsets of the chart target to Borel sets. -/
theorem measurableSet_extChartAt_symm_image (b : M) {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT : MeasurableSet[borel _] T) (hTt : T ⊆ (extChartAt (𝓡 n) b).target) :
    MeasurableSet[borel M] ((extChartAt (𝓡 n) b).symm '' T) := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
  have : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
  classical
  have hS : IsOpen (extChartAt (𝓡 n) b).source := isOpen_extChartAt_source b
  have hpw : Measurable ((extChartAt (𝓡 n) b).source.piecewise (extChartAt (𝓡 n) b)
      fun _ => extChartAt (𝓡 n) b b) :=
    ContinuousOn.measurable_piecewise (continuousOn_extChartAt b) continuousOn_const
      hS.measurableSet
  rw [(extChartAt (𝓡 n) b).symm_image_eq_source_inter_preimage hTt]
  convert hS.measurableSet.inter (hpw hT) using 1
  ext p
  constructor <;> rintro ⟨hp, h⟩ <;> refine ⟨hp, ?_⟩
  · rw [mem_preimage, Set.piecewise_eq_of_mem _ _ _ hp]
    exact h
  · rw [mem_preimage, Set.piecewise_eq_of_mem _ _ _ hp] at h
    exact h

/-- **(Vi-1) over (Vj-1) and (Vj-2).** -/
theorem riemannianVolumeConformalImageLocal_of_children
    (hchart : ChartVolumeImageStatement) (hjac : ConformalChartJacobianStatement) :
    RiemannianVolumeConformalImageLocalStatement := by
  intro n M _ _ _ _ _ g lam hlam U Φ hU hinj hΦ a ha
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
  have : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
  set x := extChartAt (𝓡 n) a with hx
  set y := extChartAt (𝓡 n) (Φ a) with hy
  set F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := y ∘ Φ ∘ x.symm with hF
  have hcont : ContinuousOn Φ U := fun p hp => (hΦ p hp).1.continuousAt.continuousWithinAt
  refine ⟨(U ∩ x.source) ∩ Φ ⁻¹' y.source,
    (hcont.mono inter_subset_left).isOpen_inter_preimage
      (hU.inter (isOpen_extChartAt_source a)) (isOpen_extChartAt_source (Φ a)),
    ⟨⟨ha, mem_extChartAt_source a⟩, mem_extChartAt_source (Φ a)⟩, fun p hp => hp.1.1, ?_⟩
  intro B hBV hB
  have hBx : B ⊆ x.source := fun p hp => (hBV hp).1.2
  have hΦB : Φ '' B ⊆ y.source := image_subset_iff.2 fun p hp => (hBV hp).2
  have hjacB : ∀ p ∈ B, DifferentiableAt ℝ F (x p) ∧
      |(fderiv ℝ F (x p)).det| * chartDensity g (Φ a) (Φ p) = lam ^ n * chartDensity g a p :=
    fun p hp => hjac M g lam hlam Φ a (Φ a) p (hBx hp) (hBV hp).2
      (hΦ p (hBV hp).1.1).1 (hΦ p (hBV hp).1.1).2
  have hSm : MeasurableSet (x '' B) :=
    RicciFlow.Analysis.Manifold.measurableSet_extChartAt_image (E := EuclideanSpace ℝ (Fin n))
      (M := M) a B hB hBx
  have hF' : ∀ z ∈ x '' B, HasFDerivWithinAt F (fderiv ℝ F z) (x '' B) z := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hjacB p hp).1.hasFDerivAt.hasFDerivWithinAt
  have hFx : ∀ p ∈ B, F (x p) = y (Φ p) := fun p hp => by
    change y (Φ (x.symm (x p))) = y (Φ p)
    rw [x.left_inv (hBx hp)]
  have hFinj : InjOn F (x '' B) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    rw [hFx p hp, hFx q hq] at hpq
    rw [hinj (hBV hp).1.1 (hBV hq).1.1 (y.injOn (hBV hp).2 (hBV hq).2 hpq)]
  have hFS : F '' (x '' B) = y '' (Φ '' B) := by
    rw [image_image, image_image]
    exact image_congr hFx
  have hFSm : MeasurableSet (F '' (x '' B)) := measurable_image_of_fderivWithin hSm hF' hFinj
  have hΦBm : MeasurableSet (Φ '' B) := by
    have h := measurableSet_extChartAt_symm_image (Φ a) hFSm (by
      rw [hFS]
      exact image_subset_iff.2 fun q hq => y.map_source (hΦB hq))
    rwa [hFS, y.symm_image_image_of_subset_source hΦB] at h
  refine ⟨hΦBm, le_of_eq ?_⟩
  have hρ : ∀ p ∈ B, ENNReal.ofReal |(fderiv ℝ F (x p)).det| *
      ENNReal.ofReal (chartDensity g (Φ a) (y.symm (F (x p)))) =
      ENNReal.ofReal (lam ^ n) * ENNReal.ofReal (chartDensity g a (x.symm (x p))) := by
    intro p hp
    rw [hFx p hp, y.left_inv (hΦB ⟨p, hp, rfl⟩), x.left_inv (hBx hp),
      ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg hlam.le _),
      (hjacB p hp).2]
  calc ENNReal.ofReal (lam ^ n) * riemannianVolumeMeasure (𝓡 n) M g B
      = ENNReal.ofReal (lam ^ n) * ∫⁻ z in x '' B, ENNReal.ofReal (chartDensity g a (x.symm z))
          ∂(modelHaar (E := EuclideanSpace ℝ (Fin n))) := by
        rw [hchart M g a B hBx hB]
    _ = ∫⁻ z in x '' B, ENNReal.ofReal |(fderiv ℝ F z).det| *
          ENNReal.ofReal (chartDensity g (Φ a) (y.symm (F z)))
          ∂(modelHaar (E := EuclideanSpace ℝ (Fin n))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun hSm ?_
        rintro _ ⟨p, hp, rfl⟩
        exact (hρ p hp).symm
    _ = ∫⁻ w in F '' (x '' B), ENNReal.ofReal (chartDensity g (Φ a) (y.symm w))
          ∂(modelHaar (E := EuclideanSpace ℝ (Fin n))) :=
        (lintegral_image_eq_lintegral_abs_det_fderiv_mul (modelHaar (E := EuclideanSpace ℝ (Fin n)))
          hSm hF' hFinj fun w => ENNReal.ofReal (chartDensity g (Φ a) (y.symm w))).symm
    _ = riemannianVolumeMeasure (𝓡 n) M g (Φ '' B) := by
        rw [hFS, hchart M g (Φ a) (Φ '' B) hΦB hΦBm]

/-- **(Vj-1) PROVED.** The chart formula for the Riemannian volume of a Borel subset of a chart
source: exhaust the source by compacts, compare on each with
`riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict`, and unfold
`chartLocalMeasure` with `chartLocalMeasure_lintegral`. -/
theorem chartVolumeImage : ChartVolumeImageStatement := by
  intro n M _ _ _ _ _ g α B hBs hB
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
  have : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
  classical
  set φ := extChartAt (𝓡 n) α with hφ
  have hW : IsOpen φ.source := isOpen_extChartAt_source α
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M
  have : LocallyCompactSpace φ.source := hW.locallyCompactSpace
  let K : ℕ → Set M := fun j => (↑) '' compactCovering φ.source j
  have hKc : ∀ j, IsCompact (K j) := fun j =>
    (isCompact_compactCovering φ.source j).image continuous_subtype_val
  have hKs : ∀ j, K j ⊆ φ.source := fun j => by
    rintro _ ⟨q, -, rfl⟩
    exact q.2
  have hKm : Monotone K := fun i j hij => image_mono (compactCovering_subset φ.source hij)
  have hKu : ⋃ j, K j = φ.source := by
    rw [← image_iUnion, iUnion_compactCovering, image_univ, Subtype.range_coe]
  have hmono : Monotone fun j => B ∩ K j := fun i j hij => inter_subset_inter_right _ (hKm hij)
  have hBK : B = ⋃ j, B ∩ K j := by rw [← inter_iUnion, hKu, inter_eq_left.2 hBs]
  have h1 : riemannianVolumeMeasure (𝓡 n) M g B = chartLocalMeasure g α B := by
    rw [hBK, hmono.measure_iUnion, hmono.measure_iUnion]
    refine iSup_congr fun j => ?_
    rw [← Measure.restrict_apply hB, ← Measure.restrict_apply hB,
      riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g α (hKc j)
        (by rw [← extChartAt_source (𝓡 n)]; exact hKs j)]
  have hφB : MeasurableSet (φ '' B) :=
    RicciFlow.Analysis.Manifold.measurableSet_extChartAt_image (E := EuclideanSpace ℝ (Fin n))
      (M := M) α B hB hBs
  have hφBt : φ '' B ⊆ φ.target := image_subset_iff.2 fun p hp => φ.map_source (hBs hp)
  have hT : IsOpen φ.target := isOpen_extChartAt_target α
  rw [h1]
  calc chartLocalMeasure g α B
      = ∫⁻ y in φ.target, ENNReal.ofReal (chartDensity g α (φ.symm y)) *
          B.indicator (1 : M → ℝ≥0∞) (φ.symm y) ∂(modelHaar (E := EuclideanSpace ℝ (Fin n))) := by
        rw [← lintegral_indicator_one hB, chartLocalMeasure_lintegral g α
          (Measurable.indicator (f := (1 : M → ℝ≥0∞)) measurable_one hB)]
    _ = ∫⁻ y in φ.target, (φ '' B).indicator
          (fun y => ENNReal.ofReal (chartDensity g α (φ.symm y))) y
          ∂(modelHaar (E := EuclideanSpace ℝ (Fin n))) := by
        refine setLIntegral_congr_fun hT.measurableSet fun y hy => ?_
        by_cases hyB : φ.symm y ∈ B
        · have hyimg : y ∈ φ '' B := ⟨φ.symm y, hyB, φ.right_inv hy⟩
          rw [indicator_of_mem hyB, indicator_of_mem hyimg,
            Pi.one_apply, mul_one]
        · have hyimg : y ∉ φ '' B := by
            rintro ⟨p, hp, rfl⟩
            exact hyB (by rwa [φ.left_inv (hBs hp)])
          rw [indicator_of_notMem hyB, indicator_of_notMem hyimg, mul_zero]
    _ = ∫⁻ z in φ '' B, ENNReal.ofReal (chartDensity g α (φ.symm z))
          ∂(modelHaar (E := EuclideanSpace ℝ (Fin n))) := by
        rw [lintegral_indicator hφB, Measure.restrict_restrict hφB, inter_eq_left.2 hφBt]

/-- **(Vi-1) over (Vj-2) alone.** -/
theorem riemannianVolumeConformalImageLocal_of_jacobian
    (hjac : ConformalChartJacobianStatement) : RiemannianVolumeConformalImageLocalStatement :=
  riemannianVolumeConformalImageLocal_of_children chartVolumeImage hjac

end Glue

section Jacobian

open DifferentialGeometry.Tensor.Coordinates

/-- Linear algebra behind (Vj-2): `Aᵀ G' A = λ² G` with `λ ≥ 0` gives
`|det A| √det G' = λ^{card ι} √det G`. -/
theorem abs_det_mul_sqrt_det_of_transpose_mul_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 ≤ lam) (A G G' : Matrix ι ι ℝ)
    (h : A.transpose * G' * A = lam ^ 2 • G) :
    |A.det| * Real.sqrt G'.det = lam ^ Fintype.card ι * Real.sqrt G.det := by
  have hdet : A.det ^ 2 * G'.det = (lam ^ Fintype.card ι) ^ 2 * G.det := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul] at this
    calc A.det ^ 2 * G'.det = A.det * G'.det * A.det := by ring
      _ = (lam ^ 2) ^ Fintype.card ι * G.det := this
      _ = (lam ^ Fintype.card ι) ^ 2 * G.det := by ring
  rw [← Real.sqrt_sq (abs_nonneg A.det), ← Real.sqrt_sq (pow_nonneg hlam (Fintype.card ι)),
    ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (sq_nonneg _), sq_abs, hdet]

/-- The matrix of `D(y ∘ Φ ∘ x⁻¹)(x p)` (`x = extChartAt a`, `y = extChartAt b`) in the chart
model basis. -/
def conformalChartJacobianMatrix {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (Φ : M → M) (a b p : M) :
    Matrix (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ :=
  LinearMap.toMatrix (chartModelBasis (EuclideanSpace ℝ (Fin n)))
    (chartModelBasis (EuclideanSpace ℝ (Fin n)))
    (fderiv ℝ (extChartAt (𝓡 n) b ∘ Φ ∘ (extChartAt (𝓡 n) a).symm) (extChartAt (𝓡 n) a p) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))

/-- **Child (Vj-2a): the Gram-matrix form of `Φ^* g = λ² g` in charts.** Hypotheses of (Vj-2)
(without `λ > 0`). Then `Φ̃ = y ∘ Φ ∘ x⁻¹` is differentiable at `x p` and, with `A` its Jacobian
matrix in the chart model basis, `Aᵀ G_b(Φ p) A = λ² G_a(p)`.
*Why true:* `Φ̃` is a composition of maps differentiable at the relevant points
(`mdifferentiableAt_iff_differentiableAt` in the model space). With
`eᵢ = D(x⁻¹)(bᵢ) = chartBasisVecFiber a i p` (`chartBasisVecFiber_eq_mfderiv_extChartAt_symm`)
and `Φ ∘ x⁻¹ = y⁻¹ ∘ Φ̃` near `x p`, the chain rule gives `DΦ(eⱼ) = Σ_k A_{kj} e'_k(Φ p)`, so
`g(DΦ eᵢ, DΦ eⱼ) = (Aᵀ G_b(Φ p) A)ᵢⱼ`, which is `λ² G_a(p)ᵢⱼ` by hypothesis.
*Size:* 60–90 lines. -/
def ConformalChartGramStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (lam : ℝ) (Φ : M → M) (a b p : M),
    p ∈ (extChartAt (𝓡 n) a).source → Φ p ∈ (extChartAt (𝓡 n) b).source →
    MDifferentiableAt (𝓡 n) (𝓡 n) Φ p →
    (∀ v w : TangentSpace (𝓡 n) p,
      g.inner (Φ p) (mfderiv (𝓡 n) (𝓡 n) Φ p v) (mfderiv (𝓡 n) (𝓡 n) Φ p w) =
        lam ^ 2 * g.inner p v w) →
    DifferentiableAt ℝ (extChartAt (𝓡 n) b ∘ Φ ∘ (extChartAt (𝓡 n) a).symm)
        (extChartAt (𝓡 n) a p) ∧
      (conformalChartJacobianMatrix Φ a b p).transpose * chartGramMatrix g b (Φ p) *
          conformalChartJacobianMatrix Φ a b p =
        lam ^ 2 • chartGramMatrix g a p

/-- **(Vj-2) over (Vj-2a)**: determinants and square roots
(`abs_det_mul_sqrt_det_of_transpose_mul_mul`). -/
theorem conformalChartJacobian_of_gram (hgram : ConformalChartGramStatement) :
    ConformalChartJacobianStatement := by
  intro n M _ _ _ g lam hlam Φ a b p hp hΦp hd hconf
  obtain ⟨hdiff, hG⟩ := hgram M g lam Φ a b p hp hΦp hd hconf
  refine ⟨hdiff, ?_⟩
  have h := abs_det_mul_sqrt_det_of_transpose_mul_mul hlam.le _ _ _ hG
  have hk : Fintype.card (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) = n := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  rw [hk, conformalChartJacobianMatrix, LinearMap.det_toMatrix] at h
  exact h

/-- **(Vi-1) over (Vj-2a) alone.** -/
theorem riemannianVolumeConformalImageLocal_of_gram (hgram : ConformalChartGramStatement) :
    RiemannianVolumeConformalImageLocalStatement :=
  riemannianVolumeConformalImageLocal_of_jacobian (conformalChartJacobian_of_gram hgram)

end Jacobian

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HomothetyFlowVolumeSplit

/-! # (Hv-3): volume under a conformal injective map, over one chart-level child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (l.750–771), behind l.770.
Target: (Hv-3) `RiemannianVolumeConformalImageStatement` (`HomothetyFlowVolumeSplit.lean`): if
`Φ` is injective on an open `U`, differentiable there with `Φ^* g = λ² g`, then
`λⁿ vol B ≤ vol (Φ B)` for every `B ⊆ U` (outer measure).

* (Vi-1, child, generic chart change of variables) `RiemannianVolumeConformalImageLocalStatement`:
  every `a ∈ U` has an open neighbourhood `V ⊆ U` such that for Borel `B ⊆ V` the image `Φ B` is
  Borel and `λⁿ vol B ≤ vol (Φ B)`.
* (Vi-2, glue, PROVED: `riemannianVolumeConformalImage_measurable_of_local`) localisation: a
  countable subcover of `U` (second countable), disjointed pieces, countable additivity on both
  sides (the image pieces are disjoint by injectivity on `U`).
* (Vi-3, glue, PROVED: `riemannianVolumeConformalImage_of_local`) outer-measure hull: for
  arbitrary `B ⊆ U` take `C = toMeasurable (Φ B)` and `B' = U ∩ Φ⁻¹ C ⊇ B` (Borel, `Φ` is
  continuous on the open `U`); then `λⁿ vol B ≤ λⁿ vol B' ≤ vol (Φ B') ≤ vol C = vol (Φ B)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- **Child (Vi-1): the chart-level change of variables for a conformal injective map.**
Hypotheses of (Hv-3). Every `a ∈ U` has an open neighbourhood `V ⊆ U` such that for every Borel
`B ⊆ V` the image `Φ B` is Borel and `λⁿ vol B ≤ vol (Φ B)`.
*Why true:* take `V = U ∩ (chartAt a).source ∩ Φ⁻¹ (chartAt (Φ a)).source` (open: `Φ` is
continuous on the open `U`). With `x = φ_a`, `y = φ_{Φ a}` and `Φ̃ = y ∘ Φ ∘ x⁻¹` on `x(V)`,
`Φ̃` is differentiable and injective, and `Φ^* g = λ² g` reads `DΦ̃ᵀ G'(Φ̃) DΦ̃ = λ² G` for the
Gram matrices, so `|det DΦ̃| √det G'(Φ̃) = λⁿ √det G`. Mathlib's
`measurable_image_of_fderivWithin` gives `Φ̃ (x B)` Borel (hence `Φ B` Borel), and
`lintegral_image_eq_lintegral_abs_det_fderiv_mul` with the chart formula
`vol = √det G dx` on chart sources
(`riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict`, `chartLocalMeasure`, extended
from compact to Borel sets by inner regularity) gives
`vol (Φ B) = ∫_{x B} |det DΦ̃| √det G'(Φ̃) = λⁿ vol B`.
*Size:* 120–180 lines (the chart formula for Borel subsets of a chart source; the Gram-matrix
identity from `mfderiv` in charts; the Euclidean change of variables). -/
def RiemannianVolumeConformalImageLocalStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (lam : ℝ), 0 < lam →
    ∀ (U : Set M) (Φ : M → M), IsOpen U → InjOn Φ U →
    (∀ a ∈ U, MDifferentiableAt (𝓡 n) (𝓡 n) Φ a ∧
      ∀ v w : TangentSpace (𝓡 n) a,
        g.inner (Φ a) (mfderiv (𝓡 n) (𝓡 n) Φ a v) (mfderiv (𝓡 n) (𝓡 n) Φ a w) =
          lam ^ 2 * g.inner a v w) →
    ∀ a ∈ U, ∃ V : Set M, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
      ∀ B ⊆ V, MeasurableSet[borel M] B →
        MeasurableSet[borel M] (Φ '' B) ∧
          ENNReal.ofReal (lam ^ n) * riemannianVolumeMeasure (𝓡 n) M g B ≤
            riemannianVolumeMeasure (𝓡 n) M g (Φ '' B)

section Glue

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **(Vi-2) Localisation.** Over (Vi-1), the conclusion of (Hv-3) for Borel `B ⊆ U`. -/
theorem riemannianVolumeConformalImage_measurable_of_local
    (hloc : RiemannianVolumeConformalImageLocalStatement)
    (g : SmoothRiemannianMetric (𝓡 n) M) {lam : ℝ} (hlam : 0 < lam) {U : Set M} {Φ : M → M}
    (hU : IsOpen U) (hinj : InjOn Φ U)
    (hΦ : ∀ a ∈ U, MDifferentiableAt (𝓡 n) (𝓡 n) Φ a ∧
      ∀ v w : TangentSpace (𝓡 n) a,
        g.inner (Φ a) (mfderiv (𝓡 n) (𝓡 n) Φ a v) (mfderiv (𝓡 n) (𝓡 n) Φ a w) =
          lam ^ 2 * g.inner a v w)
    {B : Set M} (hBU : B ⊆ U) (hB : MeasurableSet B) :
    ENNReal.ofReal (lam ^ n) * riemannianVolumeMeasure (𝓡 n) M g B ≤
      riemannianVolumeMeasure (𝓡 n) M g (Φ '' B) := by
  choose V hVo hmem hVU hVB using hloc M g lam hlam U Φ hU hinj hΦ
  let W : U → Set M := fun a => V a a.2
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W (fun a => hVo a a.2)
  rcases B.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hUW : U ⊆ ⋃ a ∈ T, W a := by
    intro x hx
    rw [hTU]
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hmem x hx⟩
  have hTne : T.Nonempty := by
    obtain ⟨a, haT, -⟩ := mem_iUnion₂.1 (hUW (hBU hx₀))
    exact ⟨a, haT⟩
  obtain ⟨e, rfl⟩ := hTc.exists_eq_range hTne
  let Wn : ℕ → Set M := fun k => W (e k)
  have hcov : B ⊆ ⋃ k, Wn k := by
    intro x hx
    obtain ⟨a, ⟨k, rfl⟩, hxa⟩ := mem_iUnion₂.1 (hUW (hBU hx))
    exact mem_iUnion.2 ⟨k, hxa⟩
  let D : ℕ → Set M := fun k => B ∩ disjointed Wn k
  have hDm : ∀ k, MeasurableSet (D k) := fun k =>
    hB.inter (MeasurableSet.disjointed (fun j => (hVo _ (e j).2).measurableSet) k)
  have hDd : Pairwise (Function.onFun Disjoint D) := fun i j hij =>
    (disjoint_disjointed Wn hij).mono inter_subset_right inter_subset_right
  have hBD : B = ⋃ k, D k := by
    simp only [D]
    rw [← inter_iUnion, iUnion_disjointed]
    exact (inter_eq_left.2 hcov).symm
  have hloc' : ∀ k, MeasurableSet (Φ '' D k) ∧
      ENNReal.ofReal (lam ^ n) * riemannianVolumeMeasure (𝓡 n) M g (D k) ≤
        riemannianVolumeMeasure (𝓡 n) M g (Φ '' D k) := fun k =>
    hVB (e k) (e k).2 (D k) (inter_subset_right.trans (disjointed_subset _ _)) (hDm k)
  have himgd : Pairwise (Function.onFun Disjoint fun k => Φ '' D k) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hyx := hinj (hBU hy.1) (hBU hx.1) hxy
    subst hyx
    exact Set.disjoint_left.1 (hDd hij) hx hy
  calc ENNReal.ofReal (lam ^ n) * riemannianVolumeMeasure (𝓡 n) M g B
      = ENNReal.ofReal (lam ^ n) * ∑' k, riemannianVolumeMeasure (𝓡 n) M g (D k) := by
        rw [← measure_iUnion hDd hDm, ← hBD]
    _ = ∑' k, ENNReal.ofReal (lam ^ n) * riemannianVolumeMeasure (𝓡 n) M g (D k) :=
        ENNReal.tsum_mul_left.symm
    _ ≤ ∑' k, riemannianVolumeMeasure (𝓡 n) M g (Φ '' D k) :=
        ENNReal.tsum_le_tsum fun k => (hloc' k).2
    _ = riemannianVolumeMeasure (𝓡 n) M g (Φ '' B) := by
        rw [← measure_iUnion himgd fun k => (hloc' k).1, ← image_iUnion, ← hBD]

/-- **(Vi-3) Outer-measure hull.** Over (Vi-1), the conclusion of (Hv-3) for arbitrary
`B ⊆ U`: with `C = toMeasurable (Φ B)` and the Borel set `B' = U ∩ Φ⁻¹ C ⊇ B`,
`λⁿ vol B ≤ λⁿ vol B' ≤ vol (Φ B') ≤ vol C = vol (Φ B)`. -/
theorem riemannianVolumeConformalImage_hull_of_local
    (hloc : RiemannianVolumeConformalImageLocalStatement)
    (g : SmoothRiemannianMetric (𝓡 n) M) {lam : ℝ} (hlam : 0 < lam) {U : Set M} {Φ : M → M}
    (hU : IsOpen U) (hinj : InjOn Φ U)
    (hΦ : ∀ a ∈ U, MDifferentiableAt (𝓡 n) (𝓡 n) Φ a ∧
      ∀ v w : TangentSpace (𝓡 n) a,
        g.inner (Φ a) (mfderiv (𝓡 n) (𝓡 n) Φ a v) (mfderiv (𝓡 n) (𝓡 n) Φ a w) =
          lam ^ 2 * g.inner a v w)
    {B : Set M} (hBU : B ⊆ U) :
    ENNReal.ofReal (lam ^ n) * riemannianVolumeMeasure (𝓡 n) M g B ≤
      riemannianVolumeMeasure (𝓡 n) M g (Φ '' B) := by
  classical
  set μ := riemannianVolumeMeasure (𝓡 n) M g
  set C := toMeasurable μ (Φ '' B)
  have hcont : ContinuousOn Φ U := fun a ha => (hΦ a ha).1.continuousAt.continuousWithinAt
  have hpw : Measurable (U.piecewise Φ id) :=
    hcont.measurable_piecewise continuous_id.continuousOn hU.measurableSet
  set B' := U ∩ U.piecewise Φ id ⁻¹' C
  have hB' : MeasurableSet B' := hU.measurableSet.inter (hpw (measurableSet_toMeasurable _ _))
  have hBB' : B ⊆ B' := fun x hx => ⟨hBU hx, by
    simp only [mem_preimage, piecewise_eq_of_mem _ _ _ (hBU hx)]
    exact subset_toMeasurable _ _ ⟨x, hx, rfl⟩⟩
  have himg : Φ '' B' ⊆ C := by
    rintro _ ⟨x, ⟨hxU, hxC⟩, rfl⟩
    simpa only [mem_preimage, piecewise_eq_of_mem _ _ _ hxU] using hxC
  calc ENNReal.ofReal (lam ^ n) * μ B ≤ ENNReal.ofReal (lam ^ n) * μ B' := by
        gcongr
    _ ≤ μ (Φ '' B') := riemannianVolumeConformalImage_measurable_of_local hloc g hlam hU hinj hΦ
        inter_subset_left hB'
    _ ≤ μ C := measure_mono himg
    _ = μ (Φ '' B) := measure_toMeasurable _

/-- **(Hv-3) over (Vi-1)**: localisation (Vi-2) and the outer-measure hull (Vi-3). -/
theorem riemannianVolumeConformalImage_of_local
    (hloc : RiemannianVolumeConformalImageLocalStatement) :
    RiemannianVolumeConformalImageStatement := by
  intro n M _ _ _ _ _ g lam hlam U Φ hU hinj hΦ B hBU
  exact riemannianVolumeConformalImage_hull_of_local hloc g hlam hU hinj hΦ hBU

end Glue

end RicciFlow.Bamler.Structure

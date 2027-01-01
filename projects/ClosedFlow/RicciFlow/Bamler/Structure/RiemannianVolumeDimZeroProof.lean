/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RiemannianVolumeLocallyExpandingProof
import RicciFlow.Bamler.Structure.Thm1569FlowBoxOpenExpansionProof
import DifferentialGeometry.Geometry.Metric.RestrictionDistance

/-! # (b-ii-3-0) dimension `0`: Riemannian volume counts points

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724).
This file proves the dimension-`0` child `RiemannianVolumeLeImageDimZeroStatement`
(`RiemannianVolumeLocallyExpandingProof.lean`), and with it the generic node (b-ii-3)
`RiemannianVolumeLeImageOfLocallyExpandingStatement` in every dimension.

The model `EuclideanSpace ℝ (Fin 0)` is a point, so every chart source is a singleton and a
`0`-dimensional manifold is discrete. In the chart at `x` the singleton `{x}` pulls back to the
whole (one-point) chart target, the `0 × 0` Gram determinant is `1`, and so
`|{x}|_g = modelHaar univ` for every metric `g` (`riemannianVolumeMeasure_singleton_dimZero`).
A compact set is finite, and its volume is `#K · modelHaar univ`.

The measurable structures of the library are private `borel` instances. We never rewrite with
the product measurable structure of `EuclideanSpace`: the proofs install `borel` locally, and
the chart inverse is measurable because its domain is a subsingleton.

It also proves the generic (E2) `RiemannianEDistLocallyNonexpandingOfMetricLeStatement`
(`Thm1569FlowBoxOpenExpansionProof.lean`): if `Ψ` is `C¹` on the open `O` with `Ψ^* g ≤ h`, then
by the chain rule `d_g(Ψ x, Ψ y) ≤ d_{h|_O}(x, y)` for all `x, y ∈ O`
(`riemannianEDistOf_le_restrictOpen_of_metricLe`), and near `q` the restricted distance equals
`d_h` (`exists_mem_nhds_riemannianEDistOf_restrictOpen_eq`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)
open scoped Manifold ContDiff ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The model space of dimension `0` is a point. -/
theorem euclideanSpace_fin_zero_subsingleton : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
  ⟨fun a b => by ext i; exact i.elim0⟩

section DimZero

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M]

/-- In dimension `0` the chart source at `x` is `{x}`. -/
theorem chartAt_source_eq_singleton_dimZero (x : M) :
    (chartAt (EuclideanSpace ℝ (Fin 0)) x).source = {x} := by
  have _ := euclideanSpace_fin_zero_subsingleton
  ext y
  constructor
  · intro hy
    exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hy (mem_chart_source _ x)
      (Subsingleton.elim _ _)
  · rintro rfl
    exact mem_chart_source _ y

/-- A `0`-dimensional manifold is discrete. -/
theorem discreteTopology_dimZero : DiscreteTopology M := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
  rw [← chartAt_source_eq_singleton_dimZero x]
  exact (chartAt _ x).open_source

variable [IsManifold (𝓡 0) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Every point of a `0`-dimensional Riemannian manifold has volume `modelHaar univ`**,
independently of the manifold and of the metric. -/
theorem riemannianVolumeMeasure_singleton_dimZero (g : SmoothRiemannianMetric (𝓡 0) M)
    (x : M) :
    riemannianVolumeMeasure (𝓡 0) M g {x} =
      Integral.Measure.modelHaar (E := EuclideanSpace ℝ (Fin 0)) univ := by
  have _ := euclideanSpace_fin_zero_subsingleton
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 0)) := borel _
  have _ : BorelSpace (EuclideanSpace ℝ (Fin 0)) := ⟨rfl⟩
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have hpre : (extChartAt (𝓡 0) x).symm ⁻¹' {x} = univ := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, mem_univ, iff_true]
    rw [Subsingleton.elim y (extChartAt (𝓡 0) x x)]
    exact extChartAt_to_inv x
  have htarget : (extChartAt (𝓡 0) x).target = univ :=
    eq_univ_of_forall fun y => by
      rw [Subsingleton.elim y (extChartAt (𝓡 0) x x)]
      exact mem_extChartAt_target x
  have hdens (y : EuclideanSpace ℝ (Fin 0)) :
      ENNReal.ofReal (Integral.Measure.chartDensity g x ((extChartAt (𝓡 0) x).symm y)) = 1 := by
    have _ : IsEmpty (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := by
      rw [finrank_euclideanSpace_fin]
      infer_instance
    simp [Integral.Measure.chartDensity, Matrix.det_isEmpty]
  rw [PDE.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_apply_eq_chart_of_subset_source
      g x (singleton_subset_iff.mpr (mem_chart_source _ x)),
    Integral.Measure.chartLocalMeasure_def,
    Measure.map_apply (f := (extChartAt (𝓡 0) x).symm) Subsingleton.measurable
      (measurableSet_singleton x),
    hpre, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [hdens, lintegral_one, Measure.restrict_apply_univ, htarget]

/-- The volume of a finite set in dimension `0` is its cardinality times `modelHaar univ`. -/
theorem riemannianVolumeMeasure_finset_dimZero (g : SmoothRiemannianMetric (𝓡 0) M)
    (s : Finset M) :
    riemannianVolumeMeasure (𝓡 0) M g ↑s =
      s.card * Integral.Measure.modelHaar (E := EuclideanSpace ℝ (Fin 0)) univ := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  rw [← sum_measure_singleton (μ := riemannianVolumeMeasure (𝓡 0) M g)]
  simp only [riemannianVolumeMeasure_singleton_dimZero, Finset.sum_const, nsmul_eq_mul]

end DimZero

/-- **(b-ii-3-0) PROVED: dimension `0`.** A map injective on a compact subset `K` of a
`0`-dimensional Riemannian manifold does not decrease its volume (in fact preserves it): `K` is
finite and every point has volume `modelHaar univ` on both sides. -/
theorem riemannianVolumeLeImageDimZero : RiemannianVolumeLeImageDimZeroStatement.{u} := by
  intro M N _ _ _ _ _ _ _ _ _ _ g h Φ K hK hinj
  classical
  have _ : DiscreteTopology M := discreteTopology_dimZero
  obtain ⟨s, rfl⟩ : ∃ s : Finset M, ↑s = K := ⟨hK.finite_of_discrete.toFinset, by simp⟩
  refine le_of_eq ?_
  rw [← Finset.coe_image, riemannianVolumeMeasure_finset_dimZero,
    riemannianVolumeMeasure_finset_dimZero, Finset.card_image_of_injOn hinj]

/-- **(b-ii-3) PROVED in every dimension.** A continuous, injective, open, locally
distance-expanding map on an open set does not decrease the Riemannian volume of Borel
subsets. -/
theorem riemannianVolumeLeImageOfLocallyExpanding :
    RiemannianVolumeLeImageOfLocallyExpandingStatement.{u} :=
  riemannianVolumeLeImageOfLocallyExpanding_of_dimZero riemannianVolumeLeImageDimZero

/-! ## (E2) a `C¹` map with `Ψ^* g ≤ h` is locally nonexpanding -/

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Chain rule on an open set.** If `Ψ` is `C¹` on the open set `U` with `Ψ^* g ≤ h` there, then
`d_g(Ψ x, Ψ y) ≤ d_{h|_U}(x, y)` for all `x, y ∈ U`. -/
theorem riemannianEDistOf_le_restrictOpen_of_metricLe {m₁ m₂ : ℕ} {M N : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m₁)) M] [IsManifold (𝓡 m₁) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m₂)) N] [IsManifold (𝓡 m₂) ∞ N]
    [T2Space N] (g : SmoothRiemannianMetric (𝓡 m₁) M) (h : SmoothRiemannianMetric (𝓡 m₂) N)
    (U : TopologicalSpace.Opens N) (Ψ : N → M) (hΨ : ContMDiffOn (𝓡 m₂) (𝓡 m₁) 1 Ψ U)
    (hle : ∀ q ∈ (U : Set N), ∀ w : TangentSpace (𝓡 m₂) q,
      g.inner (Ψ q) (mfderiv (𝓡 m₂) (𝓡 m₁) Ψ q w) (mfderiv (𝓡 m₂) (𝓡 m₁) Ψ q w) ≤
        h.inner q w w)
    (x y : U) :
    riemannianEDistOf (I := 𝓡 m₁) g (Ψ x) (Ψ y) ≤
      riemannianEDistOf (I := 𝓡 m₂) (h.restrictOpen (I := 𝓡 m₂) U) x y := by
  rw [edistOf_iInf, edistOf_iInf]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  have hΨU : ContMDiff (𝓡 m₂) (𝓡 m₁) 1 (Ψ ∘ (Subtype.val : U → N)) :=
    hΨ.comp_contMDiff (contMDiff_subtype_val (I := 𝓡 m₂) (U := U)) fun z => z.2
  let γM : Path (Ψ x) (Ψ y) := γ.map hΨU.continuous
  have hγM : CMDiff 1 γM := hΨU.comp hγ
  refine iInf_le_of_le γM (iInf_le_of_le hγM ?_)
  refine lintegral_mono fun t => ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  have hval : MDifferentiableAt (𝓡 m₂) (𝓡 m₂) (Subtype.val : U → N) (γ t) :=
    ((contMDiff_subtype_val (I := 𝓡 m₂) (U := U)).contMDiffAt).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hγd : MDifferentiableAt (𝓡∂ 1) (𝓡 m₂) γ t :=
    hγ.mdifferentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hΨd : MDifferentiableAt (𝓡 m₂) (𝓡 m₁) Ψ (γ t : N) :=
    (hΨ.contMDiffAt (U.isOpen.mem_nhds (γ t).2)).mdifferentiableAt
      (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have h1 := mfderiv_comp_apply t hval hγd (1 : TangentSpace (𝓡∂ 1) t)
  rw [mfderiv_subtype_val_apply (I := 𝓡 m₂) U (γ t)] at h1
  have h2 := mfderiv_comp_apply t hΨd (hval.comp t hγd) (1 : TangentSpace (𝓡∂ 1) t)
  change g.inner (Ψ (γ t : N))
      (mfderiv (𝓡∂ 1) (𝓡 m₁) (Ψ ∘ (Subtype.val ∘ γ)) t (1 : TangentSpace (𝓡∂ 1) t))
      (mfderiv (𝓡∂ 1) (𝓡 m₁) (Ψ ∘ (Subtype.val ∘ γ)) t (1 : TangentSpace (𝓡∂ 1) t)) ≤
    (h.restrictOpen (I := 𝓡 m₂) U).inner (γ t)
      (mfderiv (𝓡∂ 1) (𝓡 m₂) γ t (1 : TangentSpace (𝓡∂ 1) t))
      (mfderiv (𝓡∂ 1) (𝓡 m₂) γ t (1 : TangentSpace (𝓡∂ 1) t))
  rw [h2, h1, SmoothRiemannianMetric.restrictOpen_inner]
  exact hle _ (γ t).2 _

/-- **(E2) PROVED.** A `C¹` map with `Ψ^* g ≤ h` on an open set is locally `1`-Lipschitz for the
Riemannian distances. -/
theorem riemannianEDistLocallyNonexpandingOfMetricLe :
    RiemannianEDistLocallyNonexpandingOfMetricLeStatement.{u} := by
  intro m₁ m₂ M N _ _ _ _ _ _ _ _ g h O Ψ hO hΨ hle q hq
  let U : TopologicalSpace.Opens N := ⟨O, hO⟩
  have _ : LocallyCompactSpace N :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin m₂)) N
  obtain ⟨V, hV, hVeq⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq h U
      ⟨q, hq⟩
  refine ⟨V ∩ O, Filter.inter_mem hV (hO.mem_nhds hq), fun x hx y hy => ?_⟩
  have key := riemannianEDistOf_le_restrictOpen_of_metricLe g h U Ψ hΨ hle ⟨x, hx.2⟩ ⟨y, hy.2⟩
  rwa [hVeq ⟨x, hx.2⟩ ⟨y, hy.2⟩ hx.1 hy.1] at key

/-- **(b-ii-2) over (E1) alone**, now that (E2) is proved. -/
theorem thm1569FlowBoxExpansion'_of_forwardContraction {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n Δ : ℕ}
    (hE1 : Thm1569FlowBoxForwardContractionStatement'.{u} E n Δ) :
    Thm1569FlowBoxExpansionStatement'.{u} E n Δ :=
  thm1569FlowBoxExpansion'_of_children hE1 riemannianEDistLocallyNonexpandingOfMetricLe

end RicciFlow.Bamler.Structure

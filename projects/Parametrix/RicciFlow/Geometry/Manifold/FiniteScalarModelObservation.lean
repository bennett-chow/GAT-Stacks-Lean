/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteScalarObservation
import RicciFlow.Analysis.Manifold.ChartJetModelChange
import RicciFlow.Geometry.Manifold.IdentityModel

/-!
# Intrinsic finite norms and observations in another model

A linear change of coordinate model preserves the actual scalar functions.
The intrinsic norm in the original background metric is equivalent to the
actual finite observations in the changed model, with fixed constants.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold ChartedSpace
open scoped ContDiff Topology Manifold
open DifferentialGeometry RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold
namespace FiniteCovariantComponents
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- Pull back a genuine compact coordinate core to the original linear model. -/
def originalModelCore (e : E ≃L[ℝ] F)
    (K : CompactPreferredChartCore (I.transContinuousLinearEquiv e) M) :
    CompactPreferredChartCore I M where
  center := K.center
  carrier := e.symm '' K.carrier
  isCompact := K.isCompact.image e.symm.continuous
  subset_target := by
    rintro _ ⟨y, hy, rfl⟩
    have h := K.subset_target hy
    rw [I.extChartAt_transContinuousLinearEquiv_target] at h
    exact h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
/-- The original cores cover exactly the same manifold points. -/
theorem originalModelCore_cover (e : E ≃L[ℝ] F) {ι : Type*}
    (K : ι → CompactPreferredChartCore (I.transContinuousLinearEquiv e) M)
    (hc : ∀ x : M, ∃ i, x ∈
      (extChartAt (I.transContinuousLinearEquiv e) (K i).center).symm '' (K i).carrier) :
    ∀ x : M, ∃ i, x ∈ (extChartAt I (originalModelCore e (K i)).center).symm ''
      (originalModelCore e (K i)).carrier := by
  intro x
  obtain ⟨i, y, hy, rfl⟩ := hc x
  refine ⟨i, e.symm y, ⟨y, hy, rfl⟩, ?_⟩
  simp only [originalModelCore, I.coe_extChartAt_transContinuousLinearEquiv_symm,
    Function.comp_apply]

omit [T2Space M] [CompactSpace M] in
/-- Comparison in both directions uses only the selected finite order. -/
theorem modelObservation_norm_bounds (e : E ≃L[ℝ] F) {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore (I.transContinuousLinearEquiv e) M) (m : ℕ)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) m f)
    (hf' : ContMDiff (I.transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) m f) :
    ‖finiteChartJetObservation (fun i => originalModelCore e (K i)) m f hf‖ ≤
      (max 1 ‖e.toContinuousLinearMap‖) ^ m * ‖finiteChartJetObservation K m f hf'‖ ∧
    ‖finiteChartJetObservation K m f hf'‖ ≤
      (max 1 ‖e.symm.toContinuousLinearMap‖) ^ m *
        ‖finiteChartJetObservation (fun i => originalModelCore e (K i)) m f hf‖ := by
  constructor
  · let B := ‖finiteChartJetObservation K m f hf'‖
    have hB : 0 ≤ B := norm_nonneg _
    apply (norm_finiteChartJetObservation_le_iff
      (fun i => originalModelCore e (K i)) m f hf (mul_nonneg (by positivity) hB)).mpr
    intro i x hx k hk
    obtain ⟨y, hy, rfl⟩ := hx
    let u := f ∘ (extChartAt (I.transContinuousLinearEquiv e) (K i).center).symm
    have he : u ∘ e = f ∘ (extChartAt I (K i).center).symm := by
      funext z
      simp only [u, Function.comp_def, I.coe_extChartAt_transContinuousLinearEquiv_symm,
        e.symm_apply_apply]
    have hd := e.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ
      (mem_univ (e (e.symm y))) k
    simp only [preimage_univ, iteratedFDerivWithin_univ, he, e.apply_symm_apply] at hd
    change ‖iteratedFDeriv ℝ k (f ∘ (extChartAt I (K i).center).symm) (e.symm y)‖ ≤ _
    rw [hd]
    have hn := (iteratedFDeriv ℝ k u y).norm_compContinuousLinearMap_le
      (fun _ : Fin k => e.toContinuousLinearMap)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hn
    have hb : ‖iteratedFDeriv ℝ k u y‖ ≤ B :=
      norm_iteratedFDeriv_le_finiteChartJetObservation K m f hf' i y hy k hk
    have hp : ‖e.toContinuousLinearMap‖ ^ k ≤ (max 1 ‖e.toContinuousLinearMap‖) ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) k).trans
        (pow_le_pow_right₀ (le_max_left _ _) hk)
    exact hn.trans ((mul_le_mul hb hp (by positivity) hB).trans_eq (mul_comm _ _))
  · let B := ‖finiteChartJetObservation (fun i => originalModelCore e (K i)) m f hf‖
    have hB : 0 ≤ B := norm_nonneg _
    apply (norm_finiteChartJetObservation_le_iff K m f hf'
      (mul_nonneg (by positivity) hB)).mpr
    intro i y hy k hk
    let u := f ∘ (extChartAt I (K i).center).symm
    have he : u ∘ e.symm = f ∘
        (extChartAt (I.transContinuousLinearEquiv e) (K i).center).symm := by
      funext z
      simp only [u, Function.comp_def, I.coe_extChartAt_transContinuousLinearEquiv_symm]
    have hd := e.symm.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ
      (mem_univ (e.symm y)) k
    simp only [preimage_univ, iteratedFDerivWithin_univ, he] at hd
    rw [hd]
    have hn := (iteratedFDeriv ℝ k u (e.symm y)).norm_compContinuousLinearMap_le
      (fun _ : Fin k => e.symm.toContinuousLinearMap)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hn
    have hb : ‖iteratedFDeriv ℝ k u (e.symm y)‖ ≤ B :=
      norm_iteratedFDeriv_le_finiteChartJetObservation
        (fun j => originalModelCore e (K j)) m f hf i (e.symm y) ⟨y, hy, rfl⟩ k hk
    have hp : ‖e.symm.toContinuousLinearMap‖ ^ k ≤
        (max 1 ‖e.symm.toContinuousLinearMap‖) ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) k).trans
        (pow_le_pow_right₀ (le_max_left _ _) hk)
    exact hn.trans ((mul_le_mul hb hp (by positivity) hB).trans_eq (mul_comm _ _))

omit [CompactSpace M] in
/-- The original intrinsic norm and the changed-model actual observations
are uniformly equivalent before selecting any finite-regularity input. -/
theorem exists_intrinsicNorm_modelObservation_equivalence
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F) {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore (I.transContinuousLinearEquiv e) M)
    (hc : ∀ x : M, ∃ i, x ∈
      (extChartAt (I.transContinuousLinearEquiv e) (K i).center).symm '' (K i).carrier)
    (m : ℕ) :
    ∃ C > 0, ∀ f : M → ℝ, ∀ hf : ContMDiff I 𝓘(ℝ, ℝ) m f,
      ∀ hf' : ContMDiff (I.transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) m f,
      finiteCovariantNorm g m f hf ≤ C * ‖finiteChartJetObservation K m f hf'‖ ∧
      ‖finiteChartJetObservation K m f hf'‖ ≤ C * finiteCovariantNorm g m f hf := by
  obtain ⟨A, hA, ha⟩ := exists_finiteCovariantNorm_observation_equivalence g
    (fun i => originalModelCore e (K i)) (originalModelCore_cover e K hc) m
  let B := (max 1 ‖e.toContinuousLinearMap‖) ^ m
  let D := (max 1 ‖e.symm.toContinuousLinearMap‖) ^ m
  have hB : 0 < B := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  have hD : 0 < D := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  refine ⟨A * (B + D), mul_pos hA (add_pos hB hD), fun f hf hf' => ?_⟩
  obtain ⟨hb, hd⟩ := modelObservation_norm_bounds e K m f hf hf'
  obtain ⟨_, _, hn, ho⟩ := ha f hf
  constructor
  · calc
      _ ≤ A * ‖finiteChartJetObservation (fun i => originalModelCore e (K i)) m f hf‖ := hn
      _ ≤ A * (B * ‖finiteChartJetObservation K m f hf'‖) :=
        mul_le_mul_of_nonneg_left hb hA.le
      _ ≤ A * (B + D) * ‖finiteChartJetObservation K m f hf'‖ := by
        nlinarith [mul_nonneg hD.le (norm_nonneg (finiteChartJetObservation K m f hf'))]
  · calc
      _ ≤ D * ‖finiteChartJetObservation (fun i => originalModelCore e (K i)) m f hf‖ := hd
      _ ≤ D * (A * finiteCovariantNorm g m f hf) := mul_le_mul_of_nonneg_left ho hD.le
      _ ≤ A * (B + D) * finiteCovariantNorm g m f hf := by
        nlinarith [mul_nonneg hB.le (finiteCovariantNorm_nonneg g m f hf)]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
/-- The original finite input has the same regularity in the changed model. -/
theorem scalarContMDiff_modelChange (e : E ≃L[ℝ] F) (m : ℕ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) :
    ContMDiff (I.transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) m f :=
  (contMDiff_iff_of_identity_diffeomorph (e.toTransContinuousLinearEquiv I M)
    (fun _ => rfl) (by simp)).mp hf

/-- Actual observations in another model, as a linear map on original functions. -/
def modelObservationLM (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (m : ℕ) {ι : Type*}
    (K : ι → CompactPreferredChartCore (I.transContinuousLinearEquiv e) M) :
    IntrinsicScalarSpace g m →ₗ[ℝ] FiniteChartJetSpace K m where
  toFun f := finiteChartJetObservation K m f
    (scalarContMDiff_modelChange e m (IntrinsicScalarSpace.contMDiff g m f))
  map_add' f h := finiteChartJetObservation_add K m f h
    (scalarContMDiff_modelChange e m (IntrinsicScalarSpace.contMDiff g m f))
    (scalarContMDiff_modelChange e m (IntrinsicScalarSpace.contMDiff g m h))
  map_smul' c f := by
    change finiteChartJetObservation K m (fun x => c * f x) _ =
      c • finiteChartJetObservation K m f _
    exact finiteChartJetObservation_const_mul K m c f
      (scalarContMDiff_modelChange e m (IntrinsicScalarSpace.contMDiff g m f))

/-- Actual model-changed observations depend continuously on the original
intrinsic Cm input. This carries original compact input sets to compact images. -/
def modelObservationCLM (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (m : ℕ) {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore (I.transContinuousLinearEquiv e) M)
    (hc : ∀ x : M, ∃ i, x ∈
      (extChartAt (I.transContinuousLinearEquiv e) (K i).center).symm '' (K i).carrier) :
    IntrinsicScalarSpace g m →L[ℝ] FiniteChartJetSpace K m := by
  classical
  let C := Classical.choose (exists_intrinsicNorm_modelObservation_equivalence g e K hc m)
  have h := (Classical.choose_spec
    (exists_intrinsicNorm_modelObservation_equivalence g e K hc m)).2
  exact (modelObservationLM g e m K).mkContinuous C (fun f =>
    (h f (IntrinsicScalarSpace.contMDiff g m f)
      (scalarContMDiff_modelChange e m (IntrinsicScalarSpace.contMDiff g m f))).2)

/-- Evaluation retains exactly the original scalar function. -/
@[simp]
theorem modelObservationCLM_apply (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (m : ℕ) {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore (I.transContinuousLinearEquiv e) M)
    (hc : ∀ x : M, ∃ i, x ∈
      (extChartAt (I.transContinuousLinearEquiv e) (K i).center).symm '' (K i).carrier)
    (f : IntrinsicScalarSpace g m) :
    modelObservationCLM g e m K hc f = finiteChartJetObservation K m f
      (scalarContMDiff_modelChange e m (IntrinsicScalarSpace.contMDiff g m f)) := by
  unfold modelObservationCLM
  rfl

/-- The same original finite scalar norm is detected in the changed coordinates. -/
theorem modelObservationCLM_isUniformEmbedding (g : SmoothRiemannianMetric I M)
    (e : E ≃L[ℝ] F) (m : ℕ) {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore (I.transContinuousLinearEquiv e) M)
    (hc : ∀ x : M, ∃ i, x ∈
      (extChartAt (I.transContinuousLinearEquiv e) (K i).center).symm '' (K i).carrier) :
    IsUniformEmbedding (modelObservationCLM g e m K hc) := by
  obtain ⟨C, hC, h⟩ := exists_intrinsicNorm_modelObservation_equivalence g e K hc m
  apply (modelObservationCLM g e m K hc).isUniformEmbedding_of_bound (K := ⟨C, hC.le⟩)
  intro f
  change finiteCovariantNorm g m f (IntrinsicScalarSpace.contMDiff g m f) ≤
    C * ‖finiteChartJetObservation K m f
      (scalarContMDiff_modelChange e m (IntrinsicScalarSpace.contMDiff g m f))‖
  exact (h f (IntrinsicScalarSpace.contMDiff g m f)
    (scalarContMDiff_modelChange e m (IntrinsicScalarSpace.contMDiff g m f))).1

end FiniteCovariantComponents

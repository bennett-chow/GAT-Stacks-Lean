/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RiemannianChartJacobianImageLocal

/-! # Children (L1) and (L3) of the local Riemannian area formula (w3b-loc)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69 (`Thm_limit_from_selfsimilar`,
l.5581), proof second paragraph (l.5612–5613). The parent split is
`RiemannianChartJacobianImageLocal.lean` (`riemannianChartJacobianImageLocal_of_L1_L3`).

* (L1) `RiemannianChartLIntegralStatement` is **proved** (`riemannianChartLIntegral`): the
  set formula `chartVolume_image_eq` is redone for an arbitrary model `𝓘(ℝ, F)`
  (`chartVolume_image_eq_model`), and the lower integral of an arbitrary `f ≥ 0` is transported
  along the measurable embedding `x⁻¹|_{x B} : x B → M`.
* (L3) `RiemannianChartJacobianPointwiseStatement` is closed
  (`riemannianChartJacobianPointwise_of_children`) over two generic children:
  - (L3a) `RiemannianChartPullbackGramMatrixStatement`: `Φ̃ = y ∘ ψ ∘ x⁻¹` is differentiable at
    `x p` and `Aᵀ H' A = P`, with `A` the model-basis matrix of `DΦ̃`, `H'` the reindexed chart
    Gram matrix of `h` at `ψ p` and `P` the Gram matrix of `ψ^* h` in the chart frame of `x`
    (the `homothetyChartGram` computation with `ψ^* h` in place of `λ g₁`);
  - (L3b) `RiemannianChartJacobianChartIndependenceStatement`: `J(p) = √(det P / det G)` with
    `G = chartGramMatrix g a p` (chart and basis independence of the Gram-determinant ratio).
  The determinant step (L3a) ⇒ `|det A| √det H = √det P` is proved here
  (`riemannianChartPullbackGramDet_of_matrix`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff ENNReal Topology
universe uE uN uM v w

namespace RicciFlow.Bamler.Structure

/-! ## (L1) The chart formula for lower integrals -/

section ChartVolumeModel

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type w} [TopologicalSpace M] [ChartedSpace F M]

omit [FiniteDimensional ℝ F] in
/-- The chart of a manifold modelled on `𝓘(ℝ, F)` maps Borel subsets of its source to Borel
sets. -/
theorem measurableSet_extChartAt_image_model (α : M) {B : Set M} (hB : MeasurableSet[borel M] B)
    (hBs : B ⊆ (extChartAt 𝓘(ℝ, F) α).source) :
    MeasurableSet[borel F] (extChartAt 𝓘(ℝ, F) α '' B) := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  classical
  set φ := extChartAt 𝓘(ℝ, F) α with hφ
  let σ : F → M := φ.target.piecewise φ.symm fun _ => α
  have hT : IsOpen φ.target := isOpen_extChartAt_target α
  have hm : Measurable σ :=
    (continuousOn_extChartAt_symm α).measurable_piecewise continuousOn_const hT.measurableSet
  have he : φ '' B = φ.target ∩ σ ⁻¹' B := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      have ht := φ.map_source (hBs hp)
      refine ⟨ht, ?_⟩
      change σ (φ p) ∈ B
      simpa only [σ, piecewise_eq_of_mem _ _ _ ht, φ.left_inv (hBs hp)] using hp
    · rintro ⟨hz, hs⟩
      have hi : φ.symm z ∈ B := by
        simpa only [mem_preimage, σ, piecewise_eq_of_mem _ _ _ hz] using hs
      exact ⟨φ.symm z, hi, φ.right_inv hz⟩
  rw [he]
  exact hT.measurableSet.inter (hm hB)

variable [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **The chart formula for the Riemannian volume of a Borel set, model `𝓘(ℝ, F)`.** For a Borel
`B` inside the source of `x = extChartAt α`, `vol B = ∫_{x(B)} √det G(x⁻¹ z) d(modelHaar) z`
(the proof of `chartVolume_image_eq` for an arbitrary model space). -/
theorem chartVolume_image_eq_model (g : SmoothRiemannianMetric 𝓘(ℝ, F) M) (α : M) (B : Set M)
    (hBs : B ⊆ (extChartAt 𝓘(ℝ, F) α).source) (hB : MeasurableSet[borel M] B) :
    riemannianVolumeMeasure 𝓘(ℝ, F) M g B =
      ∫⁻ z in extChartAt 𝓘(ℝ, F) α '' B,
        ENNReal.ofReal (chartDensity g α ((extChartAt 𝓘(ℝ, F) α).symm z))
          ∂(modelHaar (E := F)) := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  classical
  set φ := extChartAt 𝓘(ℝ, F) α with hφ
  have hW : IsOpen φ.source := isOpen_extChartAt_source α
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace F M
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact F M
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
  have h1 : riemannianVolumeMeasure 𝓘(ℝ, F) M g B = chartLocalMeasure g α B := by
    rw [hBK, hmono.measure_iUnion, hmono.measure_iUnion]
    refine iSup_congr fun j => ?_
    rw [← Measure.restrict_apply hB, ← Measure.restrict_apply hB,
      riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g α (hKc j)
        (by rw [← extChartAt_source 𝓘(ℝ, F)]; exact hKs j)]
  have hφB : MeasurableSet (φ '' B) := measurableSet_extChartAt_image_model α hB hBs
  have hφBt : φ '' B ⊆ φ.target := image_subset_iff.2 fun p hp => φ.map_source (hBs hp)
  have hT : IsOpen φ.target := isOpen_extChartAt_target α
  rw [h1]
  calc chartLocalMeasure g α B
      = ∫⁻ y in φ.target, ENNReal.ofReal (chartDensity g α (φ.symm y)) *
          B.indicator (1 : M → ℝ≥0∞) (φ.symm y) ∂(modelHaar (E := F)) := by
        rw [← lintegral_indicator_one hB, chartLocalMeasure_lintegral g α
          (Measurable.indicator (f := (1 : M → ℝ≥0∞)) measurable_one hB)]
    _ = ∫⁻ y in φ.target, (φ '' B).indicator
          (fun y => ENNReal.ofReal (chartDensity g α (φ.symm y))) y ∂(modelHaar (E := F)) := by
        refine setLIntegral_congr_fun hT.measurableSet fun y hy => ?_
        by_cases hyB : φ.symm y ∈ B
        · have hyimg : y ∈ φ '' B := ⟨φ.symm y, hyB, φ.right_inv hy⟩
          rw [indicator_of_mem hyB, indicator_of_mem hyimg, Pi.one_apply, mul_one]
        · have hyimg : y ∉ φ '' B := by
            rintro ⟨p, hp, rfl⟩
            exact hyB (by rwa [φ.left_inv (hBs hp)])
          rw [indicator_of_notMem hyB, indicator_of_notMem hyimg, mul_zero]
    _ = ∫⁻ z in φ '' B, ENNReal.ofReal (chartDensity g α (φ.symm z)) ∂(modelHaar (E := F)) := by
        rw [lintegral_indicator hφB, Measure.restrict_restrict hφB, inter_eq_left.2 hφBt]

end ChartVolumeModel

/-- **(L1) is proved.** `vol_g|_B` is the push-forward of `(√det G ∘ x⁻¹) · modelHaar|_{x B}`
(restricted to the subtype `x B`) under the measurable embedding `x⁻¹|_{x B}`; such a push-forward
transports lower integrals of arbitrary functions (`MeasurableEmbedding.lintegral_map`). -/
theorem riemannianChartLIntegral : RiemannianChartLIntegralStatement.{v, w} := by
  intro F _ _ _ M _ _ _ _ _ g α B hBs hB f
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  set x := extChartAt 𝓘(ℝ, F) α with hx
  set T := x '' B with hTdef
  have hTm : MeasurableSet T := measurableSet_extChartAt_image_model α hB hBs
  have hTt : T ⊆ x.target := image_subset_iff.2 fun p hp => x.map_source (hBs hp)
  set D : F → ℝ≥0∞ := fun z => ENNReal.ofReal (chartDensity g α (x.symm z)) with hD
  have hDm : AEMeasurable D ((modelHaar (E := F)).restrict T) := by
    have hc : ContinuousOn (fun z => chartDensity g α (x.symm z)) x.target :=
      (chartDensityOnE_contDiffOn (I := 𝓘(ℝ, F)) g α).continuousOn
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((hc.aemeasurable (isOpen_extChartAt_target α).measurableSet).mono_measure
        (Measure.restrict_mono hTt le_rfl))
  set ν : Measure F := (modelHaar (E := F)).withDensity D with hν
  set σ : T → M := fun z => x.symm z with hσdef
  have hσ : MeasurableEmbedding σ := by
    refine ⟨fun a b hab => Subtype.ext (x.symm.injOn (hTt a.2) (hTt b.2) hab), ?_, ?_⟩
    · exact ((continuousOn_extChartAt_symm α).mono hTt).domRestrict.measurable
    · intro s hs
      have hs' : MeasurableSet (((↑) : T → F) '' s) := hTm.subtype_image hs
      have himg : σ '' s = x.symm '' (((↑) : T → F) '' s) := by
        rw [image_image]
      rw [himg]
      exact measurableSet_extChartAt_symm_image_model α hs'
        ((Subtype.coe_image_subset T s).trans hTt)
  have hmeas : (riemannianVolumeMeasure 𝓘(ℝ, F) M g).restrict B =
      Measure.map σ (Measure.comap ((↑) : T → F) ν) := by
    ext S hS
    have hset : ((↑) : T → F) '' (σ ⁻¹' S) = x '' (S ∩ B) := by
      ext z
      constructor
      · rintro ⟨⟨z, p, hp, rfl⟩, hz, rfl⟩
        refine ⟨p, ⟨?_, hp⟩, rfl⟩
        have h' : x.symm (x p) ∈ S := hz
        rwa [x.left_inv (hBs hp)] at h'
      · rintro ⟨p, ⟨hpS, hp⟩, rfl⟩
        refine ⟨⟨x p, p, hp, rfl⟩, ?_, rfl⟩
        change x.symm (x p) ∈ S
        rwa [x.left_inv (hBs hp)]
    have hSB : MeasurableSet (S ∩ B) := hS.inter hB
    rw [Measure.restrict_apply hS, hσ.map_apply, comap_subtype_coe_apply hTm, hset,
      withDensity_apply' _ _, chartVolume_image_eq_model g α (S ∩ B)
        (inter_subset_right.trans hBs) hSB]
  calc ∫⁻ p in B, f p ∂(riemannianVolumeMeasure 𝓘(ℝ, F) M g)
      = ∫⁻ p, f p ∂(Measure.map σ (Measure.comap ((↑) : T → F) ν)) := by rw [hmeas]
    _ = ∫⁻ z : T, f (x.symm z) ∂(Measure.comap ((↑) : T → F) ν) := hσ.lintegral_map f
    _ = ∫⁻ z in T, f (x.symm z) ∂ν := lintegral_subtype_comap hTm fun z => f (x.symm z)
    _ = ∫⁻ z in T, D z * f (x.symm z) ∂(modelHaar (E := F)) :=
        setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _ hDm _ hTm
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)

/-! ## (L3) The pointwise Jacobian identity, split -/

section Pointwise

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Gram matrix of `ψ^* h` at `p` in the chart frame `chartBasisVecFiber a · p` of `a`. -/
def chartPullbackGramMatrix {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : N → M) (a p : N) :
    Matrix (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) ℝ :=
  Matrix.of fun i j => h.inner (ψ p)
    (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ p (chartBasisVecFiber (I := 𝓡 d) a i p))
    (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ p (chartBasisVecFiber (I := 𝓡 d) a j p))

variable (E) in
/-- **(L3a) The Gram matrix of `ψ^* h` in charts.** For `x = extChartAt a`, `y = extChartAt b`,
`p` in the source of `x`, `ψ p` in the source of `y` and `ψ` differentiable at `p`:
`Φ̃ = y ∘ ψ ∘ x⁻¹` is differentiable at `x p` and `Aᵀ H' A = P`, where `A` is the matrix of
`DΦ̃(x p)` in the model bases (`chartModelBasis E` reindexed, as in `modelJacDet`), `H'` the
reindexed `chartGramMatrix h b (ψ p)` and `P = chartPullbackGramMatrix h ψ a p`.

*Why true.* `chartBasisVecFiber a j p = D(x⁻¹)(x p) eⱼ`
(`chartBasisVecFiber_eq_mfderiv_extChartAt_symm`) and the chain rule
`D(ψ ∘ x⁻¹) = D(y⁻¹) ∘ DΦ̃` give
`Dψ(chartBasisVecFiber a j p) = ∑ₖ A k j · chartBasisVecFiber b k' (ψ p)` (`k' = finCongr k`);
expand `h` bilinearly. This is
`homothetyChartGram` (`RiemannianVolumeHomothetyImageProof.lean`) with `ψ^* h` for `λ g₁` and
target model `𝓘(ℝ, E)`.
*Size:* 100–130 lines. -/
def RiemannianChartPullbackGramMatrixStatement : Prop :=
  ∀ (d : ℕ) (N : Type uN) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] (M : Type uM) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : N → M)
    (hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E) (a p : N) (b : M),
    p ∈ (extChartAt (𝓡 d) a).source → ψ p ∈ (extChartAt 𝓘(ℝ, E) b).source →
    MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) ψ p →
      DifferentiableAt ℝ (extChartAt 𝓘(ℝ, E) b ∘ ψ ∘ (extChartAt (𝓡 d) a).symm)
          (extChartAt (𝓡 d) a p) ∧
        (LinearMap.toMatrix (chartModelBasis (EuclideanSpace ℝ (Fin d)))
            ((chartModelBasis E).reindex (finCongr hd.symm))
            (fderiv ℝ (extChartAt 𝓘(ℝ, E) b ∘ ψ ∘ (extChartAt (𝓡 d) a).symm)
              (extChartAt (𝓡 d) a p) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E)).transpose *
          (chartGramMatrix h b (ψ p)).reindex (finCongr hd.symm) (finCongr hd.symm) *
          LinearMap.toMatrix (chartModelBasis (EuclideanSpace ℝ (Fin d)))
            ((chartModelBasis E).reindex (finCongr hd.symm))
            (fderiv ℝ (extChartAt 𝓘(ℝ, E) b ∘ ψ ∘ (extChartAt (𝓡 d) a).symm)
              (extChartAt (𝓡 d) a p) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E) =
          chartPullbackGramMatrix (d := d) h ψ a p

variable (E) in
/-- **(L3b) Chart independence of the Jacobian.** For `p` in the source of `extChartAt a` and
`ψ` differentiable at `p`: `riemannianChartJacobian g h ψ p = √(det P / det G)` with
`P = chartPullbackGramMatrix h ψ a p` and `G = chartGramMatrix g a p`.

*Why true.* `riemannianChartJacobian` reads both Gram matrices in the basis
`vᵢ = D(c⁻¹)(c p) eᵢ` of `T_p N`, `c = chartAt p` (for `ψ^* h` via the chain rule
`D(ψ ∘ c⁻¹) = Dψ ∘ D(c⁻¹)`, `ψ` differentiable at `p = c⁻¹ (c p)`); the chart frame
`wᵢ = chartBasisVecFiber a i p` is another basis, `v = w Q` with `Q` invertible, so both Gram
matrices change by `Qᵀ (·) Q` and the determinant ratio is unchanged (`det Q² ≠ 0`).
*Size:* 80–120 lines (shared with (w3a), J669's `chartGramRatio_chart_eq`). -/
def RiemannianChartJacobianChartIndependenceStatement : Prop :=
  ∀ (d : ℕ) (N : Type uN) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] (M : Type uM) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric (𝓡 d) N)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : N → M) (a p : N),
    p ∈ (extChartAt (𝓡 d) a).source → MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) ψ p →
      riemannianChartJacobian g h ψ p =
        ENNReal.ofReal (Real.sqrt
          ((chartPullbackGramMatrix (d := d) h ψ a p).det / (chartGramMatrix g a p).det))

variable (E) in
/-- **(L3) from (L3a) and (L3b).** `Aᵀ H' A = P` gives `|det A| √det H = √det P`
(`abs_det_mul_sqrt_det_of_transpose_mul_mul_sq` with `s = 1`), and
`√det G · √(det P / det G) = √det P` since `det G > 0`. -/
theorem riemannianChartJacobianPointwise_of_children
    (hL3a : RiemannianChartPullbackGramMatrixStatement.{uE, uN, uM} E)
    (hL3b : RiemannianChartJacobianChartIndependenceStatement.{uE, uN, uM} E) :
    RiemannianChartJacobianPointwiseStatement.{uE, uN, uM} E := by
  intro d N _ _ _ M _ _ _ g h ψ hd a p b hp hψp hψd
  obtain ⟨hdiff, hA⟩ := hL3a d N M h ψ hd a p b hp hψp hψd
  refine ⟨hdiff, ?_⟩
  have hsq := RicciFlow.Analysis.Manifold.abs_det_mul_sqrt_det_of_transpose_mul_mul_sq
    zero_le_one _ _ _ (hA.trans (by simp : chartPullbackGramMatrix (d := d) h ψ a p =
      (1 : ℝ) ^ 2 • chartPullbackGramMatrix (d := d) h ψ a p))
  rw [one_pow, one_mul, Matrix.det_reindex_self] at hsq
  have hbase :
      p ∈ (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) a).baseSet := by
    have h' := extChartAt_symm_mem_trivializationAt_baseSet (I := 𝓡 d) a
      ((extChartAt (𝓡 d) a).map_source hp)
    rwa [(extChartAt (𝓡 d) a).left_inv hp] at h'
  have hG : 0 < (chartGramMatrix g a p).det := chartGramMatrix_det_pos g a hbase
  have hreal : |modelJacDet hd
        (fderiv ℝ (extChartAt 𝓘(ℝ, E) b ∘ ψ ∘ (extChartAt (𝓡 d) a).symm)
          (extChartAt (𝓡 d) a p))| * chartDensity h b (ψ p) =
      chartDensity g a p * Real.sqrt
        ((chartPullbackGramMatrix (d := d) h ψ a p).det / (chartGramMatrix g a p).det) := by
    refine hsq.trans ?_
    change _ = Real.sqrt (chartGramMatrix g a p).det * _
    rw [← Real.sqrt_mul hG.le]
    congr 1
    field_simp
  rw [hL3b d N M g h ψ a p hp hψd, ← ENNReal.ofReal_mul (abs_nonneg _), hreal]
  exact ENNReal.ofReal_mul (Real.sqrt_nonneg _)

/-- **(L3) closed over (L3a), (L3b)**, and **(w3b-loc) closed over (L3a), (L3b)** with (L1)
proved (`riemannianChartLIntegral`) and (L2) proved (`modelAreaFormula`). -/
theorem riemannianChartJacobianImageLocal_of_L3a_L3b
    (hL3a : RiemannianChartPullbackGramMatrixStatement.{uE, uN, uM} E)
    (hL3b : RiemannianChartJacobianChartIndependenceStatement.{uE, uN, uM} E) :
    RiemannianChartJacobianImageLocalStatement.{uE, uN, uM} E :=
  riemannianChartJacobianImageLocal_of_L1_L3 E riemannianChartLIntegral.{0, uN}
    riemannianChartLIntegral.{uE, uM} (riemannianChartJacobianPointwise_of_children E hL3a hL3b)

end Pointwise

end RicciFlow.Bamler.Structure

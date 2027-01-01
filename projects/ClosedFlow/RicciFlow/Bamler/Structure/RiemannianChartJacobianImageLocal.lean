/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569ChartSliceJacobianMapProof
import RicciFlow.Analysis.Manifold.RiemannianVolumeHomothetyImageProof

/-! # The local Riemannian area formula (w3b-loc), split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69 (`Thm_limit_from_selfsimilar`,
l.5581), proof second paragraph (l.5612–5613): the change of variables for the chart slice maps.

`RiemannianChartJacobianImageLocalStatement` (`Thm1569ChartSliceJacobianMapProof.lean`, frozen) is
closed here (`riemannianChartJacobianImageLocal_of_children`) over three generic children:

* (L1) `RiemannianChartLIntegralStatement`: the chart formula
  `∫_B f dvol_g = ∫_{x B} (√det G ∘ x⁻¹) (f ∘ x⁻¹) d(modelHaar)` for Borel `B` in the source of
  `x = extChartAt α` and any `f ≥ 0`, for a manifold modelled on `𝓘(ℝ, F)` (used on both `N` and
  `M`; the set version is `chartVolume_image_eq`, `RiemannianVolumeHomothetyImageProof.lean`);
* (L2) `ModelAreaFormulaStatement`: Mathlib's change of variables for an injective differentiable
  map `Φ̃ : ℝ^d → E` (`finrank E = d`), with both sides against `modelHaar` and the Jacobian
  determinant `modelJacDet` taken in the chart model bases;
* (L3) `RiemannianChartJacobianPointwiseStatement`: for `Φ̃ = y ∘ ψ ∘ x⁻¹`,
  `|det DΦ̃(x p)| · √det H(ψ p) = √det G(p) · J(p)`, `J = riemannianChartJacobian g h ψ`.

Proved here: (L2) (`modelAreaFormula`) and the glue (the chart neighbourhood
`W = U ∩ x.source ∩ ψ⁻¹ y.source`, Borel measurability of `ψ B` through `y⁻¹`, and the four-step
computation); `riemannianChartJacobianImageLocal_of_L1_L3` closes (w3b-loc) over (L1) and (L3).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff ENNReal Topology
universe uE uN uM v w

namespace RicciFlow.Bamler.Structure

/-! ## Definitions and generic helpers -/

/-- The Jacobian determinant of a linear map `L : F₁ → F₂` between spaces of equal dimension,
read in the chart model bases (`chartModelBasis F₂` reindexed along `finrank F₁ = finrank F₂`). -/
def modelJacDet {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    (hF : Module.finrank ℝ F₁ = Module.finrank ℝ F₂) (L : F₁ →L[ℝ] F₂) : ℝ :=
  (LinearMap.toMatrix (chartModelBasis F₁) ((chartModelBasis F₂).reindex (finCongr hF.symm))
    (L : F₁ →ₗ[ℝ] F₂)).det

/-- The inverse chart of a manifold modelled on `𝓘(ℝ, F)` maps Borel subsets of the chart target
to Borel sets. -/
theorem measurableSet_extChartAt_symm_image_model {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M] [ChartedSpace F M] (b : M) {T : Set F}
    (hT : MeasurableSet[borel F] T) (hTt : T ⊆ (extChartAt 𝓘(ℝ, F) b).target) :
    MeasurableSet[borel M] ((extChartAt 𝓘(ℝ, F) b).symm '' T) := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  classical
  have hS : IsOpen (extChartAt 𝓘(ℝ, F) b).source := isOpen_extChartAt_source b
  have hpw : Measurable ((extChartAt 𝓘(ℝ, F) b).source.piecewise (extChartAt 𝓘(ℝ, F) b)
      fun _ => extChartAt 𝓘(ℝ, F) b b) :=
    ContinuousOn.measurable_piecewise (continuousOn_extChartAt b) continuousOn_const
      hS.measurableSet
  rw [(extChartAt 𝓘(ℝ, F) b).symm_image_eq_source_inter_preimage hTt]
  convert hS.measurableSet.inter (hpw hT) using 1
  ext p
  constructor <;> rintro ⟨hp, h⟩ <;> refine ⟨hp, ?_⟩
  · rw [mem_preimage, Set.piecewise_eq_of_mem _ _ _ hp]
    exact h
  · rw [mem_preimage, Set.piecewise_eq_of_mem _ _ _ hp] at h
    exact h

/-! ## Children -/

/-- **(L1) The chart formula for lower integrals.** For a manifold `M` modelled on `𝓘(ℝ, F)`, a
Borel `B` inside the source of `x = extChartAt α` and any `f : M → ℝ≥0∞`:
`∫_B f dvol_g = ∫_{x B} √det G(x⁻¹ z) · f(x⁻¹ z) d(modelHaar) z`.

*Why true.* `chartVolume_image_eq` (`RiemannianVolumeHomothetyImageProof.lean`, whose proof uses
only model-generic lemmas: `riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict`,
`chartLocalMeasure_lintegral`) gives `vol_g|_B = map x⁻¹ ((ρ ∘ x⁻¹) · modelHaar|_{x B})` on Borel
sets, `ρ = chartDensity g α` continuous on the target; `x⁻¹` is a Borel isomorphism
`x B → B`, so the lower integral transports for every `f` (`MeasurableEmbedding.lintegral_map`,
`lintegral_withDensity_eq_lintegral_mul_non_measurable`).
*Size:* 60–90 lines. -/
def RiemannianChartLIntegralStatement : Prop :=
  ∀ (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (M : Type w)
    [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, F) M) (α : M) (B : Set M),
    B ⊆ (extChartAt 𝓘(ℝ, F) α).source → MeasurableSet[borel M] B → ∀ f : M → ℝ≥0∞,
      ∫⁻ p in B, f p ∂(riemannianVolumeMeasure 𝓘(ℝ, F) M g) =
        ∫⁻ z in extChartAt 𝓘(ℝ, F) α '' B,
          ENNReal.ofReal (chartDensity g α ((extChartAt 𝓘(ℝ, F) α).symm z)) *
            f ((extChartAt 𝓘(ℝ, F) α).symm z) ∂(modelHaar (E := F))

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(L2) The Euclidean area formula between `ℝ^d` and `E`.** For `finrank E = d`, a Borel
`S ⊆ ℝ^d` and `Φ̃ : ℝ^d → E` injective on `S` with derivative `Φ̃'` within `S`: `Φ̃ S` is Borel and
`∫_{Φ̃ S} f d(modelHaar_E) = ∫_S |modelJacDet Φ̃'| · f ∘ Φ̃ d(modelHaar_{ℝ^d})` for every `f ≥ 0`.

*Why true.* Let `Λ : E ≃L ℝ^d` send `chartModelBasis E` (reindexed) to `chartModelBasis ℝ^d`;
then `Λ_* modelHaar_E = modelHaar_{ℝ^d}` (`Basis.map_addHaar`, `Basis.addHaar_reindex`), and
`det (Λ ∘ Φ̃') = modelJacDet Φ̃'` (`LinearMap.toMatrix` of `Λ ∘ L` in `chartModelBasis ℝ^d`). Apply
Mathlib's `lintegral_image_eq_lintegral_abs_det_fderiv_mul` and
`measurable_image_of_fderivWithin` to `Λ ∘ Φ̃ : ℝ^d → ℝ^d`.
*Size:* 50–80 lines. -/
def ModelAreaFormulaStatement : Prop :=
  ∀ (d : ℕ) (hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E)
    (S : Set (EuclideanSpace ℝ (Fin d))) (Φ : EuclideanSpace ℝ (Fin d) → E)
    (Φ' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] E),
    MeasurableSet[borel _] S → (∀ z ∈ S, HasFDerivWithinAt Φ (Φ' z) S z) → InjOn Φ S →
      MeasurableSet[borel E] (Φ '' S) ∧ ∀ f : E → ℝ≥0∞,
        ∫⁻ q in Φ '' S, f q ∂(modelHaar (E := E)) =
          ∫⁻ z in S, ENNReal.ofReal |modelJacDet hd (Φ' z)| * f (Φ z)
            ∂(modelHaar (E := EuclideanSpace ℝ (Fin d)))

variable (E) in
/-- **(L2) is proved**: transport to `ℝ^d` by the linear equivalence `Λ` sending the reindexed
`chartModelBasis E` to `chartModelBasis ℝ^d` (so `Λ_* modelHaar_E = modelHaar_{ℝ^d}`), then
Mathlib's `lintegral_image_eq_lintegral_abs_det_fderiv_mul` for `Λ ∘ Φ̃`. -/
theorem modelAreaFormula : ModelAreaFormulaStatement.{uE} E := by
  intro d hd S Φ Φ' hS hΦ' hinj
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := borel _
  have : BorelSpace (EuclideanSpace ℝ (Fin d)) := ⟨rfl⟩
  set b₁ := chartModelBasis (EuclideanSpace ℝ (Fin d)) with hb₁
  set b₂ := (chartModelBasis E).reindex (finCongr hd.symm) with hb₂
  let Λ : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (b₂.equiv b₁ (Equiv.refl _)).toContinuousLinearEquiv
  have hΛ : ∀ k, Λ (b₂ k) = b₁ k := fun k => by
    simp [Λ, Module.Basis.equiv_apply]
  have hHaar : Measure.map Λ (modelHaar (E := E)) =
      modelHaar (E := EuclideanSpace ℝ (Fin d)) := by
    have hb : b₂.map Λ.toLinearEquiv = b₁ :=
      Module.Basis.eq_of_apply_eq fun k => by rw [Module.Basis.map_apply]; exact hΛ k
    rw [modelHaar, modelHaar, ← Module.Basis.addHaar_reindex (chartModelBasis E) (finCongr hd.symm),
      ← hb₂, Module.Basis.map_addHaar, hb]
  have hmp : MeasurePreserving Λ (modelHaar (E := E))
      (modelHaar (E := EuclideanSpace ℝ (Fin d))) := ⟨Λ.continuous.measurable, hHaar⟩
  have hemb : MeasurableEmbedding Λ := Λ.toHomeomorph.measurableEmbedding
  set G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := Λ ∘ Φ with hG
  have hG' : ∀ z ∈ S, HasFDerivWithinAt G ((Λ : E →L[ℝ] EuclideanSpace ℝ (Fin d)).comp (Φ' z))
      S z := fun z hz => (Λ : E →L[ℝ] EuclideanSpace ℝ (Fin d)).hasFDerivAt.comp_hasFDerivWithinAt
        z (hΦ' z hz)
  have hGinj : InjOn G S := Λ.injective.comp_injOn hinj
  have hGm : MeasurableSet (G '' S) := measurable_image_of_fderivWithin hS hG' hGinj
  have hpre : Λ ⁻¹' (G '' S) = Φ '' S := by
    rw [hG, image_comp, Λ.injective.preimage_image]
  have hdet : ∀ z, ((Λ : E →L[ℝ] EuclideanSpace ℝ (Fin d)).comp (Φ' z)).det =
      modelJacDet hd (Φ' z) := fun z => by
    have h1 : LinearMap.toMatrix b₂ b₁ (Λ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 1 := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      change b₁.repr (Λ (b₂ j)) i = _
      rw [hΛ j, Module.Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
      simp only [eq_comm]
    rw [modelJacDet, ← hb₂, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b₁]
    change (LinearMap.toMatrix b₁ b₁ ((Λ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ∘ₗ
      (Φ' z : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E))).det = _
    rw [LinearMap.toMatrix_comp b₁ b₂ b₁, h1, one_mul]
  refine ⟨?_, fun f => ?_⟩
  · rw [← hpre]
    exact Λ.continuous.measurable hGm
  calc ∫⁻ q in Φ '' S, f q ∂(modelHaar (E := E))
      = ∫⁻ q in Λ ⁻¹' (G '' S), (f ∘ Λ.symm) (Λ q) ∂(modelHaar (E := E)) := by
        rw [hpre]
        simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    _ = ∫⁻ w in G '' S, (f ∘ Λ.symm) w ∂(modelHaar (E := EuclideanSpace ℝ (Fin d))) :=
        hmp.setLIntegral_comp_preimage_emb hemb _ _
    _ = ∫⁻ z in S, ENNReal.ofReal |((Λ : E →L[ℝ] EuclideanSpace ℝ (Fin d)).comp (Φ' z)).det| *
          (f ∘ Λ.symm) (G z) ∂(modelHaar (E := EuclideanSpace ℝ (Fin d))) :=
        lintegral_image_eq_lintegral_abs_det_fderiv_mul _ hS hG' hGinj _
    _ = ∫⁻ z in S, ENNReal.ofReal |modelJacDet hd (Φ' z)| * f (Φ z)
          ∂(modelHaar (E := EuclideanSpace ℝ (Fin d))) := by
        simp only [hdet, hG, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]

variable (E) in
/-- **(L3) The pointwise Jacobian identity in charts.** For `x = extChartAt a` on `N`,
`y = extChartAt b` on `M`, `p` in the source of `x` with `ψ p` in the source of `y` and `ψ`
differentiable at `p`: `Φ̃ = y ∘ ψ ∘ x⁻¹` is differentiable at `x p` and
`|modelJacDet DΦ̃(x p)| · √det H(ψ p) = √det G(p) · J(p)`, `J = riemannianChartJacobian g h ψ`.

*Why true.* The ratio `det Gram(ψ^* h) / det Gram(g)` at `p` is the same in every chart around
`p` and every basis (both Gram matrices change by `Pᵀ (·) P`). In `x` with `chartModelBasis`,
`Gram(g) = chartGramMatrix g a p` and, by the chain rule
`D(ψ ∘ x⁻¹) = D(y⁻¹) ∘ DΦ̃` (as in `homothetyChartGram`),
`Gram(ψ^* h) = Aᵀ H A` with `A` the matrix of `DΦ̃` and `H` the reindexed
`chartGramMatrix h b (ψ p)`; so `J² det G = det A² det H` and `det G > 0`.
*Size:* 120–180 lines; next split: (L3a) the identity with `J` read in `x` and `chartModelBasis`
(the `homothetyChartGram` computation, `ψ^* h` for `λ g₁`), (L3b) chart/basis independence of the
Gram-determinant ratio. -/
def RiemannianChartJacobianPointwiseStatement : Prop :=
  ∀ (d : ℕ) (N : Type uN) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] (M : Type uM) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric (𝓡 d) N)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : N → M)
    (hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E) (a p : N) (b : M),
    p ∈ (extChartAt (𝓡 d) a).source → ψ p ∈ (extChartAt 𝓘(ℝ, E) b).source →
    MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) ψ p →
      DifferentiableAt ℝ (extChartAt 𝓘(ℝ, E) b ∘ ψ ∘ (extChartAt (𝓡 d) a).symm)
          (extChartAt (𝓡 d) a p) ∧
        ENNReal.ofReal |modelJacDet hd
            (fderiv ℝ (extChartAt 𝓘(ℝ, E) b ∘ ψ ∘ (extChartAt (𝓡 d) a).symm)
              (extChartAt (𝓡 d) a p))| * ENNReal.ofReal (chartDensity h b (ψ p)) =
          ENNReal.ofReal (chartDensity g a p) * riemannianChartJacobian g h ψ p

/-! ## The glue -/

variable (E) in
/-- **(w3b-loc) from (L1)–(L3).** -/
theorem riemannianChartJacobianImageLocal_of_children
    (hL1N : RiemannianChartLIntegralStatement.{0, uN})
    (hL1M : RiemannianChartLIntegralStatement.{uE, uM})
    (hL2 : ModelAreaFormulaStatement.{uE} E)
    (hL3 : RiemannianChartJacobianPointwiseStatement.{uE, uN, uM} E) :
    RiemannianChartJacobianImageLocalStatement.{uE, uN, uM} E := by
  intro d N _ _ _ _ _ M _ _ _ _ _ g h U ψ hdim hU hsm hinj a ha
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hdim]
  set x := extChartAt (𝓡 d) a with hx
  set y := extChartAt 𝓘(ℝ, E) (ψ a) with hy
  set Φ : EuclideanSpace ℝ (Fin d) → E := y ∘ ψ ∘ x.symm with hΦ
  have hcont : ContinuousOn ψ U := hsm.continuousOn
  have hdiff : ∀ p ∈ U, MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) ψ p := fun p hp =>
    (hsm.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  refine ⟨(U ∩ x.source) ∩ ψ ⁻¹' y.source,
    (hcont.mono inter_subset_left).isOpen_inter_preimage
      (hU.inter (isOpen_extChartAt_source a)) (isOpen_extChartAt_source (ψ a)),
    ⟨⟨ha, mem_extChartAt_source a⟩, mem_extChartAt_source (ψ a)⟩, fun p hp => hp.1.1, ?_⟩
  intro B hBV hB
  have hBx : B ⊆ x.source := fun p hp => (hBV hp).1.2
  have hψB : ψ '' B ⊆ y.source := image_subset_iff.2 fun p hp => (hBV hp).2
  have hjac := fun p (hp : p ∈ B) =>
    hL3 d N M g h ψ hd a p (ψ a) (hBx hp) (hBV hp).2 (hdiff p (hBV hp).1.1)
  have hSm : MeasurableSet[borel _] (x '' B) :=
    RicciFlow.Analysis.Manifold.measurableSet_extChartAt_image
      (E := EuclideanSpace ℝ (Fin d)) (M := N) a B hB hBx
  have hΦ' : ∀ z ∈ x '' B, HasFDerivWithinAt Φ (fderiv ℝ Φ z) (x '' B) z := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hjac p hp).1.hasFDerivAt.hasFDerivWithinAt
  have hΦx : ∀ p ∈ B, Φ (x p) = y (ψ p) := fun p hp => by
    change y (ψ (x.symm (x p))) = y (ψ p)
    rw [x.left_inv (hBx hp)]
  have hΦinj : InjOn Φ (x '' B) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    rw [hΦx p hp, hΦx q hq] at hpq
    rw [hinj (hBV hp).1.1 (hBV hq).1.1 (y.injOn (hBV hp).2 (hBV hq).2 hpq)]
  have hΦS : Φ '' (x '' B) = y '' (ψ '' B) := by
    rw [image_image, image_image]
    exact image_congr hΦx
  obtain ⟨hΦSm, hcv⟩ := hL2 d hd (x '' B) Φ (fun z => fderiv ℝ Φ z) hSm hΦ' hΦinj
  have hψBm : MeasurableSet[borel M] (ψ '' B) := by
    have h1 := measurableSet_extChartAt_symm_image_model (ψ a) hΦSm (by
      rw [hΦS]
      exact image_subset_iff.2 fun q hq => y.map_source (hψB hq))
    rwa [hΦS, y.symm_image_image_of_subset_source hψB] at h1
  refine ⟨hψBm, ?_⟩
  calc riemannianVolumeMeasure 𝓘(ℝ, E) M h (ψ '' B)
      = ∫⁻ q in ψ '' B, 1 ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M h) := (setLIntegral_one _).symm
    _ = ∫⁻ w in Φ '' (x '' B), ENNReal.ofReal (chartDensity h (ψ a) (y.symm w)) * 1
          ∂(modelHaar (E := E)) := by
        rw [hL1M E M h (ψ a) (ψ '' B) hψB hψBm fun _ => 1, hΦS]
    _ = ∫⁻ z in x '' B, ENNReal.ofReal |modelJacDet hd (fderiv ℝ Φ z)| *
          (ENNReal.ofReal (chartDensity h (ψ a) (y.symm (Φ z))) * 1)
          ∂(modelHaar (E := EuclideanSpace ℝ (Fin d))) :=
        hcv fun w => ENNReal.ofReal (chartDensity h (ψ a) (y.symm w)) * 1
    _ = ∫⁻ z in x '' B, ENNReal.ofReal (chartDensity g a (x.symm z)) *
          riemannianChartJacobian g h ψ (x.symm z)
          ∂(modelHaar (E := EuclideanSpace ℝ (Fin d))) := by
        refine setLIntegral_congr_fun hSm ?_
        rintro _ ⟨p, hp, rfl⟩
        dsimp only
        rw [mul_one, hΦx p hp, y.left_inv (hψB ⟨p, hp, rfl⟩), x.left_inv (hBx hp)]
        exact (hjac p hp).2
    _ = ∫⁻ p in B, riemannianChartJacobian g h ψ p ∂(riemannianVolumeMeasure (𝓡 d) N g) :=
        (hL1N (EuclideanSpace ℝ (Fin d)) N g a B hBx hB _).symm

variable (E) in
/-- **(w3b-loc) from (L1) and (L3)**, (L2) being `modelAreaFormula`. -/
theorem riemannianChartJacobianImageLocal_of_L1_L3
    (hL1N : RiemannianChartLIntegralStatement.{0, uN})
    (hL1M : RiemannianChartLIntegralStatement.{uE, uM})
    (hL3 : RiemannianChartJacobianPointwiseStatement.{uE, uN, uM} E) :
    RiemannianChartJacobianImageLocalStatement.{uE, uN, uM} E :=
  riemannianChartJacobianImageLocal_of_children E hL1N hL1M (modelAreaFormula E) hL3

end RicciFlow.Bamler.Structure

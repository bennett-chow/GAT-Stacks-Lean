/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowSliceWindowIdentities
import RicciFlow.Bamler.Structure.ConeLimitRadialChartDensity
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartFormula

/-! # The two chart children of the row-slice window identities

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (line 5742), first paragraph. This file treats the measure child
`RowSliceChartMeasureStatement` and the integrand child `RowSliceChartIntegrandStatement` of
`ConeLimitRowSliceWindowIdentities.lean`.

* `rowSliceChartMeasure` proves the measure child. As in `ConeLimitRadialChartDensity.lean`
  (there for a static split limit), on a row whose chart domain contains `S = c⁻¹(K')` the
  pulled back conjugate measure restricted to `S` is the limit volume with the density
  `K(chart x) · J(x)`, `J = √det(f^* g) / √det((c⁻¹)^* g∞)` read through `c`
  (`pullbackMeasure_restrict_eq`). The kernel is at least the window floor
  (`RowSliceWindow.floor_le`), and `J → 1` uniformly on `[σ₀, σ₁] × K'` by the order zero
  window convergence of the metrics (`jacobian_uconv`).
* `rowSliceChartIntegrand` proves the integrand child. On late rows `Ψ = chart ∘ c.symm` is a
  smooth immersion near `K'`, so the row Hessian norm and Gram entry at `Ψ z` are the
  coordinate expressions of the chart `2`-jet `(G, ∂G, ∂Y, ∂²Y)` (`sliceChartHessianFormula`,
  `gram_eq_gramOfForm`), and likewise on the limit through `c.symm` (after replacing the limit
  coordinate by a global smooth germ). The jets converge uniformly on `[σ₀, σ₁] × K'`
  (`uconv_coeff_derivs` from `metric_converges` at order one, `uconv_slice_derivs` from
  `coordinate_converges` at order two), the limit jets are continuous, and the formulas are
  continuous at an invertible metric matrix; compactness finishes. The helpers
  `iteratedFDeriv_slice`, `uconv_slice_derivs`, `uconv_coeff_derivs`,
  `tendsto_prod_nhdsWithin_of_uniform` and `eventually_forall_of_local_within` do not mention
  the row-slice data.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.ParamDensityTransfer DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Bamler.Structure.RadialChartDensity
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
namespace RowSliceChart

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {X : ℕ → ClosedUnitRicciSource.{u} E} {t : ℕ → ℝ}

/-! ## The density in a chart -/

/-- The row parametrization `chart j ∘ c.symm ∘ e` on the model space `E`. -/
def rowParam (P : RowSlicePresentation X t) (c : OpenPartialHomeomorph P.Limit E4)
    (e : E ≃L[ℝ] E4) (j : ℕ) : E → (X (P.subsequence j)).data.M :=
  fun w => P.chart j (c.symm (e w))

/-- The Jacobian `√det(f^* g)(e⁻¹ z) / √det((c⁻¹)^* g∞)(z)` of the row volume at time `s`. -/
def jacobian (P : RowSlicePresentation X t) (c : OpenPartialHomeomorph P.Limit E4)
    (e : E ≃L[ℝ] E4) (j : ℕ) (s : ℝ) (z : E4) : ℝ :=
  paramDensity (I := 𝓘(ℝ, E)) ((X (P.subsequence j)).data.S.base.metric s)
      (rowParam P c e j) (e.symm z) /
    paramDensity (I := 𝓡 4) P.metric c.symm z

/-- The coordinate density `K(chart (c⁻¹ z)) · jacobian` of the pulled back row measure. -/
def coordDensity (P : RowSlicePresentation X t) (c : OpenPartialHomeomorph P.Limit E4)
    (e : E ≃L[ℝ] E4) (j : ℕ) (s : ℝ) (z : E4) : ℝ :=
  (X (P.subsequence j)).kernel (X (P.subsequence j)).data.basepoint (X (P.subsequence j)).time
      (P.chart j (c.symm z)) s * jacobian P c e j s z

open scoped Classical in
/-- The density on the limit: the coordinate density read through `c` on `c⁻¹(K')`,
truncated at zero, and zero elsewhere. -/
def chartDensity (P : RowSlicePresentation X t) (c : OpenPartialHomeomorph P.Limit E4)
    (e : E ≃L[ℝ] E4) (K' : Set E4) (j : ℕ) (s : ℝ) : P.Limit → ℝ :=
  (c.symm '' K').piecewise (fun x => max (coordDensity P c e j s (c x)) 0) 0

/-- **The pulled back row measure in a chart.** On a row whose chart domain contains
`c⁻¹(K')`, at a time `s` of the kernel slab before the pole, the pulled back conjugate
measure restricted to `c⁻¹(K')` is the limit volume with the density `chartDensity`. -/
theorem pullbackMeasure_restrict_eq (P : RowSlicePresentation X t)
    {c : OpenPartialHomeomorph P.Limit E4} (hc : c ∈ atlas E4 P.Limit) {K' : Set E4}
    (hK'c : IsCompact K') (hKt : K' ⊆ c.target)
    (hd : Module.finrank ℝ E = Module.finrank ℝ E4) (j : ℕ) (s : ℝ)
    (hdom : c.symm '' K' ⊆ P.domain j) (hks : (X (P.subsequence j)).kernelStart ≤ s)
    (hsT : s < (X (P.subsequence j)).time) :
    letI : MeasurableSpace P.Limit := borel P.Limit
    (P.pullbackMeasure j s).restrict (c.symm '' K') =
      ((riemannianVolumeMeasure (𝓡 4) P.Limit P.metric).restrict (c.symm '' K')).withDensity
        fun x => ENNReal.ofReal (chartDensity P c (modelEquiv hd) K' j s x) := by
  classical
  set e := modelEquiv hd with he_def
  let _ : MeasurableSpace P.Limit := borel P.Limit
  have _ : BorelSpace P.Limit := ⟨rfl⟩
  let _ : MeasurableSpace E4 := borel _
  have _ : BorelSpace E4 := ⟨rfl⟩
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set Xj := X (P.subsequence j) with hXj
  set S := c.symm '' K' with hSdef
  have hScpt : IsCompact S := hK'c.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  have hSm : MeasurableSet S := hScpt.isClosed.measurableSet
  have hSsrc : S ⊆ c.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact c.map_target (hKt hz)
  have hmd : c.MDifferentiable (𝓡 4) (𝓡 4) := mdifferentiable_of_mem_atlas hc
  have hcs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  set W := c.target ∩ c.symm ⁻¹' P.domain j with hW
  have hWo : IsOpen W := c.isOpen_inter_preimage_symm (P.domain_open j)
  have hK'W : K' ⊆ W := fun z hz => ⟨hKt hz, hdom ⟨z, hz, rfl⟩⟩
  have hhs : ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (fun q => P.chart j (c.symm q)) W :=
    (P.chart_smooth j).comp (hcs.mono inter_subset_left) (fun q hq => hq.2)
  have hfs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (rowParam P c e j) (e ⁻¹' W) :=
    hhs.comp e.contDiff.contMDiff.contMDiffOn (fun w hw => hw)
  have hUo : IsOpen (e ⁻¹' W) := hWo.preimage e.continuous
  have hpdg : ContinuousOn (paramDensity (I := 𝓘(ℝ, E)) (Xj.data.S.base.metric s)
      (rowParam P c e j)) (e ⁻¹' W) :=
    continuousOn_paramDensity _ hUo (hfs.of_le (by simp))
  have hpdh : ContinuousOn (paramDensity (I := 𝓡 4) P.metric c.symm) c.target :=
    continuousOn_paramDensity _ c.open_target (hcs.of_le (by simp))
  have hpos (z : E4) (hz : z ∈ c.target) :
      0 < paramDensity (I := 𝓡 4) P.metric c.symm z :=
    paramDensity_pos_of_injective _ _ (hmd.symm.mfderiv_injective hz)
  have hKc : Continuous fun q : Xj.data.M => Xj.kernel Xj.data.basepoint Xj.time q s :=
    (RicciFlow.Analysis.Heat.SmoothKernel.continuous_of_kernelSmoothOn Xj.isKernel.smooth hks
      hsT le_rfl).comp (continuous_const.prodMk continuous_id)
  have hKpos (q : Xj.data.M) : 0 < Xj.kernel Xj.data.basepoint Xj.time q s :=
    Xj.isKernel.positive s Xj.time hks hsT le_rfl _ _
  have hF : ContinuousOn (coordDensity P c e j s) W := by
    refine (hKc.comp_continuousOn hhs.continuousOn).mul ?_
    refine ContinuousOn.div ?_ (hpdh.mono inter_subset_left) fun z hz => (hpos z hz.1).ne'
    refine hpdg.comp e.symm.continuous.continuousOn fun z hz => ?_
    simpa using hz
  have hF0 (z : E4) : 0 ≤ coordDensity P c e j s z :=
    mul_nonneg (hKpos _).le (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hρS (x : P.Limit) (hx : x ∈ S) :
      chartDensity P c e K' j s x = coordDensity P c e j s (c x) := by
    simp only [chartDensity, ← hSdef, piecewise_eq_of_mem _ _ _ hx, max_eq_left (hF0 _)]
  have hmeas : Measurable (chartDensity P c e K' j s) := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hSm
    have hmaps : MapsTo c S W := by
      rintro _ ⟨z, hz, rfl⟩
      rw [c.right_inv (hKt hz)]
      exact hK'W hz
    exact (continuous_id.max continuous_const).comp_continuousOn
      (hF.comp (c.continuousOn.mono hSsrc) hmaps)
  have he : Measure.map e (modelHaar (E := E)) = modelHaar (E := E4) :=
    map_modelEquiv_modelHaar hd
  ext A hA
  set TA := K' ∩ c.symm ⁻¹' A with hTA
  have hTAm : MeasurableSet TA := by
    have hpw : Measurable (K'.piecewise c.symm fun _ => c.symm 0) :=
      ContinuousOn.measurable_piecewise (c.continuousOn_symm.mono hKt) continuousOn_const
        hK'c.measurableSet
    convert hK'c.measurableSet.inter (hpw hA) using 1
    ext z
    constructor
    · rintro ⟨hz, hzA⟩
      exact ⟨hz, by simpa [piecewise_eq_of_mem _ _ _ hz] using hzA⟩
    · rintro ⟨hz, hzA⟩
      exact ⟨hz, by simpa [piecewise_eq_of_mem _ _ _ hz] using hzA⟩
  have hTAt : TA ⊆ c.target := fun z hz => hKt hz.1
  have hTAW : e ⁻¹' TA ⊆ e ⁻¹' W := fun w hw => hK'W hw.1
  have hAS : A ∩ S = c.symm '' TA := by
    ext x
    constructor
    · rintro ⟨hxA, z, hz, rfl⟩
      exact ⟨z, ⟨hz, hxA⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzA⟩, rfl⟩
      exact ⟨hzA, z, hz, rfl⟩
  have hemb : MeasurableEmbedding ((P.domain j).domRestrict (P.chart j)) := P.chart_embedding j
  have hfinj : InjOn (rowParam P c e j) (e ⁻¹' TA) := by
    intro w₁ hw₁ w₂ hw₂ h12
    have h1 : c.symm (e w₁) = c.symm (e w₂) := congrArg Subtype.val
      (hemb.injective (a₁ := ⟨_, hdom ⟨e w₁, hw₁.1, rfl⟩⟩) (a₂ := ⟨_, hdom ⟨e w₂, hw₂.1, rfl⟩⟩)
        h12)
    exact e.injective (c.symm.injOn (by rw [c.symm_source]; exact hTAt hw₁)
      (by rw [c.symm_source]; exact hTAt hw₂) h1)
  have himg : P.chart j '' (A ∩ S) = rowParam P c e j '' (e ⁻¹' TA) := by
    rw [hAS, image_image,
      show rowParam P c e j = (fun z => P.chart j (c.symm z)) ∘ e from rfl, image_comp,
      Set.image_preimage_eq TA e.surjective]
  have hTAe : MeasurableSet (e ⁻¹' TA) := e.continuous.measurable hTAm
  have hBm : MeasurableSet (rowParam P c e j '' (e ⁻¹' TA)) :=
    hTAe.image_of_continuousOn_injOn (hfs.continuousOn.mono hTAW) hfinj
  rw [withDensity_apply _ hA, Measure.restrict_restrict hA, hAS]
  unfold RowSlicePresentation.pullbackMeasure
  rw [map_comap_restrict_apply hemb _ hdom hSm hA, himg]
  simp only [ClosedUnitRicciSource.rowMeasure]
  rw [conjugateKernelMeasure_of_lt _ _ hsT, withDensity_apply _ hBm]
  refine setLIntegral_image_eq_of_paramDensity e he (Xj.data.S.base.metric s) P.metric hUo
    c.open_target hTAm hTAW hTAt (hfs.of_le (by simp)) (hcs.of_le (by simp)) hfinj
    (c.symm.injOn.mono (by rw [c.symm_source]; exact hTAt)) _
    hKc.measurable.ennreal_ofReal.aemeasurable _ hmeas.ennreal_ofReal.aemeasurable
    fun z hz => ?_
  have hzS : c.symm (e z) ∈ S := ⟨e z, hz.1, rfl⟩
  rw [hρS _ hzS, c.right_inv (hTAt hz), coordDensity, jacobian, e.symm_apply_apply,
    ← ENNReal.ofReal_mul (paramDensity_nonneg _ _ _),
    ← ENNReal.ofReal_mul (paramDensity_nonneg _ _ _)]
  congr 1
  have := (hpos _ (hTAt hz)).ne'
  change _ = _ * (_ * (_ / _))
  field_simp
  rw [mul_comm]
  rfl

/-! ## The Jacobian converges to one -/

/-- Through `e = modelEquiv`, the parametric Gram matrix of `chart j ∘ c.symm ∘ e` at `w`
is the coordinate Gram matrix of `chart j ∘ c.symm` at `e w` in the model basis. -/
theorem paramGramMatrix_rowParam (P : RowSlicePresentation X t)
    {c : OpenPartialHomeomorph P.Limit E4} (hc : c ∈ atlas E4 P.Limit)
    (hd : Module.finrank ℝ E = Module.finrank ℝ E4) (j : ℕ)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) (X (P.subsequence j)).data.M) {w : E}
    (hz : modelEquiv hd w ∈ c.target) (hzd : c.symm (modelEquiv hd w) ∈ P.domain j)
    (a b : Fin (Module.finrank ℝ E)) :
    paramGramMatrix (I := 𝓘(ℝ, E)) g (rowParam P c (modelEquiv hd) j) w a b =
      g.inner (P.chart j (c.symm (modelEquiv hd w)))
        (mfderiv (𝓡 4) 𝓘(ℝ, E) (P.chart j ∘ c.symm) (modelEquiv hd w)
          (Tensor.Coordinates.chartModelBasis E4 (finCongr hd a)))
        (mfderiv (𝓡 4) 𝓘(ℝ, E) (P.chart j ∘ c.symm) (modelEquiv hd w)
          (Tensor.Coordinates.chartModelBasis E4 (finCongr hd b))) := by
  have hcs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hWo : IsOpen (c.target ∩ c.symm ⁻¹' P.domain j) :=
    c.isOpen_inter_preimage_symm (P.domain_open j)
  have hhs : ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (fun q => P.chart j (c.symm q))
      (c.target ∩ c.symm ⁻¹' P.domain j) :=
    (P.chart_smooth j).comp (hcs.mono inter_subset_left) (fun q hq => hq.2)
  have hh : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E) (fun q => P.chart j (c.symm q))
      (modelEquiv hd w) :=
    (hhs.contMDiffAt (hWo.mem_nhds ⟨hz, hzd⟩)).mdifferentiableAt (by simp)
  have hem : MDifferentiableAt 𝓘(ℝ, E) (𝓡 4) (modelEquiv hd) w :=
    ((modelEquiv hd).contDiff (n := 1)).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hd' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (rowParam P c (modelEquiv hd) j) w =
      (mfderiv (𝓡 4) 𝓘(ℝ, E) (fun q => P.chart j (c.symm q)) (modelEquiv hd w)).comp
        (modelEquiv hd : E →L[ℝ] E4) := by
    rw [show rowParam P c (modelEquiv hd) j = (fun q => P.chart j (c.symm q)) ∘ modelEquiv hd
      from rfl, mfderiv_comp w hh hem, mfderiv_eq_fderiv, (modelEquiv hd).fderiv]
    ext v
    rfl
  have hpt (v : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (rowParam P c (modelEquiv hd) j) w v =
      mfderiv (𝓡 4) 𝓘(ℝ, E) (fun q => P.chart j (c.symm q)) (modelEquiv hd w)
        (modelEquiv hd v) := by
    rw [hd']
    rfl
  rw [paramGramMatrix_apply, hpt, hpt, modelEquiv_basis, modelEquiv_basis]
  rfl

/-- **The Jacobian converges to one** uniformly on `[σ₀, σ₁] × K'`, by the order zero window
convergence of the metrics and the positivity of the limit Gram determinant. -/
theorem jacobian_uconv {k : ℕ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    (P : RowSlicePresentation X t) {c : OpenPartialHomeomorph P.Limit E4}
    (hc : c ∈ atlas E4 P.Limit) {K : Set E4} (R : RowSliceWindow y P c K) {σ₀ σ₁ : ℝ}
    (h0 : -R.width < σ₀) (h1 : σ₁ < R.width) {K' : Set E4} (hK' : K' ⊆ R.nbhd)
    (hK'c : IsCompact K') (hd : Module.finrank ℝ E = Module.finrank ℝ E4)
    (hdom : ∀ᶠ i in atTop, c.symm '' K' ⊆ P.domain (R.subsequence i)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ σ ∈ Icc σ₀ σ₁, ∀ z ∈ K',
      |jacobian P c (modelEquiv hd) (R.subsequence i)
          (t (P.subsequence (R.subsequence i)) + σ) z - 1| ≤ η := by
  have hKt : K' ⊆ c.target := hK'.trans R.nbhd_subset
  have hmd : c.MDifferentiable (𝓡 4) (𝓡 4) := mdifferentiable_of_mem_atlas hc
  have hcs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  let B : Set (ℝ × E4) := Icc σ₀ σ₁ ×ˢ K'
  have hBc : IsCompact B := isCompact_Icc.prod hK'c
  let b4 := Tensor.Coordinates.chartModelBasis E4
  let GRow : ℕ → ℝ × E4 → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i p a b =>
    rowMetricCoord (X (P.subsequence (R.subsequence i))).data.S.base.metric
      (t (P.subsequence (R.subsequence i))) (P.chart (R.subsequence i)) c
      (p.1, p.2, b4 (finCongr hd a), b4 (finCongr hd b))
  let GLim : ℝ × E4 → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ := fun p a b =>
    limitMetricCoord P.metric c (p.1, p.2, b4 (finCongr hd a), b4 (finCongr hd b))
  have hGI : UConv GRow (fun p => GLim p) B := by
    refine UConv.pi fun a => UConv.pi fun b => ?_
    intro η hη
    have hva : b4 (finCongr hd a) ≠ 0 := b4.ne_zero _
    have hvb : b4 (finCongr hd b) ≠ 0 := b4.ne_zero _
    obtain ⟨ea, ua⟩ := eq_norm_smul_unit hva
    obtain ⟨eb, ub⟩ := eq_norm_smul_unit hvb
    have hC0 : 0 < ‖b4 (finCongr hd a)‖ * ‖b4 (finCongr hd b)‖ :=
      mul_pos (norm_pos_iff.mpr hva) (norm_pos_iff.mpr hvb)
    obtain ⟨k0, hk0⟩ := R.metric_converges K' hK' hK'c 0 _ (div_pos hη hC0)
    refine eventually_atTop.mpr ⟨k0, fun i hi p hp => ?_⟩
    have h := hk0 i hi 0 le_rfl (p.1, p.2, ‖b4 (finCongr hd a)‖⁻¹ • b4 (finCongr hd a),
      ‖b4 (finCongr hd b)‖⁻¹ • b4 (finCongr hd b))
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2, ua, ub⟩
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    have e1 := rowMetricCoord_smul (X (P.subsequence (R.subsequence i))).data.S.base.metric
      (t (P.subsequence (R.subsequence i))) (P.chart (R.subsequence i)) c p.1 p.2
      (‖b4 (finCongr hd a)‖⁻¹ • b4 (finCongr hd a)) (‖b4 (finCongr hd b)‖⁻¹ • b4 (finCongr hd b))
      ‖b4 (finCongr hd a)‖ ‖b4 (finCongr hd b)‖
    have e2 := limitMetricCoord_smul P.metric c p.1 p.2
      (‖b4 (finCongr hd a)‖⁻¹ • b4 (finCongr hd a)) (‖b4 (finCongr hd b)‖⁻¹ • b4 (finCongr hd b))
      ‖b4 (finCongr hd a)‖ ‖b4 (finCongr hd b)‖
    rw [← ea, ← eb] at e1 e2
    rw [Real.dist_eq]
    change |rowMetricCoord (X (P.subsequence (R.subsequence i))).data.S.base.metric
      (t (P.subsequence (R.subsequence i))) (P.chart (R.subsequence i)) c
      (p.1, p.2, b4 (finCongr hd a), b4 (finCongr hd b)) -
      limitMetricCoord P.metric c (p.1, p.2, b4 (finCongr hd a), b4 (finCongr hd b))| ≤ η
    rw [e1, e2, ← mul_sub, abs_mul, abs_of_pos hC0]
    calc _ ≤ ‖b4 (finCongr hd a)‖ * ‖b4 (finCongr hd b)‖ *
          (η / (‖b4 (finCongr hd a)‖ * ‖b4 (finCongr hd b)‖)) := by gcongr
      _ = η := mul_div_cancel₀ _ hC0.ne'
  have hV : UConv (fun i p => (GRow i p, GLim p)) (fun p => (GLim p, GLim p)) B :=
    hGI.prodMk (UConv.const GLim B)
  have hGLdet (p : ℝ × E4) :
      (Matrix.of (GLim p)).det = (paramGramMatrix (I := 𝓡 4) P.metric c.symm p.2).det := by
    have e : Matrix.of (GLim p) = (paramGramMatrix (I := 𝓡 4) P.metric c.symm p.2).submatrix
        (finCongr hd) (finCongr hd) := by
      ext a b
      rfl
    rw [e, Matrix.det_submatrix_equiv_self]
  have hGLpos (p : ℝ × E4) (hp : p.2 ∈ c.target) : 0 < (Matrix.of (GLim p)).det := by
    rw [hGLdet p]
    exact (paramGramMatrix_posDef_of_injective _ _ (hmd.symm.mfderiv_injective hp)).det_pos
  have hGLc : ContinuousOn GLim B := by
    have hP := (contDiffOn_pullback_metric_coefficients P.metric c.open_target hcs).continuousOn
    have hP2 : ContinuousOn (fun p : ℝ × E4 =>
        pullbackMetricCoefficients P.metric c.symm p.2) B :=
      hP.comp continuous_snd.continuousOn fun p hp => hKt hp.2
    refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
    exact (hP2.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hVc : ContinuousOn (fun p => (GLim p, GLim p)) B := hGLc.prodMk hGLc
  let Φ : (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) ×
      (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) → ℝ := fun q =>
    Real.sqrt (Matrix.of q.1).det / Real.sqrt (Matrix.of q.2).det
  have hdetc : Continuous fun G : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ =>
      (Matrix.of G).det :=
    continuous_id.matrix_det
  have hΦc : ∀ q ∈ (fun p => (GLim p, GLim p)) '' B, ContinuousAt Φ q := by
    rintro _ ⟨p, hp, rfl⟩
    have hdp := hGLpos p (hKt hp.2)
    refine ContinuousAt.div ?_ ?_ (Real.sqrt_pos.mpr hdp).ne'
    · exact (Real.continuous_sqrt.comp (hdetc.comp continuous_fst)).continuousAt
    · exact (Real.continuous_sqrt.comp (hdetc.comp continuous_snd)).continuousAt
  have hU := hV.comp (hBc.image_of_continuousOn hVc) (fun p hp => mem_image_of_mem _ hp) hΦc
  intro η hη
  filter_upwards [hU η hη, hdom] with i hi hidom σ hσ z hz
  have hzt := hKt hz
  have h := hi (σ, z) ⟨hσ, hz⟩
  rw [Real.dist_eq] at h
  have hlim : Φ (GLim (σ, z), GLim (σ, z)) = 1 :=
    div_self (Real.sqrt_pos.mpr (hGLpos (σ, z) hzt)).ne'
  have hrow : Φ (GRow i (σ, z), GLim (σ, z)) = jacobian P c (modelEquiv hd) (R.subsequence i)
      (t (P.subsequence (R.subsequence i)) + σ) z := by
    have hpdh : Real.sqrt (Matrix.of (GLim (σ, z))).det =
        paramDensity (I := 𝓡 4) P.metric c.symm z := by
      rw [paramDensity_apply, hGLdet]
    have hpdg : Real.sqrt (Matrix.of (GRow i (σ, z))).det =
        paramDensity (I := 𝓘(ℝ, E))
          ((X (P.subsequence (R.subsequence i))).data.S.base.metric
            (t (P.subsequence (R.subsequence i)) + σ))
          (rowParam P c (modelEquiv hd) (R.subsequence i)) ((modelEquiv hd).symm z) := by
      rw [paramDensity_apply]
      congr 2
      ext a b
      have hzd := hidom ⟨z, hz, rfl⟩
      obtain ⟨w, rfl⟩ : ∃ w, z = modelEquiv hd w :=
        ⟨(modelEquiv hd).symm z, ((modelEquiv hd).apply_symm_apply z).symm⟩
      rw [(modelEquiv hd).symm_apply_apply, paramGramMatrix_rowParam P hc hd _ _ hzt hzd]
      rfl
    change Real.sqrt (Matrix.of (GRow i (σ, z))).det /
      Real.sqrt (Matrix.of (GLim (σ, z))).det = _
    rw [hpdg, hpdh]
    rfl
  rw [← hrow, ← hlim]
  exact h

/-! ## The measure child -/

/-- **The measure child** (`RowSliceChartMeasureStatement`): on `c⁻¹(K')` the pulled back row
conjugate measures at the window times are eventually at least `c₀ - η` times the limit
volume, uniformly in `σ ∈ [σ₀, σ₁]`. -/
theorem rowSliceChartMeasure {k : ℕ} : RowSliceChartMeasureStatement.{u} E k := by
  intro hdim A X δ y hrows _ t hage P c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c η hη
  classical
  let _ : MeasurableSpace P.Limit := borel P.Limit
  have _ : BorelSpace P.Limit := ⟨rfl⟩
  have hd : Module.finrank ℝ E = Module.finrank ℝ E4 := by
    rw [finrank_euclideanSpace_fin, hdim]
  have hKt : K' ⊆ c.target := hK'.trans R.nbhd_subset
  have hScpt : IsCompact (c.symm '' K') :=
    hK'c.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  have hSm : MeasurableSet (c.symm '' K') := hScpt.isClosed.measurableSet
  have hw := R.width_le
  have hslab : ∀ i, ∀ σ ∈ Icc σ₀ σ₁,
      (X (P.subsequence (R.subsequence i))).kernelStart ≤
          t (P.subsequence (R.subsequence i)) + σ ∧
        t (P.subsequence (R.subsequence i)) + σ < (X (P.subsequence (R.subsequence i))).time := by
    intro i σ hσ
    have hk := hrows.kernel_start (P.subsequence (R.subsequence i))
    have h4 : 4 ≤ (δ (P.subsequence (R.subsequence i)))⁻¹ := by
      have h := one_div_le_one_div_of_le (hrows.tolerance_pos (P.subsequence (R.subsequence i)))
        (hrows.tolerance_le (P.subsequence (R.subsequence i)))
      simpa using h
    simp only [splittingStart, one_pow, mul_one] at hk
    have ha := hage (P.subsequence (R.subsequence i))
    constructor <;> linarith [hσ.1, hσ.2, ha.1, ha.2]
  have hdom : ∀ᶠ i in atTop, c.symm '' K' ⊆ P.domain (R.subsequence i) :=
    R.strictMono.tendsto_atTop.eventually (P.exhausts _ hScpt)
  have hf := R.floor_pos
  have hε : 0 < η / R.floor := div_pos hη hf
  filter_upwards [jacobian_uconv P hc R h0 h1 hK' hK'c hd hdom _ hε, hdom, R.floor_le] with
    i hJi hdi hfl σ hσ
  obtain ⟨hks, hsT⟩ := hslab i σ hσ
  rw [pullbackMeasure_restrict_eq P hc hK'c hKt hd _ _ hdi hks hsT, ← withDensity_const]
  refine withDensity_mono ((ae_restrict_iff' hSm).mpr (Eventually.of_forall fun x hx => ?_))
  obtain ⟨z, hz, rfl⟩ := hx
  refine ENNReal.ofReal_le_ofReal ?_
  have hzt := hKt hz
  have hJ := hJi σ hσ z hz
  have hkern := hfl σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ z (hK' hz)
  unfold rowSliceKernelSeq at hkern
  have hj0 : 0 ≤ jacobian P c (modelEquiv hd) (R.subsequence i)
      (t (P.subsequence (R.subsequence i)) + σ) z :=
    div_nonneg (paramDensity_nonneg _ _ _) (paramDensity_nonneg _ _ _)
  have hj1 := (abs_le.mp hJ).1
  have hfε : R.floor * (η / R.floor) = η := mul_div_cancel₀ _ hf.ne'
  unfold chartDensity
  rw [piecewise_eq_of_mem _ _ _ (mem_image_of_mem _ hz), c.right_inv hzt]
  refine le_trans ?_ (le_max_left _ _)
  unfold coordDensity
  calc R.floor - η = R.floor * (1 - η / R.floor) := by rw [mul_sub, mul_one, hfε]
    _ ≤ R.floor * jacobian P c (modelEquiv hd) (R.subsequence i)
          (t (P.subsequence (R.subsequence i)) + σ) z := by
        gcongr
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hkern hj0

/-! ## Helpers for the integrand child

These are stated without reference to the row-slice data, so that they also serve the
radial integrand child `RadialChartIntegrandStatement`. -/

section Helpers

variable {P' Q G' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- Iterated derivatives along an affine slice `y ↦ Λ y + a` of a function `C^r` on an open
set. -/
theorem iteratedFDeriv_slice {O : Set P'} (hO : IsOpen O) {f : P' → G'} {r : ℕ}
    (hf : ContDiffOn ℝ r f O) (Λ : Q →L[ℝ] P') (a : P') {y : Q} (hy : Λ y + a ∈ O) :
    iteratedFDeriv ℝ r (fun y => f (Λ y + a)) y =
      (iteratedFDeriv ℝ r f (Λ y + a)).compContinuousLinearMap fun _ => Λ := by
  let s : Set P' := (fun q => q + a) ⁻¹' O
  have hs : IsOpen s := hO.preimage (continuous_id.add continuous_const)
  have hf' : ContDiffOn ℝ r (fun q => f (q + a)) s :=
    hf.comp ((contDiff_id.add contDiff_const).contDiffOn) fun q hq => hq
  have hΛs : IsOpen (Λ ⁻¹' s) := hs.preimage Λ.continuous
  have hy' : Λ y ∈ s := hy
  have hcomp := Λ.iteratedFDerivWithin_comp_right hf' hs.uniqueDiffOn hΛs.uniqueDiffOn hy'
    (i := r) le_rfl
  rw [iteratedFDerivWithin_of_isOpen r hΛs hy', iteratedFDerivWithin_of_isOpen r hs hy']
    at hcomp
  have hfun : (fun y => f (Λ y + a)) = (fun q => f (q + a)) ∘ Λ := rfl
  rw [hfun, hcomp, iteratedFDeriv_comp_add_right]

/-- Iterated derivatives along an affine slice with `‖Λ‖ ≤ 1` are no larger. -/
theorem norm_iteratedFDeriv_slice_le {O : Set P'} (hO : IsOpen O) {f : P' → G'} {r : ℕ}
    (hf : ContDiffOn ℝ r f O) (Λ : Q →L[ℝ] P') (hΛ : ‖Λ‖ ≤ 1) (a : P') {y : Q}
    (hy : Λ y + a ∈ O) :
    ‖iteratedFDeriv ℝ r (fun y => f (Λ y + a)) y‖ ≤ ‖iteratedFDeriv ℝ r f (Λ y + a)‖ := by
  rw [iteratedFDeriv_slice hO hf Λ a hy]
  calc ‖(iteratedFDeriv ℝ r f (Λ y + a)).compContinuousLinearMap fun _ => Λ‖
      ≤ ‖iteratedFDeriv ℝ r f (Λ y + a)‖ * ∏ _i : Fin r, ‖Λ‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ r f (Λ y + a)‖ * 1 := by
        gcongr
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) hΛ
    _ = _ := mul_one _

/-- Uniform convergence on `K` and continuity of the limit within `K` give convergence along
`atTop ×ˢ 𝓝[K] x₀`. -/
theorem tendsto_prod_nhdsWithin_of_uniform {α β : Type*} [TopologicalSpace α]
    [PseudoMetricSpace β] {F : ℕ → α → β} {f : α → β} {K : Set α} {x₀ : α}
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, dist (F n x) (f x) ≤ ε)
    (hc : ContinuousWithinAt f K x₀) :
    Tendsto (fun p : ℕ × α => F p.1 p.2) (atTop ×ˢ 𝓝[K] x₀) (𝓝 (f x₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := hu (ε / 3) (by positivity)
  have h2 : ∀ᶠ x in 𝓝[K] x₀, x ∈ K ∧ dist (f x) (f x₀) < ε / 3 :=
    eventually_mem_nhdsWithin.and (Metric.tendsto_nhds.mp hc _ (by positivity))
  filter_upwards [h1.prod_mk h2] with p hp
  obtain ⟨hp1, hp2, hp3⟩ := hp
  have h4 := hp1 p.2 hp2
  calc dist (F p.1 p.2) (f x₀) ≤ dist (F p.1 p.2) (f p.2) + dist (f p.2) (f x₀) :=
        dist_triangle _ _ _
    _ < ε := by linarith

/-- A property holding eventually on a relative neighbourhood of each point of a compact set
holds eventually on the whole set. -/
theorem eventually_forall_of_local_within {N : Type*} [TopologicalSpace N] {K : Set N}
    (hK : IsCompact K) {Pr : ℕ → N → Prop}
    (h : ∀ z ∈ K, ∃ V ∈ 𝓝[K] z, ∀ᶠ i in atTop, ∀ z' ∈ V, Pr i z') :
    ∀ᶠ i in atTop, ∀ z ∈ K, Pr i z := by
  refine hK.induction_on (p := fun S => ∀ᶠ i in atTop, ∀ z ∈ S, Pr i z) ?_ ?_ ?_ ?_
  · simp
  · intro s t hst ht
    filter_upwards [ht] with i hi z hz using hi z (hst hz)
  · intro s t hs ht
    filter_upwards [hs, ht] with i h1 h2 z hz
    rcases hz with hz | hz
    exacts [h1 z hz, h2 z hz]
  · intro z hz
    obtain ⟨V, hV, hev⟩ := h z hz
    exact ⟨V, hV, hev⟩

/-- Two real sequences converging to the same limit along a filter are eventually close. -/
theorem eventually_abs_sub_le_of_tendsto {α : Type*} {l : Filter α} {u v : α → ℝ} {L : ℝ}
    (hu : Tendsto u l (𝓝 L)) (hv : Tendsto v l (𝓝 L)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p in l, |u p - v p| ≤ η := by
  filter_upwards [hu.eventually (Metric.closedBall_mem_nhds _ (half_pos hη)),
    hv.eventually (Metric.closedBall_mem_nhds _ (half_pos hη))] with p h1 h2
  simp only [Real.dist_eq] at h1 h2
  have := abs_sub_le (u p) L (v p)
  rw [abs_sub_comm L (v p)] at this
  linarith

end Helpers

/-- The coordinate `2`-jet only sees the germ of the function. -/
theorem coordJet_congr {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    {Y Y' : EuclideanSpace ℝ (Fin d) → ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (h : Y =ᶠ[𝓝 w] Y') : coordJet B Y w = coordJet B Y' w := by
  unfold coordJet
  rw [h.fderiv_eq, (h.iteratedFDeriv ℝ 2).eq_of_nhds]

/-! ## Uniform convergence of chart jets -/

section Jets

/-- The slice `z ↦ (0, z)`. -/
abbrev sliceS : E4 →L[ℝ] ℝ × E4 := ContinuousLinearMap.inr ℝ ℝ E4

/-- The slice `z ↦ (0, z, 0, 0)`. -/
abbrev sliceT : E4 →L[ℝ] ℝ × E4 × E4 × E4 :=
  (ContinuousLinearMap.inr ℝ ℝ (E4 × E4 × E4)).comp (ContinuousLinearMap.inl ℝ E4 (E4 × E4))

theorem norm_sliceS_le : ‖sliceS‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Prod.norm_def]

theorem norm_sliceT_le : ‖sliceT‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Prod.norm_def]

theorem sliceS_add (σ : ℝ) (z : E4) : sliceS z + (σ, 0) = (σ, z) := by
  simp

theorem sliceT_add (σ : ℝ) (z u v : E4) : sliceT z + (σ, 0, u, v) = (σ, z, u, v) := by
  simp

/-- **Uniform `C²` convergence of spatial slices.** If `fR i → fL` in `C²` on `B ⊆ O`, with
all functions `C²` on the open set `O` (the rows eventually), then the spatial first and second
derivatives of the slices `z ↦ f(σ, z)` converge uniformly on `B`. -/
theorem uconv_slice_derivs {fR : ℕ → ℝ × E4 → ℝ} {fL : ℝ × E4 → ℝ} {O B : Set (ℝ × E4)}
    (hO : IsOpen O) (hBO : B ⊆ O) (hR : ∀ᶠ i in atTop, ContDiffOn ℝ 2 (fR i) O)
    (hL : ContDiffOn ℝ 2 fL O) (hconv : MapCPConvergenceOn B 2 fR fL) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ B,
      ‖fderiv ℝ (fun v => fR i (p.1, v)) p.2 - fderiv ℝ (fun v => fL (p.1, v)) p.2‖ ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ B,
      ‖iteratedFDeriv ℝ 2 (fun v => fR i (p.1, v)) p.2 -
        iteratedFDeriv ℝ 2 (fun v => fL (p.1, v)) p.2‖ ≤ ε) := by
  have hslice (f : ℝ × E4 → ℝ) (σ : ℝ) :
      (fun v => f (σ, v)) = fun v => f (sliceS v + (σ, 0)) := by
    funext v
    rw [sliceS_add]
  have hsm {f : ℝ × E4 → ℝ} (hf : ContDiffOn ℝ 2 f O) {p : ℝ × E4} (hp : p ∈ O) :
      ContDiffAt ℝ 2 (fun v => f (p.1, v)) p.2 := by
    rw [hslice f p.1]
    have hp' : sliceS p.2 + (p.1, 0) ∈ O := by rw [sliceS_add]; exact hp
    exact (hf.contDiffAt (hO.mem_nhds hp')).comp p.2
      ((sliceS.contDiff.add contDiff_const).contDiffAt)
  have hbound {r : ℕ} (hr : r ≤ 2) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ p ∈ B,
      ‖iteratedFDeriv ℝ r (fun v => fR i (p.1, v) - fL (p.1, v)) p.2‖ ≤ ε := by
    obtain ⟨k0, hk0⟩ := hconv ε hε
    filter_upwards [hR, eventually_ge_atTop k0] with i hi hik p hp
    have hD : ContDiffOn ℝ r (fun q => fR i q - fL q) O :=
      (hi.sub hL).of_le (by exact_mod_cast hr)
    have hp' : sliceS p.2 + (p.1, 0) ∈ O := by rw [sliceS_add]; exact hBO hp
    have h1 := norm_iteratedFDeriv_slice_le hO hD sliceS norm_sliceS_le (p.1, 0) hp'
    rw [sliceS_add] at h1
    have h2 : (fun v => fR i (p.1, v) - fL (p.1, v)) =
        fun v => fR i (sliceS v + (p.1, 0)) - fL (sliceS v + (p.1, 0)) := by
      funext v
      rw [sliceS_add]
    rw [h2]
    exact h1.trans (hk0 i hik r hr p hp)
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [hbound (r := 1) (by norm_num) ε hε, hR] with i hi hiR p hp
    have h := hi p hp
    rw [norm_iteratedFDeriv_one, fderiv_fun_sub
      ((hsm hiR (hBO hp)).differentiableAt (by norm_num))
      ((hsm hL (hBO hp)).differentiableAt (by norm_num))] at h
    exact h
  · filter_upwards [hbound (r := 2) le_rfl ε hε, hR] with i hi hiR p hp
    have h := hi p hp
    have e : (fun v => fR i (p.1, v) - fL (p.1, v)) =
        (fun v => fR i (p.1, v)) - fun v => fL (p.1, v) := rfl
    rw [e, iteratedFDeriv_sub_apply (hsm hiR (hBO hp)) (hsm hL (hBO hp))] at h
    exact h

/-- **Uniform `C¹` convergence of bilinear coefficient fields.** If `F i → F∞` in `C¹` on `S`,
where `F i (σ, z, u, v) = B i σ z u v` and `F∞ (σ, z, u, v) = B∞ z u v`, all `C¹` on the open
`O`, and `S ∩ O` contains `(σ, z, u, v)` for `(σ, z) ∈ D` and `u, v` in the unit balls, then
the coefficients converge in operator norm and their spatial derivatives converge on unit
vectors, uniformly on `D`. -/
theorem uconv_coeff_derivs {Bi : ℕ → ℝ → E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ}
    {Binf : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ} {F : ℕ → ℝ × E4 × E4 × E4 → ℝ}
    {Finf : ℝ × E4 × E4 × E4 → ℝ} (hF : ∀ i q, F i q = Bi i q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hFinf : ∀ q, Finf q = Binf q.2.1 q.2.2.1 q.2.2.2) {S O : Set (ℝ × E4 × E4 × E4)}
    (hO : IsOpen O) (hR : ∀ᶠ i in atTop, ContDiffOn ℝ 1 (F i) O)
    (hL : ContDiffOn ℝ 1 Finf O) (hconv : MapCPConvergenceOn S 1 F Finf) {D : Set (ℝ × E4)}
    (hD : ∀ p ∈ D, ∀ u v : E4, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → (p.1, p.2, u, v) ∈ S ∩ O)
    (hBi : ∀ᶠ i in atTop, ∀ p ∈ D, DifferentiableAt ℝ (Bi i p.1) p.2)
    (hBinf : ∀ p ∈ D, DifferentiableAt ℝ Binf p.2) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ D, ‖Bi i p.1 p.2 - Binf p.2‖ ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ D, ∀ l u v : E4, ‖l‖ ≤ 1 → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |fderiv ℝ (Bi i p.1) p.2 l u v - fderiv ℝ Binf p.2 l u v| ≤ ε) := by
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨k0, hk0⟩ := hconv ε hε
    filter_upwards [eventually_ge_atTop k0] with i hi p hp
    refine norm_bilin_le_of_unit _ hε.le fun u v hu hv => ?_
    have h := hk0 i hi 0 (by norm_num) _ (hD p hp u v hu hv).1
    rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs, hF, hFinf] at h
    simpa using h
  · obtain ⟨k0, hk0⟩ := hconv ε hε
    filter_upwards [eventually_ge_atTop k0, hR, hBi] with i hi hiR hiB p hp l u v hl hu hv
    have hq := hD p hp u v hu hv
    have hp' : sliceT p.2 + (p.1, 0, u, v) ∈ O := by rw [sliceT_add]; exact hq.2
    have h1 := norm_iteratedFDeriv_slice_le hO (hiR.sub hL) sliceT norm_sliceT_le
      (p.1, 0, u, v) hp'
    rw [sliceT_add] at h1
    have h2 := h1.trans (hk0 i hi 1 le_rfl _ hq.1)
    have hfun : (fun w => F i (sliceT w + (p.1, 0, u, v)) - Finf (sliceT w + (p.1, 0, u, v))) =
        fun w => Bi i p.1 w u v - Binf w u v := by
      funext w
      rw [sliceT_add, hF, hFinf]
    rw [hfun, norm_iteratedFDeriv_one] at h2
    have hd1 : DifferentiableAt ℝ (fun w => Bi i p.1 w u v) p.2 :=
      ((hiB p hp).clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const v)
    have hd2 : DifferentiableAt ℝ (fun w => Binf w u v) p.2 :=
      ((hBinf p hp).clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const v)
    rw [fderiv_fun_sub hd1 hd2] at h2
    rw [ChartFormula.fderiv_apply₂ (hiB p hp), ChartFormula.fderiv_apply₂ (hBinf p hp),
      ← sub_apply, ← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hl).trans h2)

end Jets

/-! ## The integrand child -/

section Integrand

/-- The `a`-th standard basis vector of `ℝ⁴` has norm one. -/
theorem norm_basisVec_le (a : Fin 4) : ‖(basisVec a : E4)‖ ≤ 1 := by
  simp [basisVec]

/-- The chart derivative of a slice. -/
theorem fderiv_slice_eq {f : ℝ × E4 → ℝ} {p : ℝ × E4} (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun v => f (p.1, v)) p.2 = (fderiv ℝ f p).comp sliceS := by
  have h : HasFDerivAt (fun v : E4 => (p.1, v)) sliceS p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have h' : HasFDerivAt (fun v => f (p.1, v)) ((fderiv ℝ f p).comp sliceS) p.2 :=
    hf.hasFDerivAt.comp p.2 h
  exact h'.fderiv

/-- The chart second derivative of a slice. -/
theorem iteratedFDeriv_two_slice_eq {f : ℝ × E4 → ℝ} {O : Set (ℝ × E4)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 f O) {p : ℝ × E4} (hp : p ∈ O) (u v : E4) :
    iteratedFDeriv ℝ 2 (fun w => f (p.1, w)) p.2 ![u, v] =
      iteratedFDeriv ℝ 2 f p ![sliceS u, sliceS v] := by
  have hp' : sliceS p.2 + (p.1, 0) ∈ O := by rw [sliceS_add]; exact hp
  have h := iteratedFDeriv_slice hO hf sliceS (p.1, 0) hp'
  have hfun : (fun w => f (p.1, w)) = fun w => f (sliceS w + (p.1, 0)) := by
    funext w
    rw [sliceS_add]
  rw [hfun, h, sliceS_add]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext m
  fin_cases m <;> rfl

/-- A bilinear difference bounded in norm is bounded on unit vectors. -/
theorem abs_bilin_sub_le (β β' : E4 →L[ℝ] E4 →L[ℝ] ℝ) {u v : E4} (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) : |β u v - β' u v| ≤ ‖β - β'‖ := by
  have h := (β - β').le_opNorm₂ u v
  rw [← Real.norm_eq_abs]
  calc ‖β u v - β' u v‖ = ‖(β - β') u v‖ := by simp
    _ ≤ ‖β - β'‖ * ‖u‖ * ‖v‖ := h
    _ ≤ ‖β - β'‖ * 1 * 1 := by gcongr
    _ = _ := by ring

/-- A positive bilinear form is injective. -/
theorem injective_of_pos {β : E4 →L[ℝ] E4 →L[ℝ] ℝ} (hpos : ∀ v : E4, v ≠ 0 → 0 < β v v) :
    Function.Injective β := by
  intro u₁ u₂ h12
  by_contra hne
  have h := hpos _ (sub_ne_zero.mpr hne)
  have h0 : β (u₁ - u₂) = 0 := by rw [map_sub, h12, sub_self]
  rw [h0] at h
  simp at h

/-- From an eventual property along `atTop ×ˢ 𝓝[K] z`, a relative neighbourhood. -/
theorem exists_nhdsWithin_of_eventually_prod {N : Type*} [TopologicalSpace N] {K : Set N}
    {z : N} {Pr : ℕ → N → Prop} (h : ∀ᶠ p in atTop ×ˢ 𝓝[K] z, Pr p.1 p.2) :
    ∃ V ∈ 𝓝[K] z, ∀ᶠ i in atTop, ∀ z' ∈ V, Pr i z' := by
  obtain ⟨pa, hpa, pb, hpb, hall⟩ := eventually_prod_iff.mp h
  exact ⟨{x | pb x}, hpb, hpa.mono fun i hi x hx => hall hi hx⟩

/-- **The integrand child** (`RowSliceChartIntegrandStatement`). -/
theorem rowSliceChartIntegrand {k : ℕ} : RowSliceChartIntegrandStatement.{u} E k := by
  intro hdim A X δ y hrows _ t hage P c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c η hη
  have hw := R.width_le
  have hwp := R.width_pos
  have hmd : c.MDifferentiable (𝓡 4) (𝓡 4) := mdifferentiable_of_mem_atlas hc
  have hcs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  obtain ⟨L, hLc, hK'L, hLU⟩ := exists_compact_between hK'c R.nbhd_open hK'
  set W := interior L with hWdef
  have hWo : IsOpen W := isOpen_interior
  have hLt : L ⊆ c.target := hLU.trans R.nbhd_subset
  have hWL : W ⊆ L := interior_subset
  have hWt : W ⊆ c.target := hWL.trans hLt
  have hWU : W ⊆ R.nbhd := hWL.trans hLU
  set B : Set (ℝ × E4) := Icc σ₀ σ₁ ×ˢ K' with hBdef
  have hBc : IsCompact B := isCompact_Icc.prod hK'c
  set O : Set (ℝ × E4) := Ioo (-R.width) R.width ×ˢ W with hOdef
  have hOo : IsOpen O := isOpen_Ioo.prod hWo
  have hBO : B ⊆ O := prod_mono (Icc_subset_Ioo h0 h1) hK'L
  have hBU : B ⊆ Ioo (-R.width) R.width ×ˢ R.nbhd := hBO.trans (prod_mono subset_rfl hWU)
  -- the late-row charts
  have hchart := R.strictMono.tendsto_atTop.eventually
    (P.eventually_chart_comp_symm (E := E) hc hLc hLt)
  have hΨ : ∀ᶠ i in atTop, ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞
      (P.chart (R.subsequence i) ∘ c.symm) W ∧ ∀ z ∈ W, Function.Injective
        (mfderiv (𝓡 4) 𝓘(ℝ, E) (P.chart (R.subsequence i) ∘ c.symm) z) := by
    filter_upwards [hchart] with i hi
    exact ⟨hi.2.2.2 W hWL hWo, fun z hz => hi.2.2.1 z (hWL hz)⟩
  -- the row coordinates in the chart
  set fR : Fin k → ℕ → ℝ × E4 → ℝ := fun a i p =>
    y (P.subsequence (R.subsequence i)) a (t (P.subsequence (R.subsequence i)) + p.1)
      (P.chart (R.subsequence i) (c.symm p.2)) with hfR
  set fL : Fin k → ℝ × E4 → ℝ := fun a p => R.coordinate a p.1 (c.symm p.2) with hfL
  have hfRs (a : Fin k) : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (fR a i) O := by
    filter_upwards [hΨ] with i hi
    have hy := (hrows.coordinate_heat_window hage (P.subsequence (R.subsequence i)) a
      (η := 1 / 2) le_rfl).1
    have hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × E4 => (t (P.subsequence (R.subsequence i)) + p.1,
          (P.chart (R.subsequence i) ∘ c.symm) p.2)) O :=
      (contMDiff_const.add contMDiff_fst).contMDiffOn.prodMk
        (hi.1.comp contMDiff_snd.contMDiffOn fun p hp => hp.2)
    have h := hy.comp hφ fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiffOn_iff_contDiffOn.mp h
  have hfLs (a : Fin k) : ContDiffOn ℝ ∞ (fL a) O :=
    (R.coordinate_smooth a).mono (prod_mono subset_rfl hWU)
  -- the metric coefficients
  set Bi : ℕ → ℝ → E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ := fun i σ =>
    pullbackMetricCoefficients ((X (P.subsequence (R.subsequence i))).data.S.base.metric
      (t (P.subsequence (R.subsequence i)) + σ)) (P.chart (R.subsequence i) ∘ c.symm)
    with hBi
  set Binf : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ := pullbackMetricCoefficients P.metric c.symm
    with hBinf
  have hBinfs : ContDiffOn ℝ ∞ Binf c.target :=
    contDiffOn_pullback_metric_coefficients P.metric c.open_target hcs
  have hBis : ∀ᶠ i in atTop, ∀ σ, ContDiffOn ℝ ∞ (Bi i σ) W := by
    filter_upwards [hΨ] with i hi σ
    exact contDiffOn_pullback_metric_coefficients _ hWo hi.1
  set O4 : Set (ℝ × E4 × E4 × E4) := Ioo (-1) 1 ×ˢ (W ×ˢ univ) with hO4
  have hO4o : IsOpen O4 := isOpen_Ioo.prod (hWo.prod isOpen_univ)
  have hFs : ∀ᶠ i in atTop, ContDiffOn ℝ 1
      (rowMetricCoord (X (P.subsequence (R.subsequence i))).data.S.base.metric
        (t (P.subsequence (R.subsequence i))) (P.chart (R.subsequence i)) c) O4 := by
    filter_upwards [hΨ] with i hi
    let n := P.subsequence (R.subsequence i)
    have hJ := ChartScalar.contDiffOn_joint_pullbackMetricCoefficients
      (X n).data.isSolution.smoothMetric isOpen_Ioo (hrows.Ioo_subset_regular hage n) hWo hi.1
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × E4 × E4 × E4 => (t n + q.1, q.2.1)) O4 :=
      ((contDiff_const.add contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
    have hm2 : MapsTo (fun q : ℝ × E4 × E4 × E4 => (t n + q.1, q.2.1)) O4
        (Ioo (t n - 1) (t n + 1) ×ˢ W) := fun q hq =>
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2.1⟩
    have h1 := (hJ.comp hmap hm2).clm_apply
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O4))
    have h2 := h1.clm_apply
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O4))
    exact (h2.congr fun q _ => rfl).of_le (by simp)
  have hF₀ : ContDiffOn ℝ 1 (limitMetricCoord P.metric c) O4 := by
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × E4 × E4 × E4 => q.2.1) O4 :=
      (contDiff_fst.comp contDiff_snd).contDiffOn
    have h1 := (hBinfs.comp hmap fun q hq => hWt hq.2.1).clm_apply
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O4))
    have h2 := h1.clm_apply
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O4))
    exact (h2.congr fun q _ => rfl).of_le (by simp)
  obtain ⟨hG0, hG1⟩ := uconv_coeff_derivs (Bi := Bi) (Binf := Binf) (fun _ _ => rfl)
    (fun _ => rfl) hO4o hFs hF₀ (R.metric_converges K' hK' hK'c 1) (D := B)
    (fun p hp u v hu hv => ⟨⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2,
      mem_closedBall_zero_iff.mpr hu, mem_closedBall_zero_iff.mpr hv⟩,
      ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hK'L hp.2, mem_univ _⟩)
    (by filter_upwards [hBis] with i hi p hp
        exact ((hi p.1).contDiffAt (hWo.mem_nhds (hK'L hp.2))).differentiableAt (by simp))
    (fun p hp => (hBinfs.contDiffAt (c.open_target.mem_nhds (hWt (hK'L hp.2)))).differentiableAt
      (by simp))
  -- spatial derivatives of the coordinates
  have hD12 (a : Fin k) := uconv_slice_derivs hOo hBO
    ((hfRs a).mono fun i hi => hi.of_le (by simp)) ((hfLs a).of_le (by simp))
    ((R.coordinate_converges a) B hBc hBU 2)
  -- continuity of the limit data on `B`
  have hBt : ∀ p ∈ B, p.2 ∈ c.target := fun p hp => hWt (hK'L hp.2)
  have hC0 : ContinuousOn (fun p : ℝ × E4 => Binf p.2) B :=
    hBinfs.continuousOn.comp continuous_snd.continuousOn fun p hp => hBt p hp
  have hC1 : ContinuousOn (fun p : ℝ × E4 => fderiv ℝ Binf p.2) B :=
    (hBinfs.continuousOn_fderiv_of_isOpen c.open_target (by simp)).comp
      continuous_snd.continuousOn fun p hp => hBt p hp
  have hfLd (a : Fin k) (p : ℝ × E4) (hp : p ∈ O) : DifferentiableAt ℝ (fL a) p :=
    ((hfLs a).contDiffAt (hOo.mem_nhds hp)).differentiableAt (by simp)
  have hC2 (a : Fin k) : ContinuousOn
      (fun p : ℝ × E4 => fderiv ℝ (fun v => fL a (p.1, v)) p.2) B := by
    refine ContinuousOn.congr (f := fun p => (fderiv ℝ (fL a) p).comp sliceS) ?_
      fun p hp => fderiv_slice_eq (hfLd a p (hBO hp))
    exact (((hfLs a).continuousOn_fderiv_of_isOpen hOo (by simp)).mono hBO).clm_comp
      continuousOn_const
  have hC3 : ∀ a : Fin k, ContinuousOn (iteratedFDeriv ℝ 2 (fL a)) O := fun a =>
    ((hfLs a).continuousOn_iteratedFDerivWithin (m := 2) (by simp) hOo.uniqueDiffOn).congr
      fun p hp => (iteratedFDerivWithin_of_isOpen 2 hOo hp).symm
  -- convergence of the chart jets
  have hJet (a : Fin k) (q₀ : ℝ × E4) (hq₀ : q₀ ∈ B) :
      Tendsto (fun p : ℕ × (ℝ × E4) =>
        coordJet (Bi p.1 p.2.1) (fun v => fR a p.1 (p.2.1, v)) p.2.2) (atTop ×ˢ 𝓝[B] q₀)
        (𝓝 (coordJet Binf (fun v => fL a (q₀.1, v)) q₀.2)) ∧
      ContinuousWithinAt (fun p : ℝ × E4 => coordJet Binf (fun v => fL a (p.1, v)) p.2)
        B q₀ := by
    have T1 (a' b' : Fin 4) := tendsto_prod_nhdsWithin_of_uniform
      (F := fun i (p : ℝ × E4) => Bi i p.1 p.2 (basisVec a') (basisVec b'))
      (f := fun p => Binf p.2 (basisVec a') (basisVec b')) (fun ε hε => (hG0 ε hε).mono
        fun i hi p hp => by
          rw [Real.dist_eq]
          exact (abs_bilin_sub_le _ _ (norm_basisVec_le a') (norm_basisVec_le b')).trans
            (hi p hp))
      ((((hC0.clm_apply continuousOn_const).clm_apply continuousOn_const)) q₀ hq₀)
    have T2 (l a' b' : Fin 4) := tendsto_prod_nhdsWithin_of_uniform
      (F := fun i (p : ℝ × E4) => fderiv ℝ (Bi i p.1) p.2 (basisVec l) (basisVec a')
        (basisVec b'))
      (f := fun p => fderiv ℝ Binf p.2 (basisVec l) (basisVec a') (basisVec b'))
      (fun ε hε => (hG1 ε hε).mono fun i hi p hp => by
          rw [Real.dist_eq]
          exact hi p hp _ _ _ (norm_basisVec_le l) (norm_basisVec_le a')
            (norm_basisVec_le b'))
      ((((hC1.clm_apply continuousOn_const).clm_apply continuousOn_const).clm_apply
        continuousOn_const) q₀ hq₀)
    have T3 (a' : Fin 4) := tendsto_prod_nhdsWithin_of_uniform
      (F := fun i (p : ℝ × E4) => fderiv ℝ (fun v => fR a i (p.1, v)) p.2 (basisVec a'))
      (f := fun p => fderiv ℝ (fun v => fL a (p.1, v)) p.2 (basisVec a'))
      (fun ε hε => ((hD12 a).1 ε hε).mono fun i hi p hp => by
          rw [Real.dist_eq, ← sub_apply, ← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            ((mul_le_of_le_one_right (norm_nonneg _) (norm_basisVec_le a')).trans (hi p hp)))
      (((hC2 a).clm_apply continuousOn_const) q₀ hq₀)
    have hC4 (a' b' : Fin 4) : ContinuousOn (fun p : ℝ × E4 =>
        iteratedFDeriv ℝ 2 (fun v => fL a (p.1, v)) p.2 ![basisVec a', basisVec b']) B := by
      refine ContinuousOn.congr (f := fun p => iteratedFDeriv ℝ 2 (fL a) p
        ![sliceS (basisVec a'), sliceS (basisVec b')]) ?_ fun p hp =>
          iteratedFDeriv_two_slice_eq hOo ((hfLs a).of_le (by simp)) (hBO hp) _ _
      exact (continuous_eval_const _).comp_continuousOn ((hC3 a).mono hBO)
    have T4 (a' b' : Fin 4) := tendsto_prod_nhdsWithin_of_uniform
      (F := fun i (p : ℝ × E4) =>
        iteratedFDeriv ℝ 2 (fun v => fR a i (p.1, v)) p.2 ![basisVec a', basisVec b'])
      (f := fun p => iteratedFDeriv ℝ 2 (fun v => fL a (p.1, v)) p.2
        ![basisVec a', basisVec b'])
      (fun ε hε => ((hD12 a).2 ε hε).mono fun i hi p hp => by
          rw [Real.dist_eq, ← sub_apply, ← Real.norm_eq_abs]
          refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
          refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hi p hp)
          rw [Fin.prod_univ_two]
          exact (mul_le_mul (norm_basisVec_le a') (norm_basisVec_le b') (norm_nonneg _)
            zero_le_one).trans (by norm_num))
      ((hC4 a' b') q₀ hq₀)
    refine ⟨?_, ?_⟩
    · unfold coordJet
      refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_))
      · exact tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => T1 p q
      · exact tendsto_pi_nhds.2 fun l => tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2
          fun q => T2 l p q
      · exact tendsto_pi_nhds.2 T3
      · exact tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => T4 p q
    · unfold coordJet
      refine ContinuousWithinAt.prodMk ?_
        (ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ ?_))
      · exact continuousWithinAt_pi.2 fun p => continuousWithinAt_pi.2 fun q =>
          (((hC0.clm_apply continuousOn_const).clm_apply continuousOn_const)) q₀ hq₀
      · exact continuousWithinAt_pi.2 fun l => continuousWithinAt_pi.2 fun p =>
          continuousWithinAt_pi.2 fun q => ((((hC1.clm_apply continuousOn_const).clm_apply
            continuousOn_const).clm_apply continuousOn_const) q₀ hq₀)
      · exact continuousWithinAt_pi.2 fun p => ((hC2 a).clm_apply continuousOn_const) q₀ hq₀
      · exact continuousWithinAt_pi.2 fun p => continuousWithinAt_pi.2 fun q =>
          (hC4 p q) q₀ hq₀
  -- band and smoothness of the row coordinates at window times
  have hband (n : ℕ) (σ : ℝ) (hσ : σ ∈ Ioo (-R.width) R.width) :
      t n + σ ∈ Icc (splittingStart (X n).time (δ n) 1) (splittingEnd (X n).time (δ n) 1) := by
    obtain ⟨-, h2, h3, h4, h5⟩ := hrows.time_bounds hage n
    constructor <;> linarith [hσ.1, hσ.2]
  have hrowsm (n : ℕ) (a : Fin k) (σ : ℝ) (hσ : σ ∈ Ioo (-R.width) R.width) :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y n a (t n + σ)) :=
    splitting_component_contMDiff ((hrows.split n).smooth a) (hband n σ hσ)
  -- the limit coordinates have smooth global germs
  have hUo : IsOpen (c.symm '' R.nbhd) :=
    c.symm.isOpen_image_of_subset_source R.nbhd_open
      (by rw [c.symm_source]; exact R.nbhd_subset)
  have hlimsm (a : Fin k) (σ : ℝ) (hσ : σ ∈ Ioo (-R.width) R.width) :
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (R.coordinate a σ) (c.symm '' R.nbhd) := by
    have h := contMDiffOn_uncurry_of_chart hc R.nbhd_subset (R.coordinate_smooth a)
    exact h.comp (contMDiffOn_const.prodMk contMDiffOn_id) fun x hx => ⟨hσ, hx⟩
  have hgerm (a : Fin k) (p : ℝ × E4) (hp : p ∈ B) : ∃ F : P.Limit → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F ∧ F =ᶠ[𝓝 (c.symm p.2)] R.coordinate a p.1 ∧
      (fun v => F (c.symm v)) =ᶠ[𝓝 p.2] fun v => fL a (p.1, v) := by
    obtain ⟨F, hF, hFe⟩ := exists_smooth_germ hUo ⟨p.2, hK' hp.2, rfl⟩
      (hlimsm a p.1 (Icc_subset_Ioo h0 h1 hp.1))
    exact ⟨F, hF, hFe, (c.continuousAt_symm (hBt p hp)).eventually hFe⟩
  -- the Hessian through the charts
  have _ : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have _ : NeZero (Module.finrank ℝ E4) := ⟨by simp⟩
  have hfr : Module.finrank ℝ E4 = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hdim]
  have hdetL (p : ℝ × E4) (hp : p ∈ B) (Y : E4 → ℝ) : (coordJet Binf Y p.2).1.det ≠ 0 :=
    coordJet_det_ne_zero fun v hv => pullbackMetricCoefficients_pos P.metric
      (hmd.symm.mfderiv_injective (hBt p hp)) hv
  have hHrow (a : Fin k) : ∀ᶠ i in atTop, ∀ p ∈ B,
      (X (P.subsequence (R.subsequence i))).coordinateHessianIntegrand
        (y (P.subsequence (R.subsequence i))) a (t (P.subsequence (R.subsequence i)) + p.1)
        (P.chart (R.subsequence i) (c.symm p.2)) =
      jetHessNormSq (coordJet (Bi i p.1) (fun v => fR a i (p.1, v)) p.2) := by
    filter_upwards [hΨ] with i hi p hp
    have hz := hK'L hp.2
    exact sliceChartHessianFormula (X (P.subsequence (R.subsequence i))).data.M _ 4
      (P.chart (R.subsequence i) ∘ c.symm) _ p.2 hdim.symm
      (hi.1.contMDiffAt (hWo.mem_nhds hz)) (hrowsm _ a p.1 (Icc_subset_Ioo h0 h1 hp.1))
      (coordJet_det_ne_zero fun v hv => pullbackMetricCoefficients_pos _ (hi.2 _ hz) hv)
  have hHlim (a : Fin k) (p : ℝ × E4) (hp : p ∈ B) :
      R.hessianDefect a p.1 (c.symm p.2) =
        jetHessNormSq (coordJet Binf (fun v => fL a (p.1, v)) p.2) := by
    obtain ⟨F, hF, hFe, hFe'⟩ := hgerm a p hp
    have h := sliceChartHessianFormula (E := E4) P.Limit P.metric 4 c.symm F p.2
      finrank_euclideanSpace_fin.symm (hcs.contMDiffAt (c.open_target.mem_nhds (hBt p hp)))
      hF (hdetL p hp _)
    unfold RowSliceWindow.hessianDefect
    rw [← hessTensorAt_congr_of_eventuallyEq P.metric hFe, h, coordJet_congr _ hFe']
  have hHall (a : Fin k) : ∀ᶠ i in atTop, ∀ p ∈ B,
      |(X (P.subsequence (R.subsequence i))).coordinateHessianIntegrand
        (y (P.subsequence (R.subsequence i))) a (t (P.subsequence (R.subsequence i)) + p.1)
        (P.chart (R.subsequence i) (c.symm p.2)) - R.hessianDefect a p.1 (c.symm p.2)| ≤
        η := by
    refine eventually_forall_of_local_within hBc fun q₀ hq₀ => ?_
    obtain ⟨hT, hCw⟩ := hJet a q₀ hq₀
    have h1 := tendsto_jetHessNormSq hT (hdetL q₀ hq₀ _)
    have h2 := (tendsto_jetHessNormSq hCw.tendsto (hdetL q₀ hq₀ _)).comp
      (tendsto_snd (f := (atTop : Filter ℕ)))
    refine exists_nhdsWithin_of_eventually_prod ?_
    filter_upwards [eventually_abs_sub_le_of_tendsto h1 h2 hη,
      (hHrow a).prod_mk (eventually_mem_nhdsWithin (s := B) (a := q₀))] with p hp1 hp2
    rw [hp2.1 p.2 hp2.2, hHlim a p.2 hp2.2]
    exact hp1
  -- the Gram entries through the charts
  have hGrow (a b : Fin k) : ∀ᶠ i in atTop, ∀ p ∈ B,
      (X (P.subsequence (R.subsequence i))).coordinateGramIntegrand
        (y (P.subsequence (R.subsequence i))) a b (t (P.subsequence (R.subsequence i)) + p.1)
        (P.chart (R.subsequence i) (c.symm p.2)) =
      |gramOfForm (Bi i p.1 p.2) (fderiv ℝ (fun v => fR a i (p.1, v)) p.2)
        (fderiv ℝ (fun v => fR b i (p.1, v)) p.2) - (if a = b then 1 else 0)| := by
    filter_upwards [hΨ] with i hi p hp
    have hz := hK'L hp.2
    have hσ := Icc_subset_Ioo h0 h1 hp.1
    have hΨz : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E) (P.chart (R.subsequence i) ∘ c.symm) p.2 :=
      (hi.1.contMDiffAt (hWo.mem_nhds hz)).mdifferentiableAt (by simp)
    have hfd (a' : Fin k) := hasMFDerivAt_iff_hasFDerivAt.mp
      (((hrowsm (P.subsequence (R.subsequence i)) a' p.1 hσ).contMDiffAt.mdifferentiableAt
        (by simp)).hasMFDerivAt.comp p.2 hΨz.hasMFDerivAt)
    have hR : Bi i p.1 p.2 ∈
        range ((↑) : (E4 ≃L[ℝ] (E4 →L[ℝ] ℝ)) → E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
      exists_equiv_of_injective _ (injective_of_pos fun v hv =>
        pullbackMetricCoefficients_pos _ (hi.2 _ hz) hv)
    unfold ClosedUnitRicciSource.coordinateGramIntegrand
    rw [show fderiv ℝ (fun v => fR a i (p.1, v)) p.2 = _ from
        fderiv_eq_of_hasFDerivAt_euclid (hfd a),
      show fderiv ℝ (fun v => fR b i (p.1, v)) p.2 = _ from
        fderiv_eq_of_hasFDerivAt_euclid (hfd b)]
    congr 2
    exact gram_eq_gramOfForm hfr
      (((X (P.subsequence (R.subsequence i))).data.S.base.metric
        (t (P.subsequence (R.subsequence i)) + p.1)).inner
        (P.chart (R.subsequence i) (c.symm p.2)) : E →L[ℝ] E →L[ℝ] ℝ)
      (mfderiv (𝓡 4) 𝓘(ℝ, E) (P.chart (R.subsequence i) ∘ c.symm) p.2 : E4 →L[ℝ] E)
      (la := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (y (P.subsequence (R.subsequence i)) a
          (t (P.subsequence (R.subsequence i)) + p.1))
          (P.chart (R.subsequence i) (c.symm p.2)) : E →L[ℝ] ℝ))
      (lb := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (y (P.subsequence (R.subsequence i)) b
          (t (P.subsequence (R.subsequence i)) + p.1))
          (P.chart (R.subsequence i) (c.symm p.2)) : E →L[ℝ] ℝ))
      (fun v => inner_gradientFun _ _ _ v) (fun v => inner_gradientFun _ _ _ v) hR
  have hGlim (a b : Fin k) (p : ℝ × E4) (hp : p ∈ B) :
      R.gramDefect a b p.1 (c.symm p.2) =
        |gramOfForm (Binf p.2) (fderiv ℝ (fun v => fL a (p.1, v)) p.2)
          (fderiv ℝ (fun v => fL b (p.1, v)) p.2) - (if a = b then 1 else 0)| := by
    obtain ⟨Fa, hFa, hFae, hFae'⟩ := hgerm a p hp
    obtain ⟨Fb, hFb, hFbe, hFbe'⟩ := hgerm b p hp
    have hzt := hBt p hp
    have hcz : MDifferentiableAt (𝓡 4) (𝓡 4) c.symm p.2 := hmd.mdifferentiableAt_symm hzt
    have hD (F : P.Limit → ℝ) (hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F) :
        fderiv ℝ (fun v => F (c.symm v)) p.2 =
          (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) F (c.symm p.2) : E4 →L[ℝ] ℝ).comp
            (mfderiv (𝓡 4) (𝓡 4) c.symm p.2 : E4 →L[ℝ] E4) :=
      fderiv_eq_of_hasFDerivAt_euclid (hasMFDerivAt_iff_hasFDerivAt.mp
        ((hF.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp p.2 hcz.hasMFDerivAt))
    have hR : Binf p.2 ∈ range ((↑) : (E4 ≃L[ℝ] (E4 →L[ℝ] ℝ)) → E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
      exists_equiv_of_injective _ (injective_of_pos fun v hv =>
        pullbackMetricCoefficients_pos _ (hmd.symm.mfderiv_injective hzt) hv)
    have ga : gradientFun P.metric (R.coordinate a p.1) (c.symm p.2) =
        gradientFun P.metric Fa (c.symm p.2) :=
      gradFun_congr_of_eventuallyEq P.metric hFae.symm
    have gb : gradientFun P.metric (R.coordinate b p.1) (c.symm p.2) =
        gradientFun P.metric Fb (c.symm p.2) :=
      gradFun_congr_of_eventuallyEq P.metric hFbe.symm
    unfold RowSliceWindow.gramDefect
    rw [← hFae'.fderiv_eq, ← hFbe'.fderiv_eq, hD Fa hFa, hD Fb hFb, ga, gb]
    congr 2
    exact gram_eq_gramOfForm rfl (P.metric.inner (c.symm p.2) : E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (mfderiv (𝓡 4) (𝓡 4) c.symm p.2 : E4 →L[ℝ] E4)
      (la := (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) Fa (c.symm p.2) : E4 →L[ℝ] ℝ))
      (lb := (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) Fb (c.symm p.2) : E4 →L[ℝ] ℝ))
      (fun v => inner_gradientFun _ _ _ v) (fun v => inner_gradientFun _ _ _ v) hR
  have hGall (a b : Fin k) : ∀ᶠ i in atTop, ∀ p ∈ B,
      |(X (P.subsequence (R.subsequence i))).coordinateGramIntegrand
        (y (P.subsequence (R.subsequence i))) a b (t (P.subsequence (R.subsequence i)) + p.1)
        (P.chart (R.subsequence i) (c.symm p.2)) - R.gramDefect a b p.1 (c.symm p.2)| ≤
        η := by
    refine eventually_forall_of_local_within hBc fun q₀ hq₀ => ?_
    have hzt := hBt q₀ hq₀
    obtain ⟨eL, heL⟩ := exists_equiv_of_injective (Binf q₀.2) (injective_of_pos fun v hv =>
      pullbackMetricCoefficients_pos _ (hmd.symm.mfderiv_injective hzt) hv)
    have hc := continuousAt_gramOfForm eL (fderiv ℝ (fun v => fL a (q₀.1, v)) q₀.2)
      (fderiv ℝ (fun v => fL b (q₀.1, v)) q₀.2)
    rw [heL] at hc
    have hGT := tendsto_prod_nhdsWithin_of_uniform (F := fun i (p : ℝ × E4) => Bi i p.1 p.2)
      (f := fun p => Binf p.2) (fun ε hε => (hG0 ε hε).mono fun i hi p hp => by
        rw [dist_eq_norm]; exact hi p hp) (hC0 q₀ hq₀)
    have hlT (a' : Fin k) := tendsto_prod_nhdsWithin_of_uniform
      (F := fun i (p : ℝ × E4) => fderiv ℝ (fun v => fR a' i (p.1, v)) p.2)
      (f := fun p => fderiv ℝ (fun v => fL a' (p.1, v)) p.2)
      (fun ε hε => ((hD12 a').1 ε hε).mono fun i hi p hp => by
        rw [dist_eq_norm]; exact hi p hp) (hC2 a' q₀ hq₀)
    have h1 := ((hc.tendsto.comp (hGT.prodMk_nhds ((hlT a).prodMk_nhds (hlT b)))).sub_const
      (if a = b then (1 : ℝ) else 0)).abs
    have h2 := (((hc.tendsto.comp ((hC0 q₀ hq₀).tendsto.prodMk_nhds
      (((hC2 a) q₀ hq₀).tendsto.prodMk_nhds ((hC2 b) q₀ hq₀).tendsto))).sub_const
      (if a = b then (1 : ℝ) else 0)).abs).comp (tendsto_snd (f := (atTop : Filter ℕ)))
    refine exists_nhdsWithin_of_eventually_prod ?_
    filter_upwards [eventually_abs_sub_le_of_tendsto h1 h2 hη,
      (hGrow a b).prod_mk (eventually_mem_nhdsWithin (s := B) (a := q₀))] with p hp1 hp2
    rw [hp2.1 p.2 hp2.2, hGlim a b p.2 hp2.2]
    exact hp1
  filter_upwards [eventually_all.mpr hHall,
    eventually_all.mpr fun a => eventually_all.mpr (hGall a)] with i hH hG σ hσ x hx
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨fun a => hH a (σ, z) ⟨hσ, hz⟩, fun a b => hG a b (σ, z) ⟨hσ, hz⟩⟩

end Integrand

end RowSliceChart
end RicciFlow.Bamler.Structure

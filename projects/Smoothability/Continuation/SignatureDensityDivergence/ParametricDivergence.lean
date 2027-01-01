import Continuation.DiracRadialDensity.WeightedEuler
import Continuation.DiracRadialDensity.ChartDensityComparison
import Continuation.DiracParametricVolume.JacobianDensity
import Continuation.SignatureDensityDivergence.CoordinateTrace

/-! Radial divergence in the original metric and actual parameter coordinates. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open TauCeti TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def preferredChart (a : M) : OpenPartialHomeomorph M E where
  toPartialEquiv := extChartAt I a
  open_source := isOpen_extChartAt_source a
  open_target := isOpen_extChartAt_target a
  continuousOn_toFun := continuousOn_extChartAt a
  continuousOn_invFun := continuousOn_extChartAt_symm a

private def coordinateChange (Φ : OpenPartialHomeomorph E M) (a : M) :
    OpenPartialHomeomorph E E := Φ.trans (preferredChart (I := I) a)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
private theorem coordinateChange_mem_source (Φ : OpenPartialHomeomorph E M)
    (a : M) {x : E} (hx : x ∈ Φ.source) (hc : Φ x ∈ (chartAt H a).source) :
    x ∈ (coordinateChange (I := I) Φ a).source := by
  change x ∈ Φ.source ∧ Φ x ∈ (extChartAt I a).source
  exact ⟨hx, by simpa only [extChartAt_source] using hc⟩

omit [FiniteDimensional ℝ E] in
private theorem coordinateChange_contDiffAt (Φ : OpenPartialHomeomorph E M)
    (a : M) {x : E} (hx : x ∈ Φ.source) (hc : Φ x ∈ (chartAt H a).source)
    (hΦ : ContMDiffOn 𝓘(ℝ, E) I 2 Φ Φ.source) :
    ContDiffAt ℝ 2 (coordinateChange (I := I) Φ a) x := by
  exact ((contMDiffAt_extChartAt' (I := I) (n := 2) hc).comp x
    (hΦ.contMDiffAt (Φ.open_source.mem_nhds hx))).contDiffAt

omit [FiniteDimensional ℝ E] in
private theorem coordinateChange_symm_differentiableAt (Φ : OpenPartialHomeomorph E M)
    (a : M) {x : E} (hx : x ∈ Φ.source) (hc : Φ x ∈ (chartAt H a).source)
    (hΦ : ContMDiffOn I 𝓘(ℝ, E) 1 Φ.symm Φ.target) :
    DifferentiableAt ℝ (coordinateChange (I := I) Φ a).symm
      (coordinateChange (I := I) Φ a x) := by
  have hc' : Φ x ∈ (extChartAt I a).source := by
    simpa only [extChartAt_source] using hc
  have hi := ((contMDiffOn_extChartAt_symm (I := I) (n := 1) a).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds ((extChartAt I a).map_source hc')))
  have hf : ContMDiffAt I 𝓘(ℝ, E) 1 Φ.symm
      ((extChartAt I a).symm (extChartAt I a (Φ x))) := by
    rw [(extChartAt I a).left_inv hc']
    exact hΦ.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hx))
  exact (hf.comp _ hi).contDiffAt.differentiableAt one_ne_zero

omit [FiniteDimensional ℝ E] in
private theorem coordinate_radial_value (Φ : OpenPartialHomeomorph E M) (a : M)
    {x : E} (hc : Φ x ∈ (chartAt H a).source)
    (hΦ : MDifferentiableAt 𝓘(ℝ, E) I Φ x)
    (Y : ∀ y : M, TangentSpace I y)
    (hY : Y (Φ x) = mfderiv 𝓘(ℝ, E) I Φ x x) :
    ((trivializationAt E (TangentSpace I) a)
      (TotalSpace.mk' E (Φ x) (Y (Φ x)))).2 =
        fderiv ℝ (coordinateChange (I := I) Φ a) x x := by
  have hb : Φ x ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hc
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb,
    TangentBundle.continuousLinearMapAt_trivializationAt hc, hY]
  have h := mfderiv_comp x (mdifferentiableAt_extChartAt (I := I) hc) hΦ
  rw [mfderiv_eq_fderiv] at h
  exact (congrArg (fun L : E →L[ℝ] E => L x) h).symm

omit [FiniteDimensional ℝ E] in
private theorem coordinate_radial_eventually (Φ : OpenPartialHomeomorph E M) (a : M)
    {x : E} (hx : x ∈ Φ.source) (hc : Φ x ∈ (chartAt H a).source)
    (hΦ : ContMDiffOn 𝓘(ℝ, E) I 2 Φ Φ.source)
    (Y : ∀ y : M, TangentSpace I y)
    (hY : ∀ w ∈ Φ.source, Y (Φ w) = mfderiv 𝓘(ℝ, E) I Φ w w) :
    (fun y => ((trivializationAt E (TangentSpace I) a) (TotalSpace.mk' E y (Y y))).2)
      =ᶠ[𝓝 (Φ x)]
        (fun y => fderiv ℝ (coordinateChange (I := I) Φ a) (Φ.symm y) (Φ.symm y)) := by
  filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hx),
    (chartAt H a).open_source.mem_nhds hc] with y hy hya
  have hw := Φ.symm.map_source hy
  have hca : Φ (Φ.symm y) ∈ (chartAt H a).source := by rwa [Φ.right_inv hy]
  have hh := coordinate_radial_value Φ a hca
    ((hΦ.contMDiffAt (Φ.open_source.mem_nhds hw)).mdifferentiableAt (by norm_num))
    Y (hY (Φ.symm y) hw)
  exact (congrArg (fun z => ((trivializationAt E (TangentSpace I) a)
    (TotalSpace.mk' E z (Y z))).2) (Φ.right_inv hy).symm).trans hh

omit [FiniteDimensional ℝ E] in
private theorem mdifferentiableAt_radial_field (Φ : OpenPartialHomeomorph E M) (a : M)
    {x : E} (hx : x ∈ Φ.source) (hc : Φ x ∈ (chartAt H a).source)
    (hΦ : ContMDiffOn 𝓘(ℝ, E) I 2 Φ Φ.source)
    (hinv : ContMDiffOn I 𝓘(ℝ, E) 1 Φ.symm Φ.target)
    (Y : ∀ y : M, TangentSpace I y)
    (hY : ∀ w ∈ Φ.source, Y (Φ w) = mfderiv 𝓘(ℝ, E) I Φ w w) :
    MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (Y y)) (Φ x) := by
  let e := trivializationAt E (TangentSpace I) a
  have hb : Φ x ∈ e.baseSet := by
    dsimp only [e]
    simpa only [TangentBundle.trivializationAt_baseSet] using hc
  apply (e.mdifferentiableAt_section_iff I Y hb).2
  have hf : DifferentiableAt ℝ (fun w => fderiv ℝ (coordinateChange (I := I) Φ a) w w)
      (Φ.symm (Φ x)) := by
    rw [Φ.left_inv hx]
    exact (coordinateChange_contDiffAt Φ a hx hc hΦ).hasFDerivAt_fderiv_apply_self.differentiableAt
  have hi := (hinv.contMDiffAt
    (Φ.open_target.mem_nhds (Φ.map_source hx))).mdifferentiableAt one_ne_zero
  exact (hf.comp_mdifferentiableAt hi).congr_of_eventuallyEq
    (coordinate_radial_eventually Φ a hx hc hΦ Y hY)

/-- A field that is radial in the actual parameterization has the original density-divergence
identity. Its section differentiability is derived from the two given coordinate maps. -/
theorem paramDensity_mul_divergence_of_radial (g : SmoothRiemannianMetric I M)
    (Φ : OpenPartialHomeomorph E M)
    (hΦ : ContMDiffOn 𝓘(ℝ, E) I 2 Φ Φ.source)
    (hinv : ContMDiffOn I 𝓘(ℝ, E) 1 Φ.symm Φ.target)
    (Y : ∀ y : M, TangentSpace I y)
    (hY : ∀ w ∈ Φ.source, Y (Φ w) = mfderiv 𝓘(ℝ, E) I Φ w w)
    {x : E} (hx : x ∈ Φ.source) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    paramDensity g Φ x * divergence I Y (Φ x) =
      (Module.finrank ℝ E : ℝ) * paramDensity g Φ x +
        fderiv ℝ (paramDensity g Φ) x x := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  let a := Φ x
  let e := coordinateChange (I := I) Φ a
  let χ := extChartAt I a
  let σ := chartVolumeDensity (I := I) a ∘ χ.symm
  let J := fun w => |(fderiv ℝ e w).det|
  let κ := |(Module.finBasis ℝ E).det (chartModelBasis E)|
  let δ := paramDensity g Φ
  have hc : Φ x ∈ (chartAt H a).source := mem_chart_source H a
  have hxχ : Φ x ∈ χ.source := by
    dsimp only [χ]
    simpa only [extChartAt_source] using hc
  have hxe : x ∈ e.source := coordinateChange_mem_source Φ a hx hc
  have he : ContDiffAt ℝ 2 e x := coordinateChange_contDiffAt Φ a hx hc hΦ
  have hei : DifferentiableAt ℝ e.symm (e x) :=
    coordinateChange_symm_differentiableAt Φ a hx hc hinv
  have hInv := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) a).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds (χ.map_source hxχ))).mdifferentiableAt
      (by simp)
  have hσ : DifferentiableAt ℝ σ (e x) := by
    have hd : MDifferentiableAt I 𝓘(ℝ) (chartVolumeDensity (I := I) a)
        (χ.symm (χ (Φ x))) := by
      rw [χ.left_inv hxχ]
      exact ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) a).contMDiffAt
        ((chartAt H a).open_source.mem_nhds hc)).mdifferentiableAt (by simp)
    exact (hd.comp _ hInv).differentiableAt
  have hσval : σ (e x) = chartVolumeDensity (I := I) a (Φ x) :=
    congrArg (chartVolumeDensity (I := I) a) (χ.left_inv hxχ)
  have hcoord := coordinate_radial_eventually Φ a hx hc hΦ Y hY
  have hmap : Tendsto χ.symm (𝓝 (e x)) (𝓝 (Φ x)) := by
    have hh := hInv.continuousAt
    change Tendsto χ.symm (𝓝 (χ (Φ x))) (𝓝 (χ.symm (χ (Φ x)))) at hh
    rwa [χ.left_inv hxχ] at hh
  have hweighted :
      (fun z => σ z • ((trivializationAt E (TangentSpace I) a)
        (TotalSpace.mk' E (χ.symm z) (Y (χ.symm z)))).2)
        =ᶠ[𝓝 (e x)] (fun z => σ z • fderiv ℝ e (e.symm z) (e.symm z)) := by
    filter_upwards [hcoord.comp_tendsto hmap] with z hz
    exact congrArg (fun v : E => σ z • v) hz
  have hb : Φ x ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hc
  have hdiv := TauCeti.chartVolumeDensity_mul_divergence_eq_trace_fderiv a (Φ x) hb
    BoundarylessManifold.isInteriorPoint Y (mdifferentiableAt_radial_field Φ a hx hc hΦ hinv Y hY)
  change chartVolumeDensity (I := I) a (Φ x) * divergence I Y (Φ x) =
    LinearMap.trace ℝ E (fderiv ℝ (fun z => σ z •
      ((trivializationAt E (TangentSpace I) a)
        (TotalSpace.mk' E (χ.symm z) (Y (χ.symm z)))).2) (e x)).toLinearMap at hdiv
  rw [hweighted.fderiv_eq] at hdiv
  have heq : δ =ᶠ[𝓝 x] (fun w => κ * (J w * σ (e w))) := by
    filter_upwards [e.open_source.mem_nhds hxe] with w hw
    change w ∈ Φ.source ∧ Φ w ∈ (extChartAt I a).source at hw
    have hwc : Φ w ∈ (chartAt H a).source := by
      simpa only [extChartAt_source] using hw.2
    have hwd := (hΦ.contMDiffAt (Φ.open_source.mem_nhds hw.1)).mdifferentiableAt
      (by norm_num)
    have hh := paramDensity_eq_abs_det_mul_chartDensity_of_mdifferentiableAt
      g Φ hwd a (by simpa only [TangentBundle.trivializationAt_baseSet] using hwc)
    rw [chartDensity_eq_basis_det_mul_chartVolumeDensity g a (Φ w) hwc] at hh
    change δ w = J w * (κ * chartVolumeDensity (I := I) a (Φ w)) at hh
    have hwσ : σ (e w) = chartVolumeDensity (I := I) a (Φ w) :=
      congrArg (chartVolumeDensity (I := I) a) (χ.left_inv hw.2)
    rw [hh, hwσ]
    ring
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse'
    (fderiv ℝ e x) (fderiv ℝ e.symm (e x))
    (e.fderiv_comp_fderiv_symm hxe (he.differentiableAt (by norm_num)) hei)
    (e.fderiv_symm_comp_fderiv hxe (he.differentiableAt (by norm_num)) hei)
  have hn : (fderiv ℝ e x).det ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have hdet : DifferentiableAt ℝ (fun L : E →L[ℝ] E => |L.det|) (fderiv ℝ e x) :=
    (((ContinuousLinearMap.contDiff_det (E := E) (n := 1)).contDiffAt.differentiableAt
      (by simp)).hasFDerivAt.abs hn).differentiableAt
  have hJ : DifferentiableAt ℝ J x := hdet.comp x
    ((he.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
  have hw : DifferentiableAt ℝ (fun w => J w * σ (e w)) x :=
    hJ.mul (hσ.comp x (he.differentiableAt (by norm_num)))
  have hδD : fderiv ℝ δ x x = κ * fderiv ℝ (fun w => J w * σ (e w)) x x := by
    rw [heq.fderiv_eq, (hw.hasFDerivAt.const_mul κ).fderiv]
    rfl
  have hEuler := e.abs_det_mul_trace_fderiv_weighted_euler hxe he hei hσ
  change J x * _ = (Module.finrank ℝ E : ℝ) * (J x * σ (e x)) + _ at hEuler
  change δ x * divergence I Y (Φ x) = (Module.finrank ℝ E : ℝ) * δ x + fderiv ℝ δ x x
  rw [heq.eq_of_nhds, hδD]
  calc
    κ * (J x * σ (e x)) * divergence I Y (Φ x) =
        κ * (J x * (chartVolumeDensity (I := I) a (Φ x) * divergence I Y (Φ x))) := by
      rw [hσval]
      ring
    _ = κ * ((Module.finrank ℝ E : ℝ) * (J x * σ (e x)) +
        fderiv ℝ (fun w => J w * σ (e w)) x x) := by rw [hdiv, hEuler]
    _ = _ := by ring

end DifferentialGeometry.Integral.Measure

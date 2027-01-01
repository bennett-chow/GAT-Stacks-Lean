/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Tensor.Exterior.Descent
import DifferentialGeometry.Tensor.Alternating.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The integral of a top-degree form in one chart

Let `e` be a chart of a manifold `M` with values in the model normed space `E`, and let `b`
be an ordered basis of `E` indexed by `Fin n`. A differential form `η` of degree `n` on `M`
has a coefficient function `chartTopCoefficient e b η` on `E`, the value of the pullback of
`η` by the inverse chart on the basis, and `chartTopIntegral e b η` is the integral of that
coefficient over the chart target against the Haar measure of `b`.

## Main results

* `contDiffOn_chartTopCoefficient`: the coefficient is smooth on the chart target.
* `chartTopCoefficient_eq_zero_of_notMem_image`, `integrableOn_chartTopCoefficient`: the
  coefficient vanishes outside the image of a set off which the form vanishes, and is
  integrable on the target when that set is compact.
* `chartTopCoefficient_eq_det_mul`: the determinant transition law between two charts.
* `chartTopIntegral_eq_of_det_pos`, `chartTopIntegral_eq_neg_of_det_neg`: for a form
  vanishing off a subset of the overlap of two chart domains, the two chart integrals are
  equal, respectively opposite, when the Jacobian determinant of the transition map is
  positive, respectively negative, on the image of that subset. No compactness is assumed.
* `chartTopCoefficient_basis`, `ofReal_abs_det_smul_addHaar`,
  `chartTopIntegral_basis_of_det_pos`, `chartTopIntegral_basis_of_det_neg`: the dependence
  on the ordered basis.
* `chartTopIntegral_orthonormalBasis`: for an orthonormal basis the Haar measure is the
  volume measure.
* `det_eq_one_of_basis_fin_zero`, `chartTopIntegral_fin_zero_of_mem`,
  `chartTopIntegral_fin_zero_of_notMem`: degree zero.
* `integrableOn_chartTopCoefficient_of_mem_maximalAtlas`,
  `chartTopIntegral_eq_of_mem_maximalAtlas_of_det_pos`,
  `chartTopIntegral_eq_neg_of_mem_maximalAtlas_of_det_neg`: the same statements for charts
  of the maximal atlas of a manifold modelled on the normed space itself.
* `exists_apply_basis_eq`: on the model space, every smooth function is the coefficient of
  a form of top degree.

## Implementation notes

The basis makes the model space finite-dimensional; this is derived inside the proofs and is
never an instance argument. The Haar scaling identity `ofReal_abs_det_smul_addHaar` is
proved here from Mathlib; the pinned DifferentialGeometry library states the same identity
as `Module.Basis.det_smul_addHaar` in a module that this file does not import.
-/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

universe uE uH uM

namespace DifferentialGeometry

namespace DifferentialForm

/-- The coefficient of the top-degree form `η` read in the chart `e`, with respect to the
ordered basis `b` of the model space: the value at `z` is `η` at `e.symm z` evaluated on the
images of the basis vectors under the derivative of the inverse chart. Only its restriction
to `e.target` is meaningful. -/
def chartTopCoefficient
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {n : ℕ} (e : OpenPartialHomeomorph M E) (b : Module.Basis (Fin n) ℝ E)
    (η : DifferentialForm I M n) (z : E) : ℝ :=
  η (e.symm z) (fun i : Fin n => mfderiv 𝓘(ℝ, E) I e.symm z (b i))

/-- The integral of the top-degree form `η` computed in the single chart `e`: the integral
over `e.target` of its coefficient against the Haar measure of the basis `b`. -/
def chartTopIntegral
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {n : ℕ} (e : OpenPartialHomeomorph M E) (b : Module.Basis (Fin n) ℝ E)
    (η : DifferentialForm I M n) : ℝ :=
  ∫ z in e.target, chartTopCoefficient e b η z ∂b.addHaar

/-- On a normed space, every local trivialisation of the bundle of alternating forms is
the identity on each fibre. -/
theorem trivializationAt_continuousAlternatingMap_modelSpace
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (m : ℕ) (x y : V)
    (L : Bundle.continuousAlternatingMap ℝ (Fin m) V (TangentSpace 𝓘(ℝ, V)) ℝ
      (Bundle.Trivial V ℝ) y) :
    (trivializationAt (V [⋀^Fin m]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin m) V (TangentSpace 𝓘(ℝ, V)) ℝ
        (Bundle.Trivial V ℝ)) x ⟨y, L⟩).2 = L := by
  rw [continuousAlternatingMap_trivializationAt_apply, TangentBundle.symmL_model_space]
  ext v
  rfl

section Coefficient

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ}

/-- The chart coefficient of a top-degree form is smooth on the chart target as soon as the
inverse chart is smooth there. -/
theorem contDiffOn_chartTopCoefficient (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target) (b : Module.Basis (Fin n) ℝ E)
    (η : DifferentialForm I M n) :
    ContDiffOn ℝ ∞ (chartTopCoefficient e b η) e.target := by
  intro z hz
  let α : ∀ y : M, TangentSpace I y [⋀^Fin n]→L[ℝ] ℝ := fun y => η y
  have hf : ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm z := he.contMDiffAt (e.open_target.mem_nhds hz)
  have hα : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, α y⟩ : TotalSpace (E [⋀^Fin n]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin n) E (TangentSpace I) ℝ
          (Bundle.Trivial M ℝ)))) (e.symm z) := η.contMDiff (e.symm z)
  have h := hf.alternating_pullback hα
  rw [contMDiffAt_section] at h
  have h2 : ContDiffAt ℝ ∞ (fun y : E =>
      ((α (e.symm y)).compContinuousLinearMap (mfderiv 𝓘(ℝ, E) I e.symm y) :
        E [⋀^Fin n]→L[ℝ] ℝ)) z := by
    refine contMDiffAt_iff_contDiffAt.mp
      (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_))
    exact (trivializationAt_continuousAlternatingMap_modelSpace n z y _).symm
  have h3 := (ContinuousAlternatingMap.apply ℝ E ℝ
    (fun i : Fin n => b i)).contDiff.contDiffAt.comp z h2
  exact h3.contDiffWithinAt

/-- The chart coefficient vanishes at every point whose preimage under the chart is a zero
of the form. -/
theorem chartTopCoefficient_eq_zero (e : OpenPartialHomeomorph M E)
    (b : Module.Basis (Fin n) ℝ E) (η : DifferentialForm I M n) {z : E}
    (h : η (e.symm z) = 0) : chartTopCoefficient e b η z = 0 := by
  unfold chartTopCoefficient
  rw [h]
  rfl

/-- If the form vanishes off a set `K`, its chart coefficient vanishes at the points of the
chart target outside the image of `K`. -/
theorem chartTopCoefficient_eq_zero_of_notMem_image (e : OpenPartialHomeomorph M E)
    (b : Module.Basis (Fin n) ℝ E) (η : DifferentialForm I M n) {K : Set M}
    (hη : ∀ x, x ∉ K → η x = 0) {z : E} (hz : z ∈ e.target) (hzK : z ∉ e '' K) :
    chartTopCoefficient e b η z = 0 :=
  chartTopCoefficient_eq_zero e b η (hη _ fun hK => hzK ⟨e.symm z, hK, e.right_inv hz⟩)

/-- If the form vanishes off a compact subset of the chart domain, its chart coefficient is
integrable on the chart target for the Haar measure of the basis. -/
theorem integrableOn_chartTopCoefficient [MeasurableSpace E] [BorelSpace E]
    (e : OpenPartialHomeomorph M E) (he : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target)
    (b : Module.Basis (Fin n) ℝ E) (η : DifferentialForm I M n) {K : Set M}
    (hKs : K ⊆ e.source) (hη : ∀ x, x ∉ K → η x = 0) (hK : IsCompact K) :
    IntegrableOn (chartTopCoefficient e b η) e.target b.addHaar := by
  have hKc : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKs)
  have hKt : e '' K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hKs hx)
  have hcont : ContinuousOn (chartTopCoefficient e b η) (e '' K) :=
    (contDiffOn_chartTopCoefficient e he b η).continuousOn.mono hKt
  have hint : IntegrableOn (chartTopCoefficient e b η) (e '' K) b.addHaar :=
    hcont.integrableOn_compact hKc
  refine hint.of_forall_sdiff_eq_zero e.open_target.measurableSet fun z hz => ?_
  exact chartTopCoefficient_eq_zero_of_notMem_image e b η hη hz.1 hz.2

/-- The determinant transition law: on the overlap of two charts, the coefficient in the
first chart is the coefficient in the second chart at the corresponding point, multiplied
by the determinant of the derivative of the transition map. -/
theorem chartTopCoefficient_eq_det_mul (e e' : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target)
    (he' : ContMDiffOn I 𝓘(ℝ, E) ∞ e' e'.source)
    (he's : ContMDiffOn 𝓘(ℝ, E) I ∞ e'.symm e'.target)
    (b : Module.Basis (Fin n) ℝ E) (η : DifferentialForm I M n) {z : E}
    (hz : z ∈ e.target) (hz' : e.symm z ∈ e'.source) :
    chartTopCoefficient e b η z =
      (fderiv ℝ (e' ∘ e.symm) z).det * chartTopCoefficient e' b η (e' (e.symm z)) := by
  have hw : e' (e.symm z) ∈ e'.target := e'.map_source hz'
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I e.symm z :=
    (he.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hfwd : MDifferentiableAt I 𝓘(ℝ, E) e' (e.symm z) :=
    (he'.contMDiffAt (e'.open_source.mem_nhds hz')).mdifferentiableAt (by simp)
  have hτ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (e' ∘ e.symm) z := hfwd.comp z hsymm
  have hinv : MDifferentiableAt 𝓘(ℝ, E) I e'.symm ((e' ∘ e.symm) z) :=
    (he's.contMDiffAt (e'.open_target.mem_nhds hw)).mdifferentiableAt (by simp)
  have hev : e'.symm ∘ (e' ∘ e.symm) =ᶠ[𝓝 z] e.symm := by
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' e'.source) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target e'.open_source
    filter_upwards [hopen.mem_nhds ⟨hz, hz'⟩] with y hy
    exact e'.left_inv hy.2
  -- the derivative of the inverse chart factors through the transition map
  have hD : ∀ v : E, (mfderiv 𝓘(ℝ, E) I e.symm z v : E) =
      mfderiv 𝓘(ℝ, E) I e'.symm (e' (e.symm z)) (fderiv ℝ (e' ∘ e.symm) z v) := by
    intro v
    have h1 : (mfderiv 𝓘(ℝ, E) I (e'.symm ∘ (e' ∘ e.symm)) z v : E) =
        mfderiv 𝓘(ℝ, E) I e.symm z v := by
      rw [hev.mfderiv_eq]
      rfl
    have h2 : (mfderiv 𝓘(ℝ, E) I (e'.symm ∘ (e' ∘ e.symm)) z v : E) =
        mfderiv 𝓘(ℝ, E) I e'.symm (e' (e.symm z))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e' ∘ e.symm) z v) := by
      rw [mfderiv_comp z hinv hτ]
      rfl
    have h3 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e' ∘ e.symm) z v : E) =
        fderiv ℝ (e' ∘ e.symm) z v := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [← h1, h2, h3]
  have hp : e'.symm (e' (e.symm z)) = e.symm z := e'.left_inv hz'
  let G : M → (E [⋀^Fin n]→L[ℝ] ℝ) := fun x => η x
  have hG : G (e'.symm (e' (e.symm z))) = G (e.symm z) := congrArg G hp
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I e'.symm (e' (e.symm z))
  let D : E →L[ℝ] E := fderiv ℝ (e' ∘ e.symm) z
  let L : E [⋀^Fin n]→L[ℝ] ℝ := (G (e.symm z)).compContinuousLinearMap A
  have hL := AlternatingMap.map_linearMap_eq_det_mul b L.toAlternatingMap
    (D : E →ₗ[ℝ] E) (fun i => b i)
  have e1 : chartTopCoefficient e b η z = L (fun i => D (b i)) :=
    congrArg (G (e.symm z)) (funext fun i => hD (b i))
  have e2 : chartTopCoefficient e' b η (e' (e.symm z)) = L (fun i => b i) :=
    congrArg (fun T : E [⋀^Fin n]→L[ℝ] ℝ => T (fun i => A (b i))) hG
  rw [e1, e2]
  exact hL

end Coefficient

section Integral

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ}

/-- If the form vanishes off a subset of the overlap of two chart domains, its integral in
the first chart is the integral of its coefficient over the image of the overlap. -/
theorem chartTopIntegral_eq_setIntegral_overlap (e e' : OpenPartialHomeomorph M E)
    (b : Module.Basis (Fin n) ℝ E) (η : DifferentialForm I M n) {K : Set M}
    (hK : K ⊆ e.source ∩ e'.source) (hη : ∀ x, x ∉ K → η x = 0) :
    chartTopIntegral e b η =
      ∫ z in e.target ∩ e.symm ⁻¹' e'.source, chartTopCoefficient e b η z ∂b.addHaar := by
  unfold chartTopIntegral
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet
    inter_subset_left fun z hz => ?_
  exact chartTopCoefficient_eq_zero e b η (hη _ fun hKz => hz.2 ⟨hz.1, (hK hKz).2⟩)

/-- Change of variables through the transition map: if the form vanishes off a subset of the
overlap of two chart domains, its integral in the second chart is the integral, over the
image of the overlap in the first chart, of the second coefficient at the corresponding
point multiplied by the absolute determinant of the derivative of the transition map. -/
theorem chartTopIntegral_eq_setIntegral_abs_det_mul (e e' : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target)
    (he' : ContMDiffOn I 𝓘(ℝ, E) ∞ e' e'.source)
    (b : Module.Basis (Fin n) ℝ E) (η : DifferentialForm I M n) {K : Set M}
    (hK : K ⊆ e.source ∩ e'.source) (hη : ∀ x, x ∉ K → η x = 0) :
    chartTopIntegral e' b η =
      ∫ z in e.target ∩ e.symm ⁻¹' e'.source,
        |(fderiv ℝ (e' ∘ e.symm) z).det| * chartTopCoefficient e' b η (e' (e.symm z))
        ∂b.addHaar := by
  have hfd : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  let T : OpenPartialHomeomorph E E := e.symm.trans e'
  have hTs : T.source = e.target ∩ e.symm ⁻¹' e'.source :=
    OpenPartialHomeomorph.trans_source e.symm e'
  have hTt : T.target = e'.target ∩ e'.symm ⁻¹' e.source :=
    OpenPartialHomeomorph.trans_target e.symm e'
  have hdiff : ∀ z ∈ T.source,
      HasFDerivWithinAt (e' ∘ e.symm) (fderiv ℝ (e' ∘ e.symm) z) T.source z := by
    intro z hz
    rw [hTs] at hz
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e' ∘ e.symm) z :=
      (he'.contMDiffAt (e'.open_source.mem_nhds hz.2)).comp z
        (he.contMDiffAt (e.open_target.mem_nhds hz.1))
    exact ((contMDiffAt_iff_contDiffAt.mp h1).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have h1 : chartTopIntegral e' b η =
      ∫ w in T.target, chartTopCoefficient e' b η w ∂b.addHaar := by
    unfold chartTopIntegral
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e'.open_target.measurableSet
      ?_ fun w hw => ?_
    · rw [hTt]
      exact inter_subset_left
    · refine chartTopCoefficient_eq_zero e' b η (hη _ fun hKw => hw.2 ?_)
      rw [hTt]
      exact ⟨hw.1, (hK hKw).1⟩
  have h2 := integral_image_eq_integral_abs_det_fderiv_smul b.addHaar
    T.open_source.measurableSet hdiff T.injOn (chartTopCoefficient e' b η)
  rw [h1, ← T.image_source_eq_target, hTs]
  rw [hTs] at h2
  exact h2

/-- Signed transport, orientation-preserving case: if the form vanishes off a subset `K` of
the overlap of two chart domains and the transition map has positive Jacobian determinant on
the image of `K`, the two chart integrals agree. -/
theorem chartTopIntegral_eq_of_det_pos (e e' : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target)
    (he' : ContMDiffOn I 𝓘(ℝ, E) ∞ e' e'.source)
    (he's : ContMDiffOn 𝓘(ℝ, E) I ∞ e'.symm e'.target)
    (b : Module.Basis (Fin n) ℝ E) (η : DifferentialForm I M n) {K : Set M}
    (hK : K ⊆ e.source ∩ e'.source) (hη : ∀ x, x ∉ K → η x = 0)
    (hpos : ∀ x ∈ K, 0 < (fderiv ℝ (e' ∘ e.symm) (e x)).det) :
    chartTopIntegral e b η = chartTopIntegral e' b η := by
  have hmeas : MeasurableSet (e.target ∩ e.symm ⁻¹' e'.source) :=
    (e.continuousOn_symm.isOpen_inter_preimage e.open_target e'.open_source).measurableSet
  rw [chartTopIntegral_eq_setIntegral_overlap e e' b η hK hη,
    chartTopIntegral_eq_setIntegral_abs_det_mul e e' he he' b η hK hη]
  refine setIntegral_congr_fun hmeas fun z hz => ?_
  by_cases hzK : e.symm z ∈ K
  · have hdet := hpos _ hzK
    rw [e.right_inv hz.1] at hdet
    change chartTopCoefficient e b η z =
      |(fderiv ℝ (e' ∘ e.symm) z).det| * chartTopCoefficient e' b η (e' (e.symm z))
    rw [abs_of_pos hdet]
    exact chartTopCoefficient_eq_det_mul e e' he he' he's b η hz.1 hz.2
  · have h0 : chartTopCoefficient e b η z = 0 :=
      chartTopCoefficient_eq_zero e b η (hη _ hzK)
    have h0' : chartTopCoefficient e' b η (e' (e.symm z)) = 0 :=
      chartTopCoefficient_eq_zero e' b η (hη _ (by rwa [e'.left_inv hz.2]))
    change chartTopCoefficient e b η z =
      |(fderiv ℝ (e' ∘ e.symm) z).det| * chartTopCoefficient e' b η (e' (e.symm z))
    rw [h0, h0', mul_zero]

/-- Signed transport, orientation-reversing case: if the form vanishes off a subset `K` of
the overlap of two chart domains and the transition map has negative Jacobian determinant on
the image of `K`, the two chart integrals are opposite. -/
theorem chartTopIntegral_eq_neg_of_det_neg (e e' : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target)
    (he' : ContMDiffOn I 𝓘(ℝ, E) ∞ e' e'.source)
    (he's : ContMDiffOn 𝓘(ℝ, E) I ∞ e'.symm e'.target)
    (b : Module.Basis (Fin n) ℝ E) (η : DifferentialForm I M n) {K : Set M}
    (hK : K ⊆ e.source ∩ e'.source) (hη : ∀ x, x ∉ K → η x = 0)
    (hneg : ∀ x ∈ K, (fderiv ℝ (e' ∘ e.symm) (e x)).det < 0) :
    chartTopIntegral e b η = -chartTopIntegral e' b η := by
  have hmeas : MeasurableSet (e.target ∩ e.symm ⁻¹' e'.source) :=
    (e.continuousOn_symm.isOpen_inter_preimage e.open_target e'.open_source).measurableSet
  rw [chartTopIntegral_eq_setIntegral_overlap e e' b η hK hη,
    chartTopIntegral_eq_setIntegral_abs_det_mul e e' he he' b η hK hη, ← integral_neg]
  refine setIntegral_congr_fun hmeas fun z hz => ?_
  by_cases hzK : e.symm z ∈ K
  · have hdet := hneg _ hzK
    rw [e.right_inv hz.1] at hdet
    change chartTopCoefficient e b η z =
      -(|(fderiv ℝ (e' ∘ e.symm) z).det| * chartTopCoefficient e' b η (e' (e.symm z)))
    rw [abs_of_neg hdet, chartTopCoefficient_eq_det_mul e e' he he' he's b η hz.1 hz.2]
    ring
  · have h0 : chartTopCoefficient e b η z = 0 :=
      chartTopCoefficient_eq_zero e b η (hη _ hzK)
    have h0' : chartTopCoefficient e' b η (e' (e.symm z)) = 0 :=
      chartTopCoefficient_eq_zero e' b η (hη _ (by rwa [e'.left_inv hz.2]))
    change chartTopCoefficient e b η z =
      -(|(fderiv ℝ (e' ∘ e.symm) z).det| * chartTopCoefficient e' b η (e' (e.symm z)))
    rw [h0, h0', mul_zero, neg_zero]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Change of basis for the coefficient: the coefficient with respect to `b'` is the
coefficient with respect to `b` multiplied by the determinant of `b'` in the basis `b`. -/
theorem chartTopCoefficient_basis (e : OpenPartialHomeomorph M E)
    (b b' : Module.Basis (Fin n) ℝ E) (η : DifferentialForm I M n) (z : E) :
    chartTopCoefficient e b' η z = b.det b' * chartTopCoefficient e b η z := by
  let G : M → (E [⋀^Fin n]→L[ℝ] ℝ) := fun x => η x
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I e.symm z
  let L : E [⋀^Fin n]→L[ℝ] ℝ := (G (e.symm z)).compContinuousLinearMap A
  have h := congrArg (fun T : E [⋀^Fin n]→ₗ[ℝ] ℝ => T (fun i => b' i))
    (L.toAlternatingMap.eq_smul_basis_det b)
  change L (fun i => b' i) = b.det b' * L (fun i => b i)
  rw [mul_comm]
  exact h

/-- The Haar measures of two bases differ by the absolute value of the determinant of one
basis in the other. -/
theorem ofReal_abs_det_smul_addHaar (b b' : Module.Basis (Fin n) ℝ E) :
    ENNReal.ofReal |b.det b'| • b'.addHaar = b.addHaar := by
  have hfd : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  change Real.toNNReal |b.det b'| • b'.addHaar = b.addHaar
  rw [eq_comm, b.addHaar_eq_iff]
  simp only [Measure.smul_apply, Module.Basis.coe_parallelepiped,
    Measure.addHaar_parallelepiped, ENNReal.smul_def, smul_eq_mul,
    ENNReal.ofNNReal_toNNReal]
  rw [← ENNReal.ofReal_mul (abs_nonneg (b.det b')), ← abs_mul, b.det_mul_det b' b,
    b.det_self, abs_one, ENNReal.ofReal_one]

/-- The chart integral with respect to `b` is the absolute determinant of `b'` in `b` times
the integral of the `b`-coefficient against the Haar measure of `b'`. -/
theorem chartTopIntegral_eq_abs_det_mul_setIntegral (e : OpenPartialHomeomorph M E)
    (b b' : Module.Basis (Fin n) ℝ E) (η : DifferentialForm I M n) :
    chartTopIntegral e b η =
      |b.det b'| * ∫ z in e.target, chartTopCoefficient e b η z ∂b'.addHaar := by
  unfold chartTopIntegral
  rw [← ofReal_abs_det_smul_addHaar b b', Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

/-- The chart integral with respect to `b'` is the determinant of `b'` in `b` times the
integral of the `b`-coefficient against the Haar measure of `b'`. -/
theorem chartTopIntegral_eq_det_mul_setIntegral (e : OpenPartialHomeomorph M E)
    (b b' : Module.Basis (Fin n) ℝ E) (η : DifferentialForm I M n) :
    chartTopIntegral e b' η =
      b.det b' * ∫ z in e.target, chartTopCoefficient e b η z ∂b'.addHaar := by
  unfold chartTopIntegral
  rw [← integral_const_mul]
  exact setIntegral_congr_fun e.open_target.measurableSet
    fun z _ => chartTopCoefficient_basis e b b' η z

/-- The chart integral is unchanged by a change of basis of positive determinant. -/
theorem chartTopIntegral_basis_of_det_pos (e : OpenPartialHomeomorph M E)
    (b b' : Module.Basis (Fin n) ℝ E) (η : DifferentialForm I M n) (h : 0 < b.det b') :
    chartTopIntegral e b' η = chartTopIntegral e b η := by
  rw [chartTopIntegral_eq_det_mul_setIntegral e b b' η,
    chartTopIntegral_eq_abs_det_mul_setIntegral e b b' η, abs_of_pos h]

/-- The chart integral changes sign under a change of basis of negative determinant. -/
theorem chartTopIntegral_basis_of_det_neg (e : OpenPartialHomeomorph M E)
    (b b' : Module.Basis (Fin n) ℝ E) (η : DifferentialForm I M n) (h : b.det b' < 0) :
    chartTopIntegral e b' η = -chartTopIntegral e b η := by
  rw [chartTopIntegral_eq_det_mul_setIntegral e b b' η,
    chartTopIntegral_eq_abs_det_mul_setIntegral e b b' η, abs_of_neg h]
  ring

end Integral

section Volume

/-- For an orthonormal basis of a finite-dimensional inner product space, the chart integral
is the integral of the coefficient against the volume measure. -/
theorem chartTopIntegral_orthonormalBasis
    {F : Type uE} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {G : Type uH} [TopologicalSpace G] {IF : ModelWithCorners ℝ F G}
    {N : Type uM} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IF ∞ N] {n : ℕ}
    (e : OpenPartialHomeomorph N F) (b : OrthonormalBasis (Fin n) ℝ F)
    (η : DifferentialForm IF N n) :
    chartTopIntegral e b.toBasis η =
      ∫ z in e.target, chartTopCoefficient e b.toBasis η z ∂(volume : Measure F) := by
  unfold chartTopIntegral
  rw [b.addHaar_eq_volume]

end Volume

section DegreeZero

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A normed space with a basis indexed by `Fin 0` has at most one point, so every
continuous linear endomorphism of it has determinant one. -/
theorem det_eq_one_of_basis_fin_zero (b : Module.Basis (Fin 0) ℝ E) (A : E →L[ℝ] E) :
    A.det = 1 := by
  have hsub : Subsingleton E := b.repr.toEquiv.subsingleton
  exact LinearMap.det_eq_one_of_subsingleton _

/-- In degree zero the model space is a point of Haar mass one: if the chart target
contains it, the chart integral is the value of the form there. -/
theorem chartTopIntegral_fin_zero_of_mem (b : Module.Basis (Fin 0) ℝ E)
    (e : OpenPartialHomeomorph M E) (η : DifferentialForm I M 0) (h0 : (0 : E) ∈ e.target) :
    chartTopIntegral e b η = η (e.symm 0) (fun i : Fin 0 => i.elim0) := by
  have hsub : Subsingleton E := b.repr.toEquiv.subsingleton
  have htarget : e.target = univ :=
    eq_univ_of_forall fun z => by rwa [Subsingleton.elim z 0]
  have hmass : b.addHaar univ = 1 := by
    have hne : (parallelepiped b).Nonempty :=
      nonempty_of_measure_ne_zero (μ := b.addHaar) (by rw [b.addHaar_self]; exact one_ne_zero)
    rw [← Subsingleton.eq_univ_of_nonempty hne]
    exact b.addHaar_self
  have hconst : chartTopCoefficient e b η = fun _ => chartTopCoefficient e b η 0 :=
    funext fun z => by rw [Subsingleton.elim z 0]
  unfold chartTopIntegral
  rw [htarget, Measure.restrict_univ, hconst, integral_const, Measure.real, hmass,
    ENNReal.toReal_one, one_smul]
  exact congrArg (η (e.symm 0)) (Subsingleton.elim _ _)

/-- In degree zero, if the chart target does not contain the point of the model space, the
chart integral vanishes. -/
theorem chartTopIntegral_fin_zero_of_notMem (b : Module.Basis (Fin 0) ℝ E)
    (e : OpenPartialHomeomorph M E) (η : DifferentialForm I M 0) (h0 : (0 : E) ∉ e.target) :
    chartTopIntegral e b η = 0 := by
  have hsub : Subsingleton E := b.repr.toEquiv.subsingleton
  have htarget : e.target = ∅ :=
    eq_empty_of_forall_notMem fun z hz => h0 (by rwa [Subsingleton.elim 0 z])
  unfold chartTopIntegral
  rw [htarget, Measure.restrict_empty, integral_zero_measure]

end DegreeZero

section Atlas

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {n : ℕ}

/-- For a chart of the maximal atlas, the coefficient of a form vanishing off a compact
subset of the chart domain is integrable on the chart target. -/
theorem integrableOn_chartTopCoefficient_of_mem_maximalAtlas
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (b : Module.Basis (Fin n) ℝ E) (η : DifferentialForm 𝓘(ℝ, E) M n) {K : Set M}
    (hKs : K ⊆ e.source) (hη : ∀ x, x ∉ K → η x = 0) (hK : IsCompact K) :
    IntegrableOn (chartTopCoefficient e b η) e.target b.addHaar :=
  integrableOn_chartTopCoefficient e (contMDiffOn_symm_of_mem_maximalAtlas he) b η hKs hη hK

/-- For two charts of the maximal atlas and a form vanishing off a subset `K` of the overlap
of their domains, the chart integrals agree when the transition map has positive Jacobian
determinant on the image of `K`. -/
theorem chartTopIntegral_eq_of_mem_maximalAtlas_of_det_pos
    {e e' : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (b : Module.Basis (Fin n) ℝ E) (η : DifferentialForm 𝓘(ℝ, E) M n) {K : Set M}
    (hK : K ⊆ e.source ∩ e'.source) (hη : ∀ x, x ∉ K → η x = 0)
    (hpos : ∀ x ∈ K, 0 < (fderiv ℝ (e' ∘ e.symm) (e x)).det) :
    chartTopIntegral e b η = chartTopIntegral e' b η :=
  chartTopIntegral_eq_of_det_pos e e' (contMDiffOn_symm_of_mem_maximalAtlas he)
    (contMDiffOn_of_mem_maximalAtlas he') (contMDiffOn_symm_of_mem_maximalAtlas he')
    b η hK hη hpos

/-- For two charts of the maximal atlas and a form vanishing off a subset `K` of the overlap
of their domains, the chart integrals are opposite when the transition map has negative
Jacobian determinant on the image of `K`. -/
theorem chartTopIntegral_eq_neg_of_mem_maximalAtlas_of_det_neg
    {e e' : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (b : Module.Basis (Fin n) ℝ E) (η : DifferentialForm 𝓘(ℝ, E) M n) {K : Set M}
    (hK : K ⊆ e.source ∩ e'.source) (hη : ∀ x, x ∉ K → η x = 0)
    (hneg : ∀ x ∈ K, (fderiv ℝ (e' ∘ e.symm) (e x)).det < 0) :
    chartTopIntegral e b η = -chartTopIntegral e' b η :=
  chartTopIntegral_eq_neg_of_det_neg e e' (contMDiffOn_symm_of_mem_maximalAtlas he)
    (contMDiffOn_of_mem_maximalAtlas he') (contMDiffOn_symm_of_mem_maximalAtlas he')
    b η hK hη hneg

end Atlas

section ModelSpace

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- On a normed space with an ordered basis, every smooth function is the coefficient, with
respect to that basis, of a differential form of top degree. -/
theorem exists_apply_basis_eq (b : Module.Basis (Fin n) ℝ E) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    ∃ η : DifferentialForm 𝓘(ℝ, E) E n, ∀ p : E, η p (fun i : Fin n => b i) = f p := by
  have hfd : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have hcont : Continuous fun v : Fin n → E => b.det v := by
    have hmat : Continuous fun v : Fin n → E => b.toMatrix v :=
      continuous_matrix fun i j =>
        (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
    simpa only [Module.Basis.det_apply] using hmat.matrix_det
  let D : E [⋀^Fin n]→L[ℝ] ℝ := { b.det with cont := hcont }
  have hD : D (fun i : Fin n => b i) = 1 := b.det_self
  let s : ∀ p : E, Bundle.continuousAlternatingMap ℝ (Fin n) E (TangentSpace 𝓘(ℝ, E)) ℝ
      (Bundle.Trivial E ℝ) p := fun p => (f p • D : E [⋀^Fin n]→L[ℝ] ℝ)
  have hsm : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] ℝ)) ∞
      (fun p : E => (⟨p, s p⟩ : TotalSpace (E [⋀^Fin n]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin n) E (TangentSpace 𝓘(ℝ, E)) ℝ
          (Bundle.Trivial E ℝ)))) := by
    intro p
    rw [contMDiffAt_section]
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] ℝ) ∞
        (fun q : E => (f q • D : E [⋀^Fin n]→L[ℝ] ℝ)) p :=
      contMDiffAt_iff_contDiffAt.mpr (hf.smul contDiff_const).contDiffAt
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    exact trivializationAt_continuousAlternatingMap_modelSpace n p q _
  refine ⟨⟨fun p => s p, hsm⟩, fun p => ?_⟩
  change (f p • D) (fun i : Fin n => b i) = f p
  rw [ContinuousAlternatingMap.smul_apply, hD, smul_eq_mul, mul_one]

/-- In the identity chart of a normed space, the coefficient of a top-degree form is its
value on the basis. -/
theorem chartTopCoefficient_refl (b : Module.Basis (Fin n) ℝ E)
    (η : DifferentialForm 𝓘(ℝ, E) E n) (z : E) :
    chartTopCoefficient (OpenPartialHomeomorph.refl E) b η z = η z (fun i : Fin n => b i) := by
  have hid : ∀ v : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (OpenPartialHomeomorph.refl E).symm z v : E)
      = v := by
    intro v
    have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (@id E) z = ContinuousLinearMap.id ℝ _ := mfderiv_id
    exact congrArg (fun L : E →L[ℝ] E => L v) h
  exact congrArg (fun w : Fin n → E => (η z : E [⋀^Fin n]→L[ℝ] ℝ) w)
    (funext fun i => hid (b i))

/-- A top-degree form on a normed space vanishes at a point as soon as its value on a basis
vanishes there. -/
theorem eq_zero_of_apply_basis_eq_zero (b : Module.Basis (Fin n) ℝ E)
    (η : DifferentialForm 𝓘(ℝ, E) E n) {p : E} (h : η p (fun i : Fin n => b i) = 0) :
    η p = 0 := by
  let L : E [⋀^Fin n]→L[ℝ] ℝ := η p
  have hL : L.toAlternatingMap = 0 := by
    rw [L.toAlternatingMap.eq_smul_basis_det b]
    have h' : L.toAlternatingMap (fun i : Fin n => b i) = 0 := h
    rw [h', zero_smul]
  change L = 0
  ext v
  exact congrArg (fun T : E [⋀^Fin n]→ₗ[ℝ] ℝ => T v) hL

end ModelSpace

end DifferentialForm

end DifferentialGeometry

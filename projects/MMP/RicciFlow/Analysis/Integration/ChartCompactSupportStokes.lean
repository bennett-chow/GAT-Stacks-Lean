/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Integration.ChartTopFormIntegral
import RicciFlow.Analysis.Complex.ManifoldDcChart
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Stokes' theorem for a form with compact support in one chart

Let `e` be a chart of a boundaryless manifold `M` with values in the model normed space `E`.
For a differential form `η` of any degree, `chartPullback e η` is its pullback by the inverse
chart, a field of alternating forms on `E`. The exterior derivative commutes with this
pullback on the chart target, and if a form `α` of degree `n` vanishes off a compact subset
of the chart domain, then the chart integral of `dα` (in the sense of
`chartTopIntegral`) is zero.

## Main definitions

* `chartPullback e η z`: the alternating form `η (e.symm z) ∘ D(e.symm)_z` on `E`.

## Main results

* `chartTopCoefficient_eq_chartPullback`: the top coefficient is the pullback evaluated on
  the basis.
* `contDiffOn_chartPullback`: the pullback is smooth on the chart target, in every degree.
* `mfderiv_symm_mfderiv_apply`, `mfderiv_mfderiv_symm_apply`,
  `eq_chartPullback_compContinuousLinearMap`: the chain rule for a chart and its inverse, and
  the recovery of a form from its chart pullback inside the chart domain.
* `chartPullback_exteriorDerivative`: on the chart target, the pullback of `dα` is the flat
  exterior derivative of the pullback of `α`.
* `integral_fderiv_apply_eq_zero_of_hasCompactSupport`,
  `integral_extDeriv_apply_basis_eq_zero`: the flat Stokes theorem for a `C¹` field of
  alternating forms with compact support.
* `isOpen_source_diff_of_isCompact`: a compact subset of a chart domain is closed in it.
* `exteriorDerivative_eq_zero_of_notMem`,
  `integrableOn_chartTopCoefficient_exteriorDerivative`,
  `chartTopIntegral_exteriorDerivative_eq_zero`: Stokes' theorem for a form vanishing off a
  compact subset of a chart domain.
* `chartTopIntegral_exteriorDerivative_eq_zero_of_mem_maximalAtlas`: the same for charts of
  the maximal atlas of a manifold modelled on the normed space itself.
* `exists_eq_coefficient`: on a normed space, every smooth field of alternating forms is a
  differential form.

## Implementation notes

The manifold is not assumed to be Hausdorff. A compact subset of a chart domain is closed in
that domain because the chart is a homeomorphism onto an open subset of a normed space; this
is what makes the zero extension of the chart pullback smooth. The model space is
finite-dimensional because it has a finite basis; this is derived inside the proofs and is
never an instance argument. The flat theorem needs only `C¹` regularity.
-/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

universe uE uH uM

namespace DifferentialGeometry

namespace DifferentialForm

/-- The pullback of the `k`-form `η` by the inverse of the chart `e`, as a function on the
model space with values in its alternating `k`-forms: `z ↦ η (e.symm z) ∘ D(e.symm)_z`.
Only its restriction to `e.target` is meaningful. -/
def chartPullback
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {k : ℕ} (e : OpenPartialHomeomorph M E) (η : DifferentialForm I M k) (z : E) :
    E [⋀^Fin k]→L[ℝ] ℝ :=
  (η (e.symm z) : E [⋀^Fin k]→L[ℝ] ℝ).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, E) I e.symm z : E →L[ℝ] E)

section Pullback

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k n : ℕ}

/-- The chart coefficient of a top-degree form is its chart pullback evaluated on the
basis. -/
theorem chartTopCoefficient_eq_chartPullback (e : OpenPartialHomeomorph M E)
    (b : Module.Basis (Fin n) ℝ E) (η : DifferentialForm I M n) (z : E) :
    chartTopCoefficient e b η z = chartPullback e η z (fun i : Fin n => b i) :=
  rfl

/-- The chart pullback of a form of any degree is smooth on the chart target as soon as the
inverse chart is smooth there. -/
theorem contDiffOn_chartPullback (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target) (η : DifferentialForm I M k) :
    ContDiffOn ℝ ∞ (chartPullback e η) e.target := by
  intro z hz
  let α : ∀ y : M, TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ := fun y => η y
  have hf : ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm z := he.contMDiffAt (e.open_target.mem_nhds hz)
  have hα : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, α y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
          (Bundle.Trivial M ℝ)))) (e.symm z) := η.contMDiff (e.symm z)
  have h := hf.alternating_pullback hα
  rw [contMDiffAt_section] at h
  have h2 : ContDiffAt ℝ ∞ (fun y : E =>
      ((α (e.symm y)).compContinuousLinearMap (mfderiv 𝓘(ℝ, E) I e.symm y) :
        E [⋀^Fin k]→L[ℝ] ℝ)) z := by
    refine contMDiffAt_iff_contDiffAt.mp
      (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_))
    exact (trivializationAt_continuousAlternatingMap_modelSpace k z y _).symm
  exact h2.contDiffWithinAt

omit [IsManifold I ∞ M] in
/-- The derivative of the inverse chart undoes the derivative of the chart, at a point of
the chart domain. -/
theorem mfderiv_symm_mfderiv_apply (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source)
    (hes : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target) {p : M} (hp : p ∈ e.source) (v : E) :
    (mfderiv 𝓘(ℝ, E) I e.symm (e p) (mfderiv I 𝓘(ℝ, E) e p v) : E) = v := by
  have h1 : MDifferentiableAt I 𝓘(ℝ, E) e p :=
    (he.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E) I e.symm (e p) :=
    (hes.contMDiffAt (e.open_target.mem_nhds (e.map_source hp))).mdifferentiableAt (by simp)
  have hev : e.symm ∘ e =ᶠ[𝓝 p] id := by
    filter_upwards [e.open_source.mem_nhds hp] with y hy
    exact e.left_inv hy
  have a1 : (mfderiv I I (e.symm ∘ e) p v : E) = v := by
    rw [hev.mfderiv_eq, mfderiv_id]
    rfl
  have a2 : (mfderiv I I (e.symm ∘ e) p v : E) =
      mfderiv 𝓘(ℝ, E) I e.symm (e p) (mfderiv I 𝓘(ℝ, E) e p v) := by
    rw [mfderiv_comp p h2 h1]
    rfl
  rw [← a2, a1]

omit [IsManifold I ∞ M] in
/-- The derivative of the chart undoes the derivative of the inverse chart, at a point of
the chart target. -/
theorem mfderiv_mfderiv_symm_apply (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source)
    (hes : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target) {z : E} (hz : z ∈ e.target) (v : E) :
    (mfderiv I 𝓘(ℝ, E) e (e.symm z) (mfderiv 𝓘(ℝ, E) I e.symm z v) : E) = v := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) I e.symm z :=
    (hes.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I 𝓘(ℝ, E) e (e.symm z) :=
    (he.contMDiffAt (e.open_source.mem_nhds (e.map_target hz))).mdifferentiableAt (by simp)
  have hev : e ∘ e.symm =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_target.mem_nhds hz] with y hy
    exact e.right_inv hy
  have a1 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e ∘ e.symm) z v : E) = v := by
    rw [hev.mfderiv_eq, mfderiv_id]
    rfl
  have a2 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e ∘ e.symm) z v : E) =
      mfderiv I 𝓘(ℝ, E) e (e.symm z) (mfderiv 𝓘(ℝ, E) I e.symm z v) := by
    rw [mfderiv_comp z h2 h1]
    rfl
  rw [← a2, a1]

/-- Inside the chart domain, a form is the pullback by the chart of its chart pullback. -/
theorem eq_chartPullback_compContinuousLinearMap (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source)
    (hes : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target) (η : DifferentialForm I M k) {p : M}
    (hp : p ∈ e.source) :
    η p = (chartPullback e η (e p)).compContinuousLinearMap (mfderiv I 𝓘(ℝ, E) e p) := by
  let G : M → (E [⋀^Fin k]→L[ℝ] ℝ) := fun x => η x
  have hG : G (e.symm (e p)) = G p := congrArg G (e.left_inv hp)
  ext v
  change G p v = G (e.symm (e p)) (fun i =>
    mfderiv 𝓘(ℝ, E) I e.symm (e p) (mfderiv I 𝓘(ℝ, E) e p (v i)))
  rw [hG]
  exact congrArg (G p) (funext fun i => (mfderiv_symm_mfderiv_apply e he hes hp (v i)).symm)

/-- On the chart target, the chart pullback of the exterior derivative of a form is the flat
exterior derivative of its chart pullback. -/
theorem chartPullback_exteriorDerivative [BoundarylessManifold I M]
    (e : OpenPartialHomeomorph M E) (he : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source)
    (hes : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target) (α : DifferentialForm I M k) {z : E}
    (hz : z ∈ e.target) :
    chartPullback e (exteriorDerivative α) z = _root_.extDeriv (chartPullback e α) z := by
  have hy : e.symm z ∈ e.source := e.map_target hz
  have hzz : e (e.symm z) = z := e.right_inv hz
  have hβ : DifferentiableAt ℝ (chartPullback e α) (e (e.symm z)) := by
    rw [hzz]
    exact ((contDiffOn_chartPullback e hes α).contDiffAt
      (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have h := exteriorDerivative_eq_of_eqOn_pullback e.open_source he α (chartPullback e α)
    (fun p hp => eq_chartPullback_compContinuousLinearMap e he hes α hp) hy hβ
  let G : M → (E [⋀^Fin (k + 1)]→L[ℝ] ℝ) := fun x => exteriorDerivative α x
  have hG : G (e.symm z) =
      (_root_.extDeriv (chartPullback e α) (e (e.symm z))).compContinuousLinearMap
        (mfderiv I 𝓘(ℝ, E) e (e.symm z)) := h
  have hE : _root_.extDeriv (chartPullback e α) (e (e.symm z)) =
      _root_.extDeriv (chartPullback e α) z := congrArg _ hzz
  ext v
  change G (e.symm z) (fun i => mfderiv 𝓘(ℝ, E) I e.symm z (v i)) = _
  rw [hG]
  change _root_.extDeriv (chartPullback e α) (e (e.symm z)) (fun i =>
    mfderiv I 𝓘(ℝ, E) e (e.symm z) (mfderiv 𝓘(ℝ, E) I e.symm z (v i))) = _
  rw [hE]
  exact congrArg _ (funext fun i => mfderiv_mfderiv_symm_apply e he hes hz (v i))

end Pullback

section Flat

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The flat exterior derivative of the zero field of forms is zero. -/
theorem extDeriv_fun_zero (z : E) :
    _root_.extDeriv (fun _ : E => (0 : E [⋀^Fin n]→L[ℝ] ℝ)) z = 0 := by
  ext v
  simp [_root_.extDeriv_apply (differentiableAt_const _)]

variable [MeasurableSpace E] [BorelSpace E]

/-- The integral of a directional derivative of a `C¹` function with compact support
vanishes, for every additive Haar measure of a finite-dimensional space. -/
theorem integral_fderiv_apply_eq_zero_of_hasCompactSupport [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (v : E) : ∫ x, fderiv ℝ g x v ∂μ = 0 := by
  have hcont : Continuous fun x => fderiv ℝ g x v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint : Integrable (fun x => fderiv ℝ g x v) μ :=
    hcont.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have hgint : Integrable g μ := hg.continuous.integrable_of_hasCompactSupport hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
    (f := fun _ : E => (1 : ℝ)) (g := g) (v := v) (by simp) (by simpa using hint)
    (by simpa using hgint) (fun x _ => differentiableAt_const _)
    (fun x _ => (hg.differentiable one_ne_zero).differentiableAt)
  simpa using h

/-- **Flat Stokes theorem with compact support.** On a normed space with a basis indexed by
`Fin (n + 1)`, the exterior derivative of a `C¹` field of alternating `n`-forms with compact
support has integral zero when evaluated on the basis, for the Haar measure of the basis. -/
theorem integral_extDeriv_apply_basis_eq_zero (b : Module.Basis (Fin (n + 1)) ℝ E)
    {β : E → E [⋀^Fin n]→L[ℝ] ℝ} (hβ : ContDiff ℝ 1 β) (hc : HasCompactSupport β) :
    ∫ z, _root_.extDeriv β z (fun i : Fin (n + 1) => b i) ∂b.addHaar = 0 := by
  have hfd : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have hg : ∀ w : Fin n → E, ContDiff ℝ 1 fun y => β y w := fun w =>
    (ContinuousAlternatingMap.apply ℝ E ℝ w).contDiff.comp hβ
  have hgc : ∀ w : Fin n → E, HasCompactSupport fun y => β y w := fun w =>
    hc.comp_left (g := fun L : E [⋀^Fin n]→L[ℝ] ℝ => L w) rfl
  have key : ∀ (w : Fin n → E) (v : E),
      ∫ z, fderiv ℝ (fun y => β y w) z v ∂b.addHaar = 0 := fun w v =>
    integral_fderiv_apply_eq_zero_of_hasCompactSupport b.addHaar (hg w) (hgc w) v
  have hint : ∀ (w : Fin n → E) (v : E),
      Integrable (fun z => fderiv ℝ (fun y => β y w) z v) b.addHaar := fun w v =>
    Continuous.integrable_of_hasCompactSupport
      (((hg w).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ((hgc w).fderiv_apply ℝ v)
  have hrw : ∀ z, _root_.extDeriv β z (fun i : Fin (n + 1) => b i) = _ := fun z =>
    _root_.extDeriv_apply ((hβ.differentiable one_ne_zero) z) (fun i : Fin (n + 1) => b i)
  simp only [hrw]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, key, mul_zero]
  · intro i _
    exact (hint _ _).const_mul _

end Flat

section Support

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type uM} [TopologicalSpace M]

omit [NormedSpace ℝ E] in
/-- A compact subset of the domain of a chart with values in a normed space is closed in
that domain: its complement in the domain is open. No separation hypothesis on the manifold
is used; the chart transports the question to the normed space. -/
theorem isOpen_source_diff_of_isCompact (e : OpenPartialHomeomorph M E) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ e.source) : IsOpen (e.source \ K) := by
  have hKc : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKs)
  have hopen : IsOpen (e.source ∩ e ⁻¹' (e '' K)ᶜ) :=
    e.continuousOn.isOpen_inter_preimage e.open_source hKc.isClosed.isOpen_compl
  convert hopen using 1
  ext x
  constructor
  · rintro ⟨hx, hxK⟩
    exact ⟨hx, fun ⟨y, hy, hyx⟩ => hxK (e.injOn (hKs hy) hx hyx ▸ hy)⟩
  · rintro ⟨hx, hxK⟩
    exact ⟨hx, fun h => hxK ⟨x, h, rfl⟩⟩

end Support

section Chart

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {n : ℕ}

/-- If a form vanishes off a compact subset `K` of a chart domain, its exterior derivative
vanishes at the points of the chart domain outside `K`. -/
theorem exteriorDerivative_eq_zero_of_notMem (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source) (α : DifferentialForm I M n) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ e.source) (hα : ∀ x, x ∉ K → α x = 0) {x : M}
    (hx : x ∈ e.source) (hxK : x ∉ K) : exteriorDerivative α x = 0 := by
  have hopen := isOpen_source_diff_of_isCompact e hK hKs
  have h := exteriorDerivative_eq_of_eqOn_pullback hopen (he.mono sdiff_subset) α
    (fun _ : E => (0 : E [⋀^Fin n]→L[ℝ] ℝ))
    (fun p hp => by
      rw [hα p hp.2]
      ext v
      rfl) (show x ∈ e.source \ K from ⟨hx, hxK⟩) (differentiableAt_const _)
  rw [h, extDeriv_fun_zero]
  ext v
  rfl

variable [MeasurableSpace E] [BorelSpace E]

/-- If a form of degree `n` vanishes off a compact subset of a chart domain, the chart
coefficient of its exterior derivative is integrable on the chart target. -/
theorem integrableOn_chartTopCoefficient_exteriorDerivative (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source)
    (hes : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target) (b : Module.Basis (Fin (n + 1)) ℝ E)
    (α : DifferentialForm I M n) {K : Set M} (hK : IsCompact K) (hKs : K ⊆ e.source)
    (hα : ∀ x, x ∉ K → α x = 0) :
    IntegrableOn (chartTopCoefficient e b (exteriorDerivative α)) e.target b.addHaar := by
  have hKc : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKs)
  have hKt : e '' K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hKs hx)
  have hcont : ContinuousOn (chartTopCoefficient e b (exteriorDerivative α)) (e '' K) :=
    (contDiffOn_chartTopCoefficient e hes b _).continuousOn.mono hKt
  have hint : IntegrableOn (chartTopCoefficient e b (exteriorDerivative α)) (e '' K)
      b.addHaar := hcont.integrableOn_compact hKc
  refine hint.of_forall_sdiff_eq_zero e.open_target.measurableSet fun z hz => ?_
  exact chartTopCoefficient_eq_zero e b _
    (exteriorDerivative_eq_zero_of_notMem e he α hK hKs hα (e.map_target hz.1)
      fun hzK => hz.2 ⟨e.symm z, hzK, e.right_inv hz.1⟩)

/-- **Stokes' theorem for a form with compact support in one chart.** If a form of degree
`n` vanishes off a compact subset of the domain of the chart `e`, the integral of its
exterior derivative in the chart `e` is zero. -/
theorem chartTopIntegral_exteriorDerivative_eq_zero (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source)
    (hes : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target) (b : Module.Basis (Fin (n + 1)) ℝ E)
    (α : DifferentialForm I M n) {K : Set M} (hK : IsCompact K) (hKs : K ⊆ e.source)
    (hα : ∀ x, x ∉ K → α x = 0) : chartTopIntegral e b (exteriorDerivative α) = 0 := by
  classical
  have hKc : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKs)
  have hKt : e '' K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hKs hx)
  have hzero : ∀ z ∈ e.target, z ∉ e '' K → chartPullback e α z = 0 := by
    intro z hz hzK
    have h0 : α (e.symm z) = 0 := hα _ fun h => hzK ⟨e.symm z, h, e.right_inv hz⟩
    unfold chartPullback
    rw [h0]
    ext v
    rfl
  -- the zero extension of the chart pullback
  let β : E → E [⋀^Fin n]→L[ℝ] ℝ := e.target.indicator (chartPullback e α)
  have hβin : ∀ z ∈ e.target, β z = chartPullback e α z := fun z hz =>
    Set.indicator_of_mem hz _
  have hβout : ∀ z, z ∉ e '' K → β z = 0 := by
    intro z hzK
    by_cases hzt : z ∈ e.target
    · rw [hβin z hzt]
      exact hzero z hzt hzK
    · exact Set.indicator_of_notMem hzt _
  have hβt : ∀ z ∈ e.target, β =ᶠ[𝓝 z] chartPullback e α := fun z hz => by
    filter_upwards [e.open_target.mem_nhds hz] with y hy
    exact hβin y hy
  have hβc : ∀ z, z ∉ e '' K → β =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hz] with y hy
    exact hβout y hy
  have hβsmooth : ContDiff ℝ 1 β := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ e.target
    · exact (((contDiffOn_chartPullback e hes α).contDiffAt
        (e.open_target.mem_nhds hz)).of_le (by simp)).congr_of_eventuallyEq (hβt z hz)
    · exact contDiffAt_const.congr_of_eventuallyEq (hβc z fun h => hz (hKt h))
  have hβsupp : HasCompactSupport β := HasCompactSupport.intro hKc hβout
  have hS := integral_extDeriv_apply_basis_eq_zero b hβsmooth hβsupp
  have hon : ∀ z ∈ e.target, _root_.extDeriv β z (fun i : Fin (n + 1) => b i) =
      chartTopCoefficient e b (exteriorDerivative α) z := by
    intro z hz
    rw [(hβt z hz).extDeriv_eq, ← chartPullback_exteriorDerivative e he hes α hz]
    rfl
  have hoff : ∀ z, z ∉ e.target → _root_.extDeriv β z (fun i : Fin (n + 1) => b i) = 0 := by
    intro z hz
    rw [(hβc z fun h => hz (hKt h)).extDeriv_eq, extDeriv_fun_zero]
    rfl
  unfold chartTopIntegral
  rw [← hS, ← setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
  exact setIntegral_congr_fun e.open_target.measurableSet fun z hz => (hon z hz).symm

end Chart

section Atlas

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {n : ℕ}

/-- Stokes' theorem with compact support for a chart of the maximal atlas of a manifold
modelled on the normed space itself. -/
theorem chartTopIntegral_exteriorDerivative_eq_zero_of_mem_maximalAtlas
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (b : Module.Basis (Fin (n + 1)) ℝ E) (α : DifferentialForm 𝓘(ℝ, E) M n) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ e.source) (hα : ∀ x, x ∉ K → α x = 0) :
    chartTopIntegral e b (exteriorDerivative α) = 0 :=
  chartTopIntegral_exteriorDerivative_eq_zero e (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) b α hK hKs hα

end Atlas

section ModelSpaceForms

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a normed space, every smooth field of alternating `k`-forms is a differential form
of degree `k`. -/
theorem exists_eq_coefficient (k : ℕ) {β : E → E [⋀^Fin k]→L[ℝ] ℝ} (hβ : ContDiff ℝ ∞ β) :
    ∃ α : DifferentialForm 𝓘(ℝ, E) E k, ∀ p : E, (α p : E [⋀^Fin k]→L[ℝ] ℝ) = β p := by
  let s : ∀ p : E, Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace 𝓘(ℝ, E)) ℝ
      (Bundle.Trivial E ℝ) p := fun p => β p
  have hsm : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun p : E => (⟨p, s p⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace 𝓘(ℝ, E)) ℝ
          (Bundle.Trivial E ℝ)))) := by
    intro p
    rw [contMDiffAt_section]
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞ (fun q : E => β q) p :=
      contMDiffAt_iff_contDiffAt.mpr hβ.contDiffAt
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    exact trivializationAt_continuousAlternatingMap_modelSpace k p q _
  exact ⟨⟨fun p => s p, hsm⟩, fun p => rfl⟩

end ModelSpaceForms

end DifferentialForm

end DifferentialGeometry

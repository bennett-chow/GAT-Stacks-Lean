import IndexTheory.Index.FredholmNormalForm

/-!
# Actual local level-set coordinates for a split submersion

A supplied bounded right inverse produces a genuine kernel projection and
continuous linear decomposition. The ordinary inverse function theorem then
constructs smooth ambient coordinates retaining that kernel coordinate and
the actual nonlinear equation. Restricting these coordinates to one level
produces an actual local parametrization, its inverse, and its tangent map.
No common model for kernels at different base points is assumed.
-/

noncomputable section
namespace IndexTheory.Index.SplitSubmersionLevelSet
open Set Topology Filter
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Projection onto the actual derivative kernel using a bounded right inverse. -/
def kernelProjection (D : E →L[ℝ] F) (R : F →L[ℝ] E)
    (hR : D.comp R = ContinuousLinearMap.id ℝ F) : E →L[ℝ] D.ker :=
  (ContinuousLinearMap.id ℝ E - R.comp D).codRestrict D.ker (by
    intro x
    change D (x - R (D x)) = 0
    rw [map_sub, show D (R (D x)) = D x from congrArg (fun L : F →L[ℝ] F => L (D x)) hR,
      sub_self])

@[simp] theorem kernelProjection_coe (D : E →L[ℝ] F) (R : F →L[ℝ] E)
    (hR : D.comp R = ContinuousLinearMap.id ℝ F) (x : E) :
    (kernelProjection D R hR x : E) = x - R (D x) := rfl

@[simp] theorem kernelProjection_apply_ker (D : E →L[ℝ] F) (R : F →L[ℝ] E)
    (hR : D.comp R = ContinuousLinearMap.id ℝ F) (v : D.ker) :
    kernelProjection D R hR v = v := by
  apply Subtype.ext
  simp

/-- Actual linear coordinates and their bounded inverse. -/
def splitEquiv (D : E →L[ℝ] F) (R : F →L[ℝ] E)
    (hR : D.comp R = ContinuousLinearMap.id ℝ F) : E ≃L[ℝ] D.ker × F :=
  ContinuousLinearEquiv.equivOfInverse ((kernelProjection D R hR).prod D)
    (D.ker.subtypeL.coprod R)
    (by
      intro x
      change (x - R (D x)) + R (D x) = x
      exact sub_add_cancel _ _)
    (by
      rintro ⟨v, y⟩
      have hy : D (R y) = y := congrArg (fun L : F →L[ℝ] F => L y) hR
      have hv : D v = 0 := v.property
      apply Prod.ext
      · apply Subtype.ext
        change ((v : E) + R y) - R (D ((v : E) + R y)) = v
        rw [map_add, hv, zero_add, hy, add_sub_cancel_right]
      · change D ((v : E) + R y) = y
        rw [map_add, hv, zero_add, hy])

@[simp] theorem splitEquiv_apply (D : E →L[ℝ] F) (R : F →L[ℝ] E)
    (hR : D.comp R = ContinuousLinearMap.id ℝ F) (x : E) :
    splitEquiv D R hR x = (kernelProjection D R hR x, D x) := rfl

@[simp] theorem splitEquiv_symm_apply (D : E →L[ℝ] F) (R : F →L[ℝ] E)
    (hR : D.comp R = ContinuousLinearMap.id ℝ F) (v : D.ker) (y : F) :
    (splitEquiv D R hR).symm (v, y) = (v : E) + R y := rfl

/-- Actual nonlinear coordinates: fixed kernel projection and actual equation. -/
def coordinateMap (D : E →L[ℝ] F) (R : F →L[ℝ] E)
    (hR : D.comp R = ContinuousLinearMap.id ℝ F) (f : E → F) : E → D.ker × F :=
  fun x => (kernelProjection D R hR x, f x)

/-- A bounded right inverse of the actual derivative produces a smooth
ambient chart with smooth inverse on its entire open target. -/
theorem exists_smooth_coordinateChart [CompleteSpace E]
    {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {a : E} (ha : a ∈ s) (R : F →L[ℝ] E)
    (hR : (fderiv ℝ f a).comp R = ContinuousLinearMap.id ℝ F) :
    ∃ e : OpenPartialHomeomorph E ((fderiv ℝ f a).ker × F),
      (e : E → (fderiv ℝ f a).ker × F) = coordinateMap (fderiv ℝ f a) R hR f ∧
      a ∈ e.source ∧ e.source ⊆ s ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hc : ContDiffOn ℝ ∞ (coordinateMap (fderiv ℝ f a) R hR f) s :=
    (kernelProjection (fderiv ℝ f a) R hR).contDiff.contDiffOn.prodMk hf
  have hD : HasFDerivAt (coordinateMap (fderiv ℝ f a) R hR f)
      (splitEquiv (fderiv ℝ f a) R hR).toContinuousLinearMap a :=
    (kernelProjection (fderiv ℝ f a) R hR).hasFDerivAt.prodMk
      (((hf.contDiffAt (hs.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt)
  exact FredholmNormalForm.exists_smooth_inverse_chart hs hc ha
    (splitEquiv (fderiv ℝ f a) R hR) hD

/-- The actual ambient-valued parametrization at a fixed level. -/
def parametrization {D : E →L[ℝ] F}
    (e : OpenPartialHomeomorph E (D.ker × F)) (y : F) : D.ker → E :=
  fun v => e.symm (v, y)

/-- Its exact open parameter domain. -/
def parameterDomain {D : E →L[ℝ] F}
    (e : OpenPartialHomeomorph E (D.ker × F)) (y : F) : Set D.ker :=
  {v | (v, y) ∈ e.target}

theorem isOpen_parameterDomain {D : E →L[ℝ] F}
    (e : OpenPartialHomeomorph E (D.ker × F)) (y : F) :
    IsOpen (parameterDomain e y) :=
  e.open_target.preimage (continuous_id.prodMk continuous_const)

/-- Parametrization is genuinely smooth on that open domain. -/
theorem contDiffOn_parametrization {D : E →L[ℝ] F}
    (e : OpenPartialHomeomorph E (D.ker × F))
    (hei : ContDiffOn ℝ ∞ e.symm e.target) (y : F) :
    ContDiffOn ℝ ∞ (parametrization e y) (parameterDomain e y) :=
  hei.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hv => hv)

/-- The ambient parametrization solves the ACTUAL nonlinear level equation. -/
theorem parametrization_equation {D : E →L[ℝ] F} {R : F →L[ℝ] E}
    {hR : D.comp R = ContinuousLinearMap.id ℝ F} {f : E → F}
    (e : OpenPartialHomeomorph E (D.ker × F))
    (he : (e : E → D.ker × F) = coordinateMap D R hR f)
    (y : F) {v : D.ker} (hv : v ∈ parameterDomain e y) :
    f (parametrization e y v) = y := by
  have h := congrArg Prod.snd (e.right_inv hv)
  rw [he] at h
  exact h

/-- The fixed kernel projection is the exact inverse coordinate. -/
theorem kernelProjection_parametrization {D : E →L[ℝ] F} {R : F →L[ℝ] E}
    {hR : D.comp R = ContinuousLinearMap.id ℝ F} {f : E → F}
    (e : OpenPartialHomeomorph E (D.ker × F))
    (he : (e : E → D.ker × F) = coordinateMap D R hR f)
    (y : F) {v : D.ker} (hv : v ∈ parameterDomain e y) :
    kernelProjection D R hR (parametrization e y v) = v := by
  have h := congrArg Prod.fst (e.right_inv hv)
  rw [he] at h
  exact h

/-- Every source point on the given actual level is recovered by the chart. -/
theorem parametrization_kernelProjection {D : E →L[ℝ] F} {R : F →L[ℝ] E}
    {hR : D.comp R = ContinuousLinearMap.id ℝ F} {f : E → F}
    (e : OpenPartialHomeomorph E (D.ker × F))
    (he : (e : E → D.ker × F) = coordinateMap D R hR f)
    {x : E} (hx : x ∈ e.source) {y : F} (hxy : f x = y) :
    parametrization e y (kernelProjection D R hR x) = x := by
  have h := e.left_inv hx
  rw [he] at h
  simpa only [coordinateMap, parametrization, hxy] using h

/-- The actual level-set neighborhood is homeomorphic to the open parameter
domain. Both carriers are explicit subtypes with their induced topologies. -/
def levelSetHomeomorph {D : E →L[ℝ] F} {R : F →L[ℝ] E}
    {hR : D.comp R = ContinuousLinearMap.id ℝ F} {f : E → F}
    (e : OpenPartialHomeomorph E (D.ker × F))
    (he : (e : E → D.ker × F) = coordinateMap D R hR f) (y : F) :
    {x : E // x ∈ e.source ∧ f x = y} ≃ₜ parameterDomain e y := by
  refine
    { toFun := fun x => ⟨kernelProjection D R hR x, ?_⟩
      invFun := fun v => ⟨parametrization e y v, e.map_target v.property,
        parametrization_equation e he y v.property⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · have h := e.map_source x.property.1
    rw [he] at h
    simpa only [coordinateMap, parameterDomain, mem_ofPred_eq, x.property.2] using h
  · intro x
    exact Subtype.ext (parametrization_kernelProjection e he x.property.1 x.property.2)
  · intro v
    exact Subtype.ext (kernelProjection_parametrization e he y v.property)
  · exact ((kernelProjection D R hR).continuous.comp continuous_subtype_val).subtype_mk _
  · exact (e.symm.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) (fun v => v.property)).subtype_mk _

/-- The local level-set source is open in the actual level subtype. -/
theorem isOpen_levelNeighborhood {D : E →L[ℝ] F} {f : E → F}
    (e : OpenPartialHomeomorph E (D.ker × F)) (y : F) :
    IsOpen {x : {x : E // f x = y} | (x : E) ∈ e.source} :=
  e.open_source.preimage continuous_subtype_val

/-- The inverse ambient chart restricted to a level has the expected actual
Fréchet derivative. -/
theorem fderiv_parametrization {D : E →L[ℝ] F}
    (e : OpenPartialHomeomorph E (D.ker × F))
    (hei : ContDiffOn ℝ ∞ e.symm e.target) (y : F)
    {v : D.ker} (hv : v ∈ parameterDomain e y) :
    fderiv ℝ (parametrization e y) v =
      (fderiv ℝ e.symm (v, y)).comp (ContinuousLinearMap.inl ℝ D.ker F) := by
  have hi := ((hei.contDiffAt (e.open_target.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
  have hin : HasFDerivAt (fun w : D.ker => (w, y))
      (ContinuousLinearMap.inl ℝ D.ker F) v :=
    (hasFDerivAt_id v).prodMk (hasFDerivAt_const y v)
  exact (hi.comp v hin).fderiv

/-- Differentiating BOTH actual local inverse identities identifies the
parametrization derivative with the whole kernel of the current derivative.
The current tangent kernel may differ from the base-point kernel. -/
theorem tangent_equations {D : E →L[ℝ] F} {R : F →L[ℝ] E}
    {hR : D.comp R = ContinuousLinearMap.id ℝ F} {f : E → F}
    (e : OpenPartialHomeomorph E (D.ker × F))
    (he : (e : E → D.ker × F) = coordinateMap D R hR f)
    (hf : ContDiffOn ℝ ∞ f e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (y : F) {v : D.ker} (hv : v ∈ parameterDomain e y) :
    (∀ w : D.ker, fderiv ℝ f (parametrization e y v)
      (fderiv ℝ (parametrization e y) v w) = 0) ∧
    (∀ w : D.ker, kernelProjection D R hR
      (fderiv ℝ (parametrization e y) v w) = w) ∧
    (∀ w : E, fderiv ℝ f (parametrization e y v) w = 0 →
      fderiv ℝ (parametrization e y) v (kernelProjection D R hR w) = w) := by
  let x := parametrization e y v
  let L := fderiv ℝ f x
  let T := fderiv ℝ e.symm (v, y)
  have hx : x ∈ e.source := e.map_target hv
  have hex : e x = (v, y) := e.right_inv hv
  have hfd := ((hf.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hed : HasFDerivAt e ((kernelProjection D R hR).prod L) x := by
    rw [he]
    exact (kernelProjection D R hR).hasFDerivAt.prodMk hfd
  have hid : HasFDerivAt e.symm T (v, y) :=
    ((hei.contDiffAt (e.open_target.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
  have hleft : T.comp ((kernelProjection D R hR).prod L) = ContinuousLinearMap.id ℝ E := by
    have hid' : HasFDerivAt e.symm T (e x) := hex.symm ▸ hid
    have hloc : (e.symm ∘ e) =ᶠ[𝓝 x] id := by
      filter_upwards [e.open_source.mem_nhds hx] with z hz using e.left_inv hz
    exact (hid'.comp x hed).unique ((hasFDerivAt_id x).congr_of_eventuallyEq hloc)
  have hright : ((kernelProjection D R hR).prod L).comp T =
      ContinuousLinearMap.id ℝ (D.ker × F) := by
    have hloc : (e ∘ e.symm) =ᶠ[𝓝 (v, y)] id := by
      filter_upwards [e.open_target.mem_nhds hv] with z hz using e.right_inv hz
    exact (hed.comp (v, y) hid).unique ((hasFDerivAt_id (v, y)).congr_of_eventuallyEq hloc)
  have hphi := fderiv_parametrization e hei y hv
  refine ⟨?_, ?_, ?_⟩
  · intro w
    have h := congrArg (fun A : (D.ker × F) →L[ℝ] (D.ker × F) => (A (w, 0)).2) hright
    rw [hphi]
    exact h
  · intro w
    have h := congrArg (fun A : (D.ker × F) →L[ℝ] (D.ker × F) => (A (w, 0)).1) hright
    rw [hphi]
    exact h
  · intro w hw
    have h := congrArg (fun A : E →L[ℝ] E => A w) hleft
    change T (kernelProjection D R hR w, L w) = w at h
    change L w = 0 at hw
    rw [hw] at h
    rw [hphi]
    exact h

/-- The actual derivative of the level parametrization is a continuous
linear equivalence onto the actual current tangent kernel. Its inverse is
the fixed bounded kernel projection restricted to that current kernel. -/
def tangentEquiv {D : E →L[ℝ] F} {R : F →L[ℝ] E}
    {hR : D.comp R = ContinuousLinearMap.id ℝ F} {f : E → F}
    (e : OpenPartialHomeomorph E (D.ker × F))
    (he : (e : E → D.ker × F) = coordinateMap D R hR f)
    (hf : ContDiffOn ℝ ∞ f e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (y : F) {v : D.ker} (hv : v ∈ parameterDomain e y) :
    D.ker ≃L[ℝ] (fderiv ℝ f (parametrization e y v)).ker := by
  let A := (fderiv ℝ (parametrization e y) v).codRestrict
    (fderiv ℝ f (parametrization e y v)).ker
    (fun w => (tangent_equations e he hf hei y hv).1 w)
  let B := (kernelProjection D R hR).comp
    (fderiv ℝ f (parametrization e y v)).ker.subtypeL
  exact ContinuousLinearEquiv.equivOfInverse A B
    (fun w => (tangent_equations e he hf hei y hv).2.1 w)
    (fun w => Subtype.ext ((tangent_equations e he hf hei y hv).2.2 w w.property))

@[simp] theorem tangentEquiv_coe {D : E →L[ℝ] F} {R : F →L[ℝ] E}
    {hR : D.comp R = ContinuousLinearMap.id ℝ F} {f : E → F}
    (e : OpenPartialHomeomorph E (D.ker × F))
    (he : (e : E → D.ker × F) = coordinateMap D R hR f)
    (hf : ContDiffOn ℝ ∞ f e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (y : F) {v : D.ker} (hv : v ∈ parameterDomain e y) (w : D.ker) :
    (tangentEquiv e he hf hei y hv w : E) = fderiv ℝ (parametrization e y) v w := rfl

/-- The actual base-point kernel coordinate lies in the actual chart domain. -/
theorem basePoint_mem_parameterDomain {D : E →L[ℝ] F} {R : F →L[ℝ] E}
    {hR : D.comp R = ContinuousLinearMap.id ℝ F} {f : E → F}
    (e : OpenPartialHomeomorph E (D.ker × F))
    (he : (e : E → D.ker × F) = coordinateMap D R hR f)
    {a : E} (ha : a ∈ e.source) :
    kernelProjection D R hR a ∈ parameterDomain e (f a) := by
  have h := e.map_source ha
  rw [he] at h
  exact h

/-- At the derivative's own base point, the parametrization derivative is
exactly the actual kernel inclusion. -/
theorem fderiv_parametrization_basePoint {f : E → F} {a : E} {R : F →L[ℝ] E}
    {hR : (fderiv ℝ f a).comp R = ContinuousLinearMap.id ℝ F}
    (e : OpenPartialHomeomorph E ((fderiv ℝ f a).ker × F))
    (he : (e : E → (fderiv ℝ f a).ker × F) = coordinateMap (fderiv ℝ f a) R hR f)
    (hf : ContDiffOn ℝ ∞ f e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (ha : a ∈ e.source) :
    fderiv ℝ (parametrization e (f a)) (kernelProjection (fderiv ℝ f a) R hR a) =
      (fderiv ℝ f a).ker.subtypeL := by
  have hv := basePoint_mem_parameterDomain e he ha
  have hpoint := parametrization_kernelProjection e he ha rfl
  ext w
  have h := (tangent_equations e he hf hei (f a) hv).2.2 (w : E) (by
    rw [hpoint]
    exact w.property)
  rw [kernelProjection_apply_ker] at h
  exact h

section RestrictedMap
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual derivative of an ambient map restricted to the level chart
is its actual restriction to ker(df), transported by the proved tangent CLE. -/
theorem fderiv_restrictedMap {D : E →L[ℝ] F} {R : F →L[ℝ] E}
    {hR : D.comp R = ContinuousLinearMap.id ℝ F} {f : E → F}
    (e : OpenPartialHomeomorph E (D.ker × F))
    (he : (e : E → D.ker × F) = coordinateMap D R hR f)
    (hf : ContDiffOn ℝ ∞ f e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (y : F) {v : D.ker} (hv : v ∈ parameterDomain e y)
    {g : E → Z} (hg : DifferentiableAt ℝ g (parametrization e y v)) :
    fderiv ℝ (g ∘ parametrization e y) v =
      ((fderiv ℝ g (parametrization e y v)).comp
        (fderiv ℝ f (parametrization e y v)).ker.subtypeL).comp
        (tangentEquiv e he hf hei y hv).toContinuousLinearMap := by
  have hp := ((contDiffOn_parametrization e hei y).contDiffAt
    ((isOpen_parameterDomain e y).mem_nhds hv)).differentiableAt (by simp)
  rw [fderiv_comp v hg hp]
  rfl

/-- Fredholmness in the level chart is equivalent to Fredholmness of the
actual restricted ambient derivative. -/
theorem isFredholm_fderiv_restrictedMap_iff {D : E →L[ℝ] F} {R : F →L[ℝ] E}
    {hR : D.comp R = ContinuousLinearMap.id ℝ F} {f : E → F}
    (e : OpenPartialHomeomorph E (D.ker × F))
    (he : (e : E → D.ker × F) = coordinateMap D R hR f)
    (hf : ContDiffOn ℝ ∞ f e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (y : F) {v : D.ker} (hv : v ∈ parameterDomain e y)
    {g : E → Z} (hg : DifferentiableAt ℝ g (parametrization e y v)) :
    (fderiv ℝ (g ∘ parametrization e y) v).IsFredholm ↔
      ((fderiv ℝ g (parametrization e y v)).comp
        (fderiv ℝ f (parametrization e y v)).ker.subtypeL).IsFredholm := by
  rw [fderiv_restrictedMap e he hf hei y hv hg]
  exact ContinuousLinearMap.isFredholm_comp_equiv

/-- Intrinsic level-set regularity agrees with actual chart regularity. -/
theorem surjective_fderiv_restrictedMap_iff {D : E →L[ℝ] F} {R : F →L[ℝ] E}
    {hR : D.comp R = ContinuousLinearMap.id ℝ F} {f : E → F}
    (e : OpenPartialHomeomorph E (D.ker × F))
    (he : (e : E → D.ker × F) = coordinateMap D R hR f)
    (hf : ContDiffOn ℝ ∞ f e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (y : F) {v : D.ker} (hv : v ∈ parameterDomain e y)
    {g : E → Z} (hg : DifferentiableAt ℝ g (parametrization e y v)) :
    Function.Surjective (fderiv ℝ (g ∘ parametrization e y) v) ↔
      Function.Surjective ((fderiv ℝ g (parametrization e y v)).comp
        (fderiv ℝ f (parametrization e y v)).ker.subtypeL) := by
  rw [fderiv_restrictedMap e he hf hei y hv hg]
  constructor
  · intro h z
    obtain ⟨w, hw⟩ := h z
    exact ⟨tangentEquiv e he hf hei y hv w, hw⟩
  · exact fun h => h.comp (tangentEquiv e he hf hei y hv).surjective

end RestrictedMap

end IndexTheory.Index.SplitSubmersionLevelSet

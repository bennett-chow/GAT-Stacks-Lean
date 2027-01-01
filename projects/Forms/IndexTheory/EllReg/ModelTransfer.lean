import IndexTheory.EllReg.ClosedModel
import IndexTheory.DeRham.CompactSupportCutoff
import IndexTheory.Geometry.CollarOmegaPlus
import IndexTheory.Geometry.CollarNeckPush
import IndexTheory.Geometry.CollarPull
import IndexTheory.Integration.TopFormChangeVariables
import IndexTheory.Integration.TopFormOpenRestriction
import IndexTheory.Integration.MetricFormL2Pairing

/-!
# Transferring forms between `U` and its closed model

For an isometric model `M : IsoModel g o p` (`Ψ : V ≃ V'`, isometric on `W`) and a smooth cutoff
`cU` with `tsupport cU ⊆ W`, `pullForm M cU φ = cU · Ψ^*(φ|_{V'})` (extended by zero) pulls forms
on `S⁴` back to `U`. It commutes with every pointwise-natural operator (the Hodge stars,
`pullForm_natural`) and, on forms supported where `cU = 1`, with `d`.
-/

noncomputable section

open Set Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace EllReg

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "𝓘₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

variable {U : Type} [TopologicalSpace U] [ChartedSpace E4 U] [IsManifold 𝓘₄ ∞ U] [T2Space U]
  {g : SmoothRiemannianMetric 𝓘₄ U} {o : ManifoldOrientation 𝓘₄ U 4} {p : U}
  (M : IsoModel g o p) (cU : C^∞⟮𝓘₄, U; 𝓘(ℝ), ℝ⟯) (hcU : tsupport cU ⊆ M.W)

theorem smul_comp_add_alt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ} (c : ℝ) (A B : X [⋀^Fin k]→L[ℝ] ℝ)
    (L : Y →L[ℝ] X) :
    c • (A + B).compContinuousLinearMap L =
      c • A.compContinuousLinearMap L + c • B.compContinuousLinearMap L := by
  ext v
  simp [mul_add]

theorem smul_comp_smul_alt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ} (a c : ℝ) (A : X [⋀^Fin k]→L[ℝ] ℝ)
    (L : Y →L[ℝ] X) :
    c • (a • A).compContinuousLinearMap L = a • c • A.compContinuousLinearMap L := by
  ext v
  simp only [ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
  ring

theorem smul_comp_zero_alt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ} (c : ℝ) (L : Y →L[ℝ] X) :
    c • (0 : X [⋀^Fin k]→L[ℝ] ℝ).compContinuousLinearMap L = 0 := by
  ext v
  simp

theorem smul_comp_alt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ} (c : ℝ) (A : X [⋀^Fin k]→L[ℝ] ℝ)
    (L : Y →L[ℝ] X) :
    (c • A).compContinuousLinearMap L = c • A.compContinuousLinearMap L := by
  ext v
  simp

theorem zero_comp_alt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ} (L : Y →L[ℝ] X) :
    (0 : X [⋀^Fin k]→L[ℝ] ℝ).compContinuousLinearMap L = 0 := by
  ext v
  simp

/-- **Pulling a form on `S⁴` back to `U`**: `cU · Ψ^*(φ|_{V'})`, extended by zero. -/
def pullForm {k : ℕ} (φ : DifferentialForm 𝓘₄ S4 k) : DifferentialForm 𝓘₄ U k :=
  DeRham.cutoffForm 𝓘₄ M.V
    (DifferentialForm.pullback M.Ψ M.Ψ.contMDiff (DeRham.restrictOpens 𝓘₄ M.V' k φ)) cU
    (hcU.trans M.W_subset)

theorem pullForm_apply_of_mem {k : ℕ} (φ : DifferentialForm 𝓘₄ S4 k) {x : U} (hx : x ∈ M.V) :
    pullForm M cU hcU φ x = cU x • (φ (M.Ψ ⟨x, hx⟩)).compContinuousLinearMap
      (mfderiv 𝓘₄ 𝓘₄ M.Ψ ⟨x, hx⟩) := by
  rw [pullForm, DeRham.cutoffForm_apply, DeRham.extendByZero_of_mem _ _ hx,
    DifferentialForm.pullback_apply, DeRham.restrictOpens_apply]
  rfl

theorem pullForm_apply_of_eq_zero {k : ℕ} (φ : DifferentialForm 𝓘₄ S4 k) {x : U}
    (hx : cU x = 0) : pullForm M cU hcU φ x = 0 := by
  rw [pullForm, DeRham.cutoffForm_apply, hx, zero_smul]
  rfl

theorem pullForm_add {k : ℕ} (φ φ' : DifferentialForm 𝓘₄ S4 k) :
    pullForm M cU hcU (φ + φ') = pullForm M cU hcU φ + pullForm M cU hcU φ' := by
  apply ContMDiffSection.ext
  intro x
  rw [DifferentialForm.add_apply]
  by_cases hx : x ∈ M.V
  · rw [pullForm_apply_of_mem M cU hcU _ hx, pullForm_apply_of_mem M cU hcU _ hx,
      pullForm_apply_of_mem M cU hcU _ hx]
    exact smul_comp_add_alt _ _ _ _
  · have h0 : cU x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (M.W_subset (hcU h))
    rw [pullForm_apply_of_eq_zero M cU hcU _ h0, pullForm_apply_of_eq_zero M cU hcU _ h0,
      pullForm_apply_of_eq_zero M cU hcU _ h0, add_zero]

theorem pullForm_smul {k : ℕ} (c : ℝ) (φ : DifferentialForm 𝓘₄ S4 k) :
    pullForm M cU hcU (c • φ) = c • pullForm M cU hcU φ := by
  apply ContMDiffSection.ext
  intro x
  rw [DifferentialForm.smul_apply]
  by_cases hx : x ∈ M.V
  · rw [pullForm_apply_of_mem M cU hcU _ hx, pullForm_apply_of_mem M cU hcU _ hx]
    exact smul_comp_smul_alt _ _ _ _
  · have h0 : cU x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (M.W_subset (hcU h))
    rw [pullForm_apply_of_eq_zero M cU hcU _ h0, pullForm_apply_of_eq_zero M cU hcU _ h0,
      smul_zero]

/-- The differential of `Ψ` as a linear equivalence. -/
def dΨ (x : M.V) : TangentSpace 𝓘₄ x ≃L[ℝ] TangentSpace 𝓘₄ (M.Ψ x) :=
  M.Ψ.mfderivToContinuousLinearEquiv (by simp) x

theorem dΨ_apply (x : M.V) (v : TangentSpace 𝓘₄ x) : dΨ M x v = mfderiv 𝓘₄ 𝓘₄ M.Ψ x v := rfl

/-- **Pointwise-natural operators commute with `pullForm`.** -/
theorem pullForm_natural {k l : ℕ}
    (SN : DifferentialForm 𝓘₄ U k → DifferentialForm 𝓘₄ U l)
    (SM : DifferentialForm 𝓘₄ S4 k →ₗ[ℝ] DifferentialForm 𝓘₄ S4 l)
    (hnat : ∀ (x : U) (y : S4) (L : TangentSpace 𝓘₄ x ≃L[ℝ] TangentSpace 𝓘₄ y),
      (∀ v w, M.gN.inner y (L v) (L w) = g.inner x v w) →
      Orientation.map (Fin 4) L.toLinearEquiv (o.orientation x) = M.oN.orientation y →
      ∀ α w, w x = (α y).compContinuousLinearMap L.toContinuousLinearMap →
        SN w x = (SM α y).compContinuousLinearMap L.toContinuousLinearMap)
    (hzN : ∀ w x, w x = 0 → SN w x = 0) (φ : DifferentialForm 𝓘₄ S4 k) :
    pullForm M cU hcU (SM φ) = SN (pullForm M cU hcU φ) := by
  apply ContMDiffSection.ext
  intro x
  by_cases hx0 : cU x = 0
  · rw [pullForm_apply_of_eq_zero M cU hcU _ hx0,
      hzN _ x (pullForm_apply_of_eq_zero M cU hcU _ hx0)]
  · have hxt : x ∈ tsupport cU := subset_tsupport _ hx0
    have hxW : x ∈ M.W := hcU hxt
    have hxV : x ∈ M.V := M.W_subset hxW
    let x' : M.V := ⟨x, hxV⟩
    have hiso : ∀ v w, M.gN.inner (M.Ψ x' : S4) (dΨ M x' v) (dΨ M x' w) = g.inner x v w :=
      fun v w => M.isometry x' hxW v w
    have hor : Orientation.map (Fin 4) (dΨ M x').toLinearEquiv (o.orientation x) =
        M.oN.orientation (M.Ψ x' : S4) := M.preserves x'
    have hw : pullForm M cU hcU φ x =
        ((cU x • φ) (M.Ψ x' : S4)).compContinuousLinearMap (dΨ M x').toContinuousLinearMap := by
      rw [pullForm_apply_of_mem M cU hcU φ hxV, DifferentialForm.smul_apply]
      rfl
    have key := hnat x (M.Ψ x' : S4) (dΨ M x') hiso hor (cU x • φ) _ hw
    rw [key, pullForm_apply_of_mem M cU hcU (SM φ) hxV, map_smul, DifferentialForm.smul_apply]
    rfl

/-! ### The Hodge stars -/

theorem pullForm_hodgeStarZeroForm4 (φ : DifferentialForm 𝓘₄ S4 0) :
    pullForm M cU hcU (metricHodgeStarZeroForm4 M.gN M.oN φ) =
      metricHodgeStarZeroForm4 g o (pullForm M cU hcU φ) :=
  pullForm_natural M cU hcU (metricHodgeStarZeroForm4 g o) (metricHodgeStarZeroForm4 M.gN M.oN)
    (fun _ _ L hL ho α w hw => metricHodgeStarZeroForm4_naturalAt M.gN g M.oN o L hL ho α w hw)
    (fun _ _ h => metricHodgeStarZeroForm4_apply_eq_zero g o h) φ

theorem pullForm_hodgeStarOneForm (φ : DifferentialForm 𝓘₄ S4 1) :
    pullForm M cU hcU (metricHodgeStarOneForm M.gN M.oN φ) =
      metricHodgeStarOneForm g o (pullForm M cU hcU φ) :=
  pullForm_natural M cU hcU (metricHodgeStarOneForm g o)
    (metricHodgeStarOneForm M.gN M.oN).toLinearMap
    (fun _ _ L hL ho α w hw => metricHodgeStarOneForm_naturalAt M.gN g M.oN o L hL ho α w hw)
    (fun _ _ h => metricHodgeStarOneForm_apply_eq_zero g o h) φ

theorem pullForm_hodgeStarTwoForm (φ : DifferentialForm 𝓘₄ S4 2) :
    pullForm M cU hcU (metricHodgeStarTwoForm M.gN M.oN φ) =
      metricHodgeStarTwoForm g o (pullForm M cU hcU φ) :=
  pullForm_natural M cU hcU (metricHodgeStarTwoForm g o)
    (metricHodgeStarTwoForm M.gN M.oN).toLinearMap
    (fun _ _ L hL ho α w hw => metricHodgeStarTwoForm_naturalAt M.gN g M.oN o L hL ho α w hw)
    (fun _ _ h => metricHodgeStarTwoForm_apply_eq_zero g o h) φ

theorem pullForm_hodgeStarThreeForm (φ : DifferentialForm 𝓘₄ S4 3) :
    pullForm M cU hcU (metricHodgeStarThreeForm M.gN M.oN φ) =
      metricHodgeStarThreeForm g o (pullForm M cU hcU φ) :=
  pullForm_natural M cU hcU (metricHodgeStarThreeForm g o)
    (metricHodgeStarThreeForm M.gN M.oN).toLinearMap
    (fun _ _ L hL ho α w hw => metricHodgeStarThreeForm_naturalAt M.gN g M.oN o L hL ho α w hw)
    (fun _ _ h => metricHodgeStarThreeForm_apply_eq_zero g o h) φ

theorem pullForm_hodgeStarFourForm (φ : DifferentialForm 𝓘₄ S4 4) :
    pullForm M cU hcU (metricHodgeStarFourForm M.gN M.oN φ) =
      metricHodgeStarFourForm g o (pullForm M cU hcU φ) :=
  pullForm_natural M cU hcU (metricHodgeStarFourForm g o) (metricHodgeStarFourForm M.gN M.oN)
    (fun _ _ L hL ho α w hw => metricHodgeStarFourForm_naturalAt M.gN g M.oN o L hL ho α w hw)
    (fun _ _ h => metricHodgeStarFourForm_apply_eq_zero g o h) φ

/-! ### Supports and the exterior derivative -/

/-- `φ` vanishes outside `Ψ(C₀)`. -/
def SupportedIn (C₀ : Set U) {k : ℕ} (φ : DifferentialForm 𝓘₄ S4 k) : Prop :=
  (∀ x : M.V, (x : U) ∉ C₀ → φ (M.Ψ x) = 0) ∧ ∀ y : S4, y ∉ (M.V' : Set S4) → φ y = 0

/-- The image `Ψ(C₀)` as a subset of `S⁴`. -/
def imageSet (C₀ : Set U) : Set S4 := (fun z : M.V => (M.Ψ z : S4)) '' (Subtype.val ⁻¹' C₀)

theorem isCompact_imageSet {C₀ : Set U} (hC₀ : IsCompact C₀) (hC₀V : C₀ ⊆ M.V) :
    IsCompact (imageSet M C₀) := by
  refine IsCompact.image ?_ (continuous_subtype_val.comp M.Ψ.continuous)
  exact (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
    (by rw [Subtype.range_coe]; exact hC₀V)).mpr hC₀

theorem SupportedIn.eq_zero_of_not_mem {C₀ : Set U} {k : ℕ} {φ : DifferentialForm 𝓘₄ S4 k}
    (hφ : SupportedIn M C₀ φ) {y : S4} (hy : y ∉ imageSet M C₀) : φ y = 0 := by
  by_cases hyV : y ∈ (M.V' : Set S4)
  · obtain ⟨x, hx⟩ := M.Ψ.surjective ⟨y, hyV⟩
    have hx' : (M.Ψ x : S4) = y := congrArg Subtype.val hx
    have hxC : (x : U) ∉ C₀ := fun h => hy ⟨x, h, hx'⟩
    have := hφ.1 x hxC
    rwa [hx'] at this
  · exact hφ.2 y hyV

theorem SupportedIn.exteriorDerivative {C₀ : Set U} (hC₀ : IsCompact C₀) (hC₀V : C₀ ⊆ M.V)
    {k : ℕ} {φ : DifferentialForm 𝓘₄ S4 k} (hφ : SupportedIn M C₀ φ) :
    SupportedIn M C₀ (DifferentialForm.exteriorDerivative φ) := by
  have hK := (isCompact_imageSet M hC₀ hC₀V).isClosed
  have hz : ∀ y ∉ imageSet M C₀, DifferentialForm.exteriorDerivative φ y = 0 := fun y hy =>
    exteriorDerivative_apply_eq_zero_of_isOpen hK.isOpen_compl
      (fun z hz => hφ.eq_zero_of_not_mem M hz) hy
  refine ⟨fun x hx => hz _ ?_, fun y hy => hz _ ?_⟩
  · rintro ⟨x', hx', he⟩
    have : x' = x := M.Ψ.injective (Subtype.ext he)
    exact hx (this ▸ hx')
  · rintro ⟨x', -, he⟩
    exact hy (he ▸ (M.Ψ x').property)

/-- Where `cU = 1` on an open set `O ⊆ V`, the restriction of `pullForm φ` to `O` is the
restriction of `Ψ^*φ`. -/
theorem restrictOpens_pullForm {O : Opens U} (hOV : O ≤ M.V) (hO1 : ∀ x ∈ O, cU x = 1) {k : ℕ}
    (φ : DifferentialForm 𝓘₄ S4 k) :
    DeRham.restrictOpens 𝓘₄ O k (pullForm M cU hcU φ) =
      DeRham.restrictIncl 𝓘₄ hOV k
        (DifferentialForm.pullback M.Ψ M.Ψ.contMDiff (DeRham.restrictOpens 𝓘₄ M.V' k φ)) := by
  apply ContMDiffSection.ext
  intro q
  rw [DeRham.restrictOpens_apply, DeRham.restrictIncl_apply, pullForm, DeRham.cutoffForm_apply,
    hO1 q q.2, one_smul]

/-- **`pullForm` commutes with `d`** on forms supported in `Ψ(C₀)`, `C₀` compact inside an open
set where `cU = 1`. -/
theorem pullForm_exteriorDerivative {C₀ : Set U} (hC₀ : IsCompact C₀) {O : Opens U}
    (hC₀O : C₀ ⊆ O) (hOV : O ≤ M.V) (hO1 : ∀ x ∈ O, cU x = 1) {k : ℕ}
    {φ : DifferentialForm 𝓘₄ S4 k} (hφ : SupportedIn M C₀ φ) :
    pullForm M cU hcU (DifferentialForm.exteriorDerivative φ) =
      DifferentialForm.exteriorDerivative (pullForm M cU hcU φ) := by
  have hC₀V : C₀ ⊆ M.V := hC₀O.trans hOV
  have hdφ := hφ.exteriorDerivative M hC₀ hC₀V
  -- `pullForm` of a form supported in `Ψ(C₀)` vanishes off `C₀`
  have hvan : ∀ {j : ℕ} {ψ : DifferentialForm 𝓘₄ S4 j}, SupportedIn M C₀ ψ →
      ∀ z ∉ C₀, pullForm M cU hcU ψ z = 0 := by
    intro j ψ hψ z hz
    by_cases hzV : z ∈ M.V
    · rw [pullForm_apply_of_mem M cU hcU ψ hzV, hψ.1 ⟨z, hzV⟩ hz]
      exact smul_comp_zero_alt _ _
    · exact pullForm_apply_of_eq_zero M cU hcU ψ
        (image_eq_zero_of_notMem_tsupport fun h => hzV (M.W_subset (hcU h)))
  apply ContMDiffSection.ext
  intro x
  by_cases hxO : x ∈ O
  · have h1 := DeRham.exteriorDerivative_restrictOpens 𝓘₄ O (pullForm M cU hcU φ)
    rw [restrictOpens_pullForm M cU hcU hOV hO1, DeRham.exteriorDerivative_restrictIncl,
      ← DifferentialForm.exteriorDerivative_pullback, DeRham.exteriorDerivative_restrictOpens,
      ← restrictOpens_pullForm M cU hcU hOV hO1] at h1
    have h2 := congrArg (fun γ : DifferentialForm 𝓘₄ O (k + 1) => γ ⟨x, hxO⟩) h1
    simp only [DeRham.restrictOpens_apply] at h2
    exact h2
  · have hxC : x ∉ C₀ := fun h => hxO (hC₀O h)
    rw [hvan hdφ x hxC]
    exact (exteriorDerivative_apply_eq_zero_of_isOpen hC₀.isClosed.isOpen_compl
      (fun z hz => hvan hφ z hz) hxC).symm

/-! ### `L²` pairings -/

section L2

open MeasureTheory DifferentialGeometry.Integral.Measure

/-- A smooth function times a form. -/
def fnSmul {X : Type*} [TopologicalSpace X] [ChartedSpace E4 X] [IsManifold 𝓘₄ ∞ X] {k : ℕ}
    (F : X → ℝ) (hF : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ F) (η : DifferentialForm 𝓘₄ X k) :
    DifferentialForm 𝓘₄ X k :=
  ⟨fun x => F x • η x, fun x => (hF x).smul_section (η.contMDiff x)⟩

theorem fnSmul_apply {X : Type*} [TopologicalSpace X] [ChartedSpace E4 X] [IsManifold 𝓘₄ ∞ X]
    {k : ℕ} (F : X → ℝ) (hF : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ F) (η : DifferentialForm 𝓘₄ X k) (x : X) :
    fnSmul F hF η x = F x • η x := rfl

section Measure

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E4 X] [IsManifold 𝓘₄ ∞ X] [T2Space X]
  [SigmaCompactSpace X]

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- `∫ F dvol = ∫ F · vol` (top-form integral). -/
theorem integral_eq_integralTopForm (G : SmoothRiemannianMetric 𝓘₄ X)
    (oG : ManifoldOrientation 𝓘₄ X 4) (F : X → ℝ) (hF : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ F) :
    ∫ x, F x ∂riemannianVolumeMeasure (I := 𝓘₄) (M := X) G =
      integralTopForm G oG (fnSmul F hF (metricVolumeForm G oG)) := by
  unfold integralTopForm
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact (topFormDensity_eq_of_eq_smul G oG _ x (F x) (by
    rw [fnSmul_apply, metricVolumeForm_apply])).symm

/-- A top form vanishing off `s` integrates over `s` to its full integral. -/
theorem integralTopFormOn_eq_of_vanish (G : SmoothRiemannianMetric 𝓘₄ X)
    (oG : ManifoldOrientation 𝓘₄ X 4) (η : DifferentialForm 𝓘₄ X 4) (s : Set X)
    (hη : ∀ x ∉ s, η x = 0) : integralTopFormOn G oG η s = integralTopForm G oG η := by
  unfold integralTopFormOn integralTopForm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  exact topFormDensity_eq_of_eq_smul G oG η x 0 (by rw [hη x hx, zero_smul])

end Measure

variable [SigmaCompactSpace U]

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

/-- **`pullForm` is an `L²` isometry** on forms supported in `Ψ(C₀)`, `C₀` compact where
`cU = 1`. -/
theorem metricFormL2Inner_pullForm {C₀ : Set U} (hC₀1 : ∀ x ∈ C₀, cU x = 1)
    {k : ℕ} {φ φ' : DifferentialForm 𝓘₄ S4 k} (hφ : SupportedIn M C₀ φ)
    (hφ' : SupportedIn M C₀ φ') :
    metricFormL2Inner g (pullForm M cU hcU φ) (pullForm M cU hcU φ') =
      metricFormL2Inner M.gN φ φ' := by
  have hC₀W : C₀ ⊆ M.W := fun x hx =>
    hcU (subset_tsupport _ (Function.mem_support.mpr (by rw [hC₀1 x hx]; exact one_ne_zero)))
  have hcU0 : ∀ {x : U}, x ∉ M.W → cU x = 0 := fun hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hcU h)
  have hC₀V : C₀ ⊆ M.V := hC₀W.trans M.W_subset
  let _ : SigmaCompactSpace M.V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen 𝓘₄ M.V.isOpen)
  let _ : SigmaCompactSpace M.V' := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen 𝓘₄ M.V'.isOpen)
  set FN : S4 → ℝ := fun y => metricExteriorInnerAt M.gN y (φ y) (φ' y) with hFN
  have hFNs : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ FN := contMDiff_metricExteriorInnerAt M.gN φ φ'
  set FU : U → ℝ := fun x =>
    metricExteriorInnerAt g x (pullForm M cU hcU φ x) (pullForm M cU hcU φ' x) with hFU
  have hFUs : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ FU := contMDiff_metricExteriorInnerAt g _ _
  -- the pointwise identity on `V`
  have hFV : ∀ x : M.V, FU x = FN (M.Ψ x) := by
    intro x
    by_cases hxC : (x : U) ∈ C₀
    · have hxW : (x : U) ∈ M.W := hC₀W hxC
      have h1 := hC₀1 x hxC
      rw [hFU, hFN]
      dsimp only
      rw [pullForm_apply_of_mem M cU hcU φ x.2, pullForm_apply_of_mem M cU hcU φ' x.2, h1,
        one_smul, one_smul]
      exact metricExteriorInnerAt_comp_isometry' g M.gN (n := 3) o x (M.Ψ x : S4) (dΨ M x)
        (fun v w => M.isometry x hxW v w) (φ (M.Ψ x)) (φ' (M.Ψ x))
    · have h0 := hφ.1 x hxC
      have h0' := hφ'.1 x hxC
      rw [hFU, hFN]
      dsimp only
      have hp0 : pullForm M cU hcU φ x = 0 := by
        rw [pullForm_apply_of_mem M cU hcU φ x.2, h0]
        exact smul_comp_zero_alt _ _
      rw [h0, metricExteriorInnerAt_zero_left, hp0, metricExteriorInnerAt_zero_left]
  have hFU0 : ∀ x : U, x ∉ C₀ → FU x = 0 := by
    intro x hx
    by_cases hxV : x ∈ M.V
    · rw [hFV ⟨x, hxV⟩]
      show metricExteriorInnerAt M.gN _ (φ _) (φ' _) = 0
      rw [hφ.1 ⟨x, hxV⟩ hx, metricExteriorInnerAt_zero_left]
    · show metricExteriorInnerAt g x _ _ = 0
      rw [pullForm_apply_of_eq_zero M cU hcU φ (hcU0 fun h => hxV (M.W_subset h)),
        metricExteriorInnerAt_zero_left]
  set etaU := fnSmul FU hFUs (metricVolumeForm g o)
  set etaN := fnSmul FN hFNs (metricVolumeForm M.gN M.oN)
  have hetaU0 : ∀ x ∉ (M.V : Set U), etaU x = 0 := fun x hx => by
    rw [fnSmul_apply, hFU0 x (fun h => hx (hC₀V h)), zero_smul]
  have hetaN0 : ∀ y ∉ (M.V' : Set S4), etaN y = 0 := fun y hy => by
    rw [fnSmul_apply]
    show metricExteriorInnerAt M.gN y (φ y) (φ' y) • _ = 0
    rw [hφ.2 y hy, metricExteriorInnerAt_zero_left, zero_smul]
  -- pull back along `Ψ`
  have hpb : DifferentialForm.pullback (Subtype.val : M.V → U) contMDiff_subtype_val etaU =
      DifferentialForm.pullback M.Ψ M.Ψ.contMDiff
        (DifferentialForm.pullback (Subtype.val : M.V' → S4) contMDiff_subtype_val etaN) := by
    apply ContMDiffSection.ext
    intro x
    rw [DeRham.pullback_subtype_val_apply, DifferentialForm.pullback_apply,
      DeRham.pullback_subtype_val_apply, fnSmul_apply, fnSmul_apply, hFV x]
    by_cases hxW : (x : U) ∈ M.W
    · have hvol := metricVolumeFormAt_map g M.gN o M.oN x (M.Ψ x : S4) (dΨ M x)
        (fun v w => M.isometry x hxW v w) (M.preserves x)
      rw [metricVolumeForm_apply, metricVolumeForm_apply, ← hvol]
      exact (smul_comp_alt _ _ _).symm
    · have hxC : (x : U) ∉ C₀ := fun h => hxW (hC₀W h)
      have hz : FN (M.Ψ x) = 0 := by
        show metricExteriorInnerAt M.gN _ (φ _) (φ' _) = 0
        rw [hφ.1 x hxC, metricExteriorInnerAt_zero_left]
      rw [hz, zero_smul, zero_smul]
      exact (zero_comp_alt _).symm
  calc metricFormL2Inner g (pullForm M cU hcU φ) (pullForm M cU hcU φ')
      = ∫ x, FU x ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g := rfl
    _ = integralTopForm g o etaU := integral_eq_integralTopForm g o FU hFUs
    _ = integralTopFormOn g o etaU M.V := (integralTopFormOn_eq_of_vanish g o etaU _ hetaU0).symm
    _ = integralTopForm (g.restrictOpen M.V) (o.restrictOpen M.V)
          (DifferentialForm.pullback (Subtype.val : M.V → U) contMDiff_subtype_val etaU) :=
        (integralTopForm_restrictOpen g o M.V etaU).symm
    _ = integralTopForm (M.gN.restrictOpen M.V') (M.oN.restrictOpen M.V')
          (DifferentialForm.pullback (Subtype.val : M.V' → S4) contMDiff_subtype_val etaN) := by
        rw [hpb]
        exact integralTopForm_pullback _ _ M.Ψ _ _ M.preserves _
    _ = integralTopFormOn M.gN M.oN etaN M.V' := integralTopForm_restrictOpen M.gN M.oN M.V' etaN
    _ = integralTopForm M.gN M.oN etaN := integralTopFormOn_eq_of_vanish M.gN M.oN etaN _ hetaN0
    _ = metricFormL2Inner M.gN φ φ' := (integral_eq_integralTopForm M.gN M.oN FN hFNs).symm

end L2

/-! ### Supports of the operators, pushing forms forward, the Laplacian -/

section Ops

theorem SupportedIn.of_pointwise {C₀ : Set U} {k l : ℕ} {φ : DifferentialForm 𝓘₄ S4 k}
    {ψ : DifferentialForm 𝓘₄ S4 l} (hφ : SupportedIn M C₀ φ) (h : ∀ y, φ y = 0 → ψ y = 0) :
    SupportedIn M C₀ ψ :=
  ⟨fun x hx => h _ (hφ.1 x hx), fun y hy => h y (hφ.2 y hy)⟩

theorem SupportedIn.neg {C₀ : Set U} {k : ℕ} {φ : DifferentialForm 𝓘₄ S4 k}
    (hφ : SupportedIn M C₀ φ) : SupportedIn M C₀ (-φ) :=
  hφ.of_pointwise M fun y h => by rw [DifferentialForm.neg_apply, h, smul_zero]

theorem SupportedIn.star2 {C₀ : Set U} {φ : DifferentialForm 𝓘₄ S4 2}
    (hφ : SupportedIn M C₀ φ) : SupportedIn M C₀ (metricHodgeStarTwoForm M.gN M.oN φ) :=
  hφ.of_pointwise M fun _ h => metricHodgeStarTwoForm_apply_eq_zero M.gN M.oN h

theorem SupportedIn.star3 {C₀ : Set U} {φ : DifferentialForm 𝓘₄ S4 3}
    (hφ : SupportedIn M C₀ φ) : SupportedIn M C₀ (metricHodgeStarThreeForm M.gN M.oN φ) :=
  hφ.of_pointwise M fun _ h => metricHodgeStarThreeForm_apply_eq_zero M.gN M.oN h

theorem pullForm_neg {k : ℕ} (φ : DifferentialForm 𝓘₄ S4 k) :
    pullForm M cU hcU (-φ) = -pullForm M cU hcU φ := by
  rw [show -φ = (-1 : ℝ) • φ from (neg_one_smul ℝ φ).symm, pullForm_smul, neg_one_smul]

/-- **The pullback commutes with the two-form Hodge Laplacian** on forms supported in `Ψ(C₀)`. -/
theorem pullForm_hodgeLaplacianTwoForm {C₀ : Set U} (hC₀ : IsCompact C₀) {O : Opens U}
    (hC₀O : C₀ ⊆ O) (hOV : O ≤ M.V) (hO1 : ∀ x ∈ O, cU x = 1)
    {φ : DifferentialForm 𝓘₄ S4 2} (hφ : SupportedIn M C₀ φ) :
    pullForm M cU hcU (metricHodgeLaplacianTwoForm M.gN M.oN φ) =
      metricHodgeLaplacianTwoForm g o (pullForm M cU hcU φ) := by
  have hC₀V : C₀ ⊆ M.V := hC₀O.trans hOV
  have hd := fun {k : ℕ} {ψ : DifferentialForm 𝓘₄ S4 k} (hψ : SupportedIn M C₀ ψ) =>
    pullForm_exteriorDerivative M cU hcU hC₀ hC₀O hOV hO1 hψ
  have s1 := hφ.star2 M
  have s2 := s1.exteriorDerivative M hC₀ hC₀V
  have s3 := s2.star3 M
  have s4 := s3.neg M
  have t1 := hφ.exteriorDerivative M hC₀ hC₀V
  have t2 := t1.star3 M
  have t3 := t2.exteriorDerivative M hC₀ hC₀V
  have t4 := t3.star2 M
  rw [metricHodgeLaplacianTwoForm_apply, metricHodgeLaplacianTwoForm_apply,
    metricCodifferentialTwoForm_apply, metricCodifferentialThreeForm_apply,
    metricCodifferentialTwoForm_apply, metricCodifferentialThreeForm_apply, pullForm_add,
    hd s4, pullForm_neg, pullForm_hodgeStarThreeForm, hd s1, pullForm_hodgeStarTwoForm,
    pullForm_neg, pullForm_hodgeStarTwoForm, hd t2, pullForm_hodgeStarThreeForm, hd hφ]

theorem mfderiv_symm_comp_apply (x : M.V) (v : TangentSpace 𝓘₄ x) :
    mfderiv 𝓘₄ 𝓘₄ M.Ψ.symm (M.Ψ x) (mfderiv 𝓘₄ 𝓘₄ M.Ψ x v) = v := by
  have h1 : mfderiv 𝓘₄ 𝓘₄ (M.Ψ.symm ∘ M.Ψ) x =
      (mfderiv 𝓘₄ 𝓘₄ M.Ψ.symm (M.Ψ x)).comp (mfderiv 𝓘₄ 𝓘₄ M.Ψ x) :=
    mfderiv_comp x (M.Ψ.symm.contMDiff.mdifferentiableAt (by simp))
      (M.Ψ.contMDiff.mdifferentiableAt (by simp))
  have h2 : (M.Ψ.symm ∘ M.Ψ : M.V → M.V) = id := funext M.Ψ.symm_apply_apply
  rw [h2, mfderiv_id] at h1
  exact (congrArg (fun L => L v) h1).symm

/-- **Every form supported in `C₀` is a pullback** of a form supported in `Ψ(C₀)`. -/
theorem exists_pullForm_eq {C₀ : Set U} (hC₀ : IsCompact C₀) (hC₀1 : ∀ x ∈ C₀, cU x = 1)
    {k : ℕ} (ψ : DifferentialForm 𝓘₄ U k) (hψ : ∀ x ∉ C₀, ψ x = 0) :
    ∃ φ : DifferentialForm 𝓘₄ S4 k, SupportedIn M C₀ φ ∧ pullForm M cU hcU φ = ψ := by
  have hC₀W : C₀ ⊆ M.W := fun x hx =>
    hcU (subset_tsupport _ (Function.mem_support.mpr (by rw [hC₀1 x hx]; exact one_ne_zero)))
  have hC₀V : C₀ ⊆ M.V := hC₀W.trans M.W_subset
  set K := imageSet M C₀
  have hK : IsCompact K := isCompact_imageSet M hC₀ hC₀V
  have hKV' : K ⊆ (M.V' : Set S4) := by
    rintro _ ⟨x, -, rfl⟩
    exact (M.Ψ x).property
  obtain ⟨W₀, hW₀o, hKW₀, hW₀cl⟩ := normal_exists_closure_subset hK.isClosed M.V'.isOpen hKV'
  obtain ⟨cN, hcN1, hcN0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘₄) (M := S4) (n := (⊤ : ℕ∞)) hK.isClosed (hKW₀.trans hW₀o.interior_eq.ge)
  have hcNs : tsupport (cN : S4 → ℝ) ⊆ (M.V' : Set S4) := by
    apply (closure_mono ?_).trans hW₀cl
    intro y hy
    by_contra hyW
    exact hy (hcN0 y hyW)
  have hcNK : ∀ y ∈ K, cN y = 1 := fun y hy => (hcN1.filter_mono (nhds_le_nhdsSet hy)).self_of_nhds
  set φ : DifferentialForm 𝓘₄ S4 k := DeRham.cutoffForm 𝓘₄ M.V'
    (DifferentialForm.pullback M.Ψ.symm M.Ψ.symm.contMDiff (DeRham.restrictOpens 𝓘₄ M.V k ψ))
    cN hcNs
  have keyg : ∀ x' : M.V, (DeRham.restrictOpens 𝓘₄ M.V k ψ (M.Ψ.symm (M.Ψ x')) :
      E4 [⋀^Fin k]→L[ℝ] ℝ) = ψ x' := fun x' => by
    rw [M.Ψ.symm_apply_apply]
    exact DeRham.restrictOpens_apply _ _ _ _
  have hφapp : ∀ x' : M.V, φ (M.Ψ x') = cN (M.Ψ x') •
      (DeRham.restrictOpens 𝓘₄ M.V k ψ (M.Ψ.symm (M.Ψ x'))).compContinuousLinearMap
        (mfderiv 𝓘₄ 𝓘₄ M.Ψ.symm (M.Ψ x')) := fun x' => by
    rw [DeRham.cutoffForm_apply, DeRham.extendByZero_of_mem _ _ (M.Ψ x').property,
      DifferentialForm.pullback_apply]
    rfl
  have hsupp : SupportedIn M C₀ φ := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rw [hφapp x, keyg x, hψ x hx]
      exact smul_comp_zero_alt _ _
    · rw [DeRham.cutoffForm_apply, image_eq_zero_of_notMem_tsupport fun h => hy (hcNs h),
        zero_smul]
      rfl
  refine ⟨φ, hsupp, ?_⟩
  apply ContMDiffSection.ext
  intro x
  by_cases hxV : x ∈ M.V
  · rw [pullForm_apply_of_mem M cU hcU φ hxV]
    set x' : M.V := ⟨x, hxV⟩
    by_cases hxC : x ∈ C₀
    · have hcN1 : cN (M.Ψ x' : S4) = 1 := hcNK _ ⟨x', hxC, rfl⟩
      rw [hC₀1 x hxC, one_smul]
      ext v
      have hpt : (fun i => mfderiv 𝓘₄ 𝓘₄ M.Ψ.symm (M.Ψ x') (mfderiv 𝓘₄ 𝓘₄ M.Ψ x' (v i))) = v :=
        funext fun i => mfderiv_symm_comp_apply M x' (v i)
      show (φ (M.Ψ x')) (fun i => mfderiv 𝓘₄ 𝓘₄ M.Ψ x' (v i)) = ψ x v
      rw [hφapp x', hcN1, one_smul]
      show (DeRham.restrictOpens 𝓘₄ M.V k ψ (M.Ψ.symm (M.Ψ x')))
        (fun i => mfderiv 𝓘₄ 𝓘₄ M.Ψ.symm (M.Ψ x') (mfderiv 𝓘₄ 𝓘₄ M.Ψ x' (v i))) = ψ x v
      rw [hpt, keyg x']
      rfl
    · rw [hsupp.1 x' hxC, hψ x hxC]
      exact smul_comp_zero_alt _ _
  · have hx0 : cU x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxV (M.W_subset (hcU h))
    rw [pullForm_apply_of_eq_zero M cU hcU φ hx0, hψ x fun h => hxV (hC₀V h)]

end Ops

end EllReg

end IndexTheory

end

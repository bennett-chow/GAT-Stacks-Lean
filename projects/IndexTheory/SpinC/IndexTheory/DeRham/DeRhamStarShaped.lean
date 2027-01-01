import IndexTheory.DeRham.DeRhamMayerVietoris
import IndexTheory.DeRham.PoincareLemma
import IndexTheory.Topology.DeRhamClass
import DifferentialGeometry.Tensor.Exterior.ZeroForm

/-! # De Rham cohomology of star-shaped open sets

Base case of the de Rham theorem on the de Rham side, for the library's manifold-level forms
`DifferentialGeometry.DifferentialForm`.

* **Bridge.** For `W : Opens E` (a manifold with model `𝓘(ℝ, E)`), a form `α` on `W` gives the
  coefficient function `extendByZero 𝓘(ℝ, E) α : E → E [⋀^Fin k]→L[ℝ] ℝ`, smooth on `W`
  (`contDiffOn_extendByZero_modelSpace`); a model form smooth on `W` gives a form `ofModelForm`;
  the library `exteriorDerivative` is Mathlib's `extDeriv`
  (`exteriorDerivative_opens_modelSpace_apply`, `exteriorDerivative_ofModelForm_apply`).
  Charts of `W` are restrictions of the identity.
* **Star-shaped sets.** On a star-shaped open `U ⊆ E` every closed `(k+1)`-form is exact
  (`exists_exteriorDerivative_eq_of_starConvex`, from `exists_extDeriv_eq_of_starConvex`), so
  `deRhamCohomology (k+1)` vanishes (`subsingleton_deRhamCohomology_succ_of_starConvex`); in degree
  `0`, closed forms are constant and `deRhamCohomology 0 ≃ₗ[ℝ] ℝ`
  (`deRhamCohomologyZeroEquivOfStarConvex`, evaluation at the apex `c ∈ U`).
* **Diffeomorphisms.** A diffeomorphism induces an isomorphism of de Rham cohomology
  (`deRhamCohomologyIsoOfDiffeomorph`, from the library `pullbackCohomologyMap`), and,
  without universe restrictions, identifies closed forms and transfers exactness
  (`closedFormsEquivOfDiffeomorph`, `exists_exteriorDerivative_eq_of_diffeomorph`). Hence a
  manifold (e.g. an open subset of a manifold) diffeomorphic to a nonempty star-shaped open
  subset of `E` has the de Rham cohomology of a point.
-/

noncomputable section

open Bundle Set Function Filter TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.DifferentialForm ContinuousAlternatingMap
open scoped Topology Manifold ContDiff Bundle

namespace IndexTheory.DeRham

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

theorem formCoord_modelSpace (x₀ : E) (F : E → E [⋀^Fin k]→L[ℝ] ℝ) :
    formCoord 𝓘(ℝ, E) x₀ F = F := by
  funext x
  ext v
  simp only [formCoord, TangentBundle.symmL_model_space]
  rfl

omit [NormedSpace ℝ E] in
theorem mem_chartAt_source_opens_modelSpace (W : Opens E) (p z : W) :
    z ∈ (chartAt E p).source := by
  rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
  simp

theorem symmL_opens_modelSpace (W : Opens E) (p z : W) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ z = (1 : E →L[ℝ] E) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chartAt_source_opens_modelSpace W p z),
    tangentCoordChange_opens p z z (by simp), TangentBundle.coordChange_model_space]

theorem trivializationAt_opens_modelSpace_apply (W : Opens E) (p z : W)
    (L : Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace 𝓘(ℝ, E)) ℝ
      (Bundle.Trivial W ℝ) z) :
    (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace 𝓘(ℝ, E)) ℝ
        (Bundle.Trivial W ℝ)) p ⟨z, L⟩).2 = L := by
  rw [continuousAlternatingMap_trivializationAt_apply (m := k) (IM := 𝓘(ℝ, E)) (M := W)
    (x₀ := p) (x := z) (L := L), symmL_opens_modelSpace]
  ext v
  rfl

theorem extChartAt_opens_modelSpace_apply (W : Opens E) (p z : W) :
    extChartAt 𝓘(ℝ, E) p z = z := rfl

theorem extChartAt_opens_modelSpace_symm (W : Opens E) (p : W) {y : E} (hy : y ∈ W) :
    (extChartAt 𝓘(ℝ, E) p).symm y = ⟨y, hy⟩ := by
  have h := (extChartAt 𝓘(ℝ, E) p).left_inv (x := ⟨y, hy⟩)
    (by rw [extChartAt_source]; exact mem_chartAt_source_opens_modelSpace W p _)
  rwa [extChartAt_opens_modelSpace_apply] at h

theorem exteriorDerivative_opens_modelSpace_apply (W : Opens E)
    (α : DifferentialForm 𝓘(ℝ, E) W k) (p : W) :
    exteriorDerivative α p = extDeriv (extendByZero 𝓘(ℝ, E) α) (p : E) := by
  have h := exteriorDerivative_localRepresentation α (x₀ := p) (x := p)
    (mem_extChartAt_source p)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, E)) (M := W) (x := p))
  rw [trivializationAt_opens_modelSpace_apply, extChartAt_opens_modelSpace_apply] at h
  refine h.trans (Filter.EventuallyEq.extDeriv_eq ?_)
  filter_upwards [W.isOpen.mem_nhds p.2] with y hy
  rw [extChartAt_opens_modelSpace_symm W p hy, trivializationAt_opens_modelSpace_apply,
    extendByZero_of_mem 𝓘(ℝ, E) α hy]

theorem contDiffOn_extendByZero_modelSpace (W : Opens E) (α : DifferentialForm 𝓘(ℝ, E) W k) :
    ContDiffOn ℝ ∞ (extendByZero 𝓘(ℝ, E) α) W := by
  intro x hx
  have h := contMDiffAt_formCoord_extendByZero 𝓘(ℝ, E) α hx
  rw [formCoord_modelSpace] at h
  exact (contMDiffAt_iff_contDiffAt.mp h).contDiffWithinAt

/-- A model form smooth on the open set `W`, as a library form on `W`. -/
def ofModelForm (W : Opens E) (A : E → E [⋀^Fin k]→L[ℝ] ℝ) (hA : ContDiffOn ℝ ∞ A W) :
    DifferentialForm 𝓘(ℝ, E) W k :=
  formOnOpensOfCoord 𝓘(ℝ, E) W A fun x hx => by
    rw [formCoord_modelSpace]
    exact contMDiffAt_iff_contDiffAt.mpr (hA.contDiffAt (W.isOpen.mem_nhds hx))

theorem ofModelForm_apply (W : Opens E) (A : E → E [⋀^Fin k]→L[ℝ] ℝ)
    (hA : ContDiffOn ℝ ∞ A W) (p : W) : ofModelForm W A hA p = A p :=
  rfl

theorem exteriorDerivative_ofModelForm_apply (W : Opens E) (A : E → E [⋀^Fin k]→L[ℝ] ℝ)
    (hA : ContDiffOn ℝ ∞ A W) (p : W) :
    exteriorDerivative (ofModelForm W A hA) p = extDeriv A p := by
  rw [exteriorDerivative_opens_modelSpace_apply]
  apply Filter.EventuallyEq.extDeriv_eq
  filter_upwards [W.isOpen.mem_nhds p.2] with y hy
  exact extendByZero_of_mem _ _ hy

theorem extendByZero_exteriorDerivative_modelSpace (W : Opens E)
    (α : DifferentialForm 𝓘(ℝ, E) W k) {x : E} (hx : x ∈ W) :
    extendByZero 𝓘(ℝ, E) (exteriorDerivative α) x = extDeriv (extendByZero 𝓘(ℝ, E) α) x :=
  (extendByZero_of_mem 𝓘(ℝ, E) _ hx).trans (exteriorDerivative_opens_modelSpace_apply W α ⟨x, hx⟩)

theorem ofModelForm_extendByZero (W : Opens E) (α : DifferentialForm 𝓘(ℝ, E) W k) :
    ofModelForm W (extendByZero 𝓘(ℝ, E) α) (contDiffOn_extendByZero_modelSpace W α) = α :=
  ContMDiffSection.ext fun p => extendByZero_val 𝓘(ℝ, E) α p

theorem extendByZero_ofModelForm (W : Opens E) (A : E → E [⋀^Fin k]→L[ℝ] ℝ)
    (hA : ContDiffOn ℝ ∞ A W) {x : E} (hx : x ∈ W) :
    extendByZero 𝓘(ℝ, E) (ofModelForm W A hA) x = A x :=
  extendByZero_of_mem 𝓘(ℝ, E) _ hx

/-! ### Star-shaped open sets: closed forms of positive degree are exact -/

theorem extDeriv_extendByZero_eq_zero (W : Opens E) (α : DifferentialForm 𝓘(ℝ, E) W k)
    (hα : exteriorDerivative α = 0) {x : E} (hx : x ∈ W) :
    extDeriv (extendByZero 𝓘(ℝ, E) α) x = 0 := by
  have h := exteriorDerivative_opens_modelSpace_apply W α ⟨x, hx⟩
  rw [hα] at h
  exact h.symm

theorem exists_exteriorDerivative_eq_of_starConvex (U : Opens E) {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (α : DifferentialForm 𝓘(ℝ, E) U (k + 1))
    (hα : exteriorDerivative α = 0) :
    ∃ β : DifferentialForm 𝓘(ℝ, E) U k, exteriorDerivative β = α := by
  obtain ⟨η, hη, hdη⟩ := exists_extDeriv_eq_of_starConvex U.isOpen hc
    (extendByZero 𝓘(ℝ, E) α) (contDiffOn_extendByZero_modelSpace U α)
    fun x hx => extDeriv_extendByZero_eq_zero U α hα hx
  refine ⟨ofModelForm U η hη, ContMDiffSection.ext fun p => ?_⟩
  rw [exteriorDerivative_ofModelForm_apply, hdη p p.2, extendByZero_val]

section General

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- If every closed `(k+1)`-form is exact, the de Rham cohomology in degree `k+1` vanishes. -/
theorem subsingleton_deRhamCohomology_succ_of_exact {k : ℕ}
    (h : ∀ α : DifferentialForm I M (k + 1), exteriorDerivative α = 0 →
      ∃ β : DifferentialForm I M k, exteriorDerivative β = α) :
    Subsingleton (deRhamCohomology (IM := I) (M := M) (k + 1)) := by
  have hzero : ∀ a : deRhamCohomology (IM := I) (M := M) (k + 1), a = 0 := by
    intro a
    obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective (I := I) (M := M) (k + 1) a
    rw [← map_zero (closedFormToDeRham (I := I) (M := M) (k + 1)), closedFormToDeRham_eq_iff]
    obtain ⟨β, hβ⟩ := h α.1 (LinearMap.mem_ker.mp α.2)
    exact ⟨β, by rw [hβ]; simp⟩
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

theorem closedFormToDeRham_homologyι' (k : ℕ)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker) :
    (deRhamCochainComplex (IM := I) (M := M)).homologyι k
        (closedFormToDeRham k α) =
      (deRhamCochainComplex (IM := I) (M := M)).pOpcycles k (α : DifferentialForm I M k) := by
  let C := deRhamCochainComplex (IM := I) (M := M)
  let incl : ModuleCat.of ℝ (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker ⟶
      C.X k := ModuleCat.ofHom (exteriorDerivativeLinearMap k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    change C.d k (k + 1) (β : DifferentialForm I M k) = 0
    rw [deRhamCochainComplex_d]
    exact β.property
  have h : (C.liftCycles incl (k + 1) (by simp) hi) ≫
      C.homologyπ k ≫ C.homologyι k = incl ≫ C.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f α) h

/-- In degree `0` a closed form is determined by its de Rham class. -/
theorem closedFormToDeRham_zero_injective :
    Function.Injective (closedFormToDeRham (I := I) (M := M) 0) := by
  intro α β hαβ
  let C := deRhamCochainComplex (IM := I) (M := M)
  have h := congrArg (C.homologyι 0) hαβ
  rw [closedFormToDeRham_homologyι', closedFormToDeRham_homologyι'] at h
  change (C.sc 0).pOpcycles (α : DifferentialForm I M 0) =
    (C.sc 0).pOpcycles (β : DifferentialForm I M 0) at h
  have h' : (α : DifferentialForm I M 0) - β ∈
      (C.d ((ComplexShape.up ℕ).prev 0) 0).hom.range :=
    (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc 0) _ _).mp h
  rw [CochainComplex.prev_nat_zero, C.shape 0 0 (by simp), ModuleCat.hom_zero,
    LinearMap.range_zero] at h'
  exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp h'))

/-- The de Rham cohomology in degree `0` is the space of closed `0`-forms. -/
def deRhamCohomologyZeroEquivClosed :
    deRhamCohomology (IM := I) (M := M) 0 ≃ₗ[ℝ]
      (exteriorDerivativeLinearMap (IM := I) (M := M) 0).ker :=
  (LinearEquiv.ofBijective (closedFormToDeRham (I := I) (M := M) 0)
    ⟨closedFormToDeRham_zero_injective, closedFormToDeRham_surjective 0⟩).symm

theorem deRhamCohomologyZeroEquivClosed_closedFormToDeRham
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) 0).ker) :
    deRhamCohomologyZeroEquivClosed (closedFormToDeRham 0 α) = α :=
  (LinearEquiv.ofBijective (closedFormToDeRham (I := I) (M := M) 0)
    ⟨closedFormToDeRham_zero_injective, closedFormToDeRham_surjective 0⟩).symm_apply_apply α

/-- Evaluation of closed `0`-forms at a point. -/
def closedZeroFormEval (p : M) :
    (exteriorDerivativeLinearMap (IM := I) (M := M) 0).ker →ₗ[ℝ] ℝ where
  toFun α := toFunction (α : DifferentialForm I M 0) p
  map_add' α β := congrFun (toFunction_add (α : DifferentialForm I M 0) β) p
  map_smul' c α := congrFun (toFunction_smul c (α : DifferentialForm I M 0)) p

end General

/-! ### Star-shaped open sets: degree zero -/

theorem fderiv_eq_zero_of_extDeriv_eq_zero {A : E → E [⋀^Fin 0]→L[ℝ] ℝ} {x : E}
    (h : extDeriv A x = 0) : fderiv ℝ A x = 0 := by
  ext w v
  have h1 : alternatizeUncurryFin (fderiv ℝ A x) (fun _ : Fin 1 => w) = 0 := by
    change extDeriv A x (fun _ : Fin 1 => w) = 0
    rw [h]
    rfl
  rw [alternatizeUncurryFin_apply, Fin.sum_univ_one,
    Subsingleton.elim (Fin.removeNth (0 : Fin 1) (fun _ : Fin 1 => w)) v] at h1
  simpa using h1

/-- A closed `0`-form on a star-shaped open set is constant. -/
theorem toFunction_eq_of_starConvex (U : Opens E) {c : E} (hc : StarConvex ℝ c (U : Set E))
    (hcU : c ∈ U) (α : DifferentialForm 𝓘(ℝ, E) U 0) (hα : exteriorDerivative α = 0)
    (p q : U) : toFunction α p = toFunction α q := by
  have hA := contDiffOn_extendByZero_modelSpace U α
  have hpre : IsPreconnected (U : Set E) := (hc.isPathConnected hcU).isConnected.isPreconnected
  have hconst := U.isOpen.is_const_of_fderiv_eq_zero hpre (hA.differentiableOn (by simp))
    (fun x hx => fderiv_eq_zero_of_extDeriv_eq_zero (extDeriv_extendByZero_eq_zero U α hα hx))
    p.2 q.2
  rw [extendByZero_val, extendByZero_val] at hconst
  exact congrArg (fun L : E [⋀^Fin 0]→L[ℝ] ℝ => L 0) hconst

theorem closedZeroFormEval_injective_of_starConvex (U : Opens E) {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (hcU : c ∈ U) :
    Function.Injective (closedZeroFormEval (I := 𝓘(ℝ, E)) (M := U) ⟨c, hcU⟩) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro α hα
  apply Subtype.ext
  apply ContMDiffSection.ext
  intro q
  have hq := toFunction_eq_of_starConvex U hc hcU (α : DifferentialForm 𝓘(ℝ, E) U 0)
    (LinearMap.mem_ker.mp α.2) q ⟨c, hcU⟩
  have h0 : toFunction (α : DifferentialForm 𝓘(ℝ, E) U 0) q = 0 := hq.trans hα
  ext v
  rw [Subsingleton.elim v 0]
  exact h0

/-- The constant closed `0`-form with value `r` on an open subset of `E`. -/
def constZeroForm (U : Opens E) (r : ℝ) : DifferentialForm 𝓘(ℝ, E) U 0 :=
  ofModelForm U (fun _ => constOfIsEmpty ℝ E (Fin 0) r) contDiffOn_const

theorem exteriorDerivative_constZeroForm (U : Opens E) (r : ℝ) :
    exteriorDerivative (constZeroForm U r) = 0 := by
  apply ContMDiffSection.ext
  intro p
  rw [constZeroForm, exteriorDerivative_ofModelForm_apply, extDeriv,
    (hasFDerivAt_const (constOfIsEmpty ℝ E (Fin 0) r) (p : E)).fderiv,
    ← alternatizeUncurryFinCLM_apply, _root_.map_zero]
  rfl

theorem toFunction_constZeroForm (U : Opens E) (r : ℝ) (p : U) :
    toFunction (constZeroForm U r) p = r :=
  rfl

/-- Closed `0`-forms on a nonempty star-shaped open subset of `E` are the constants. -/
def closedZeroFormsEquivOfStarConvex (U : Opens E) {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (hcU : c ∈ U) :
    (exteriorDerivativeLinearMap (IM := 𝓘(ℝ, E)) (M := U) 0).ker ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective (closedZeroFormEval (I := 𝓘(ℝ, E)) (M := U) ⟨c, hcU⟩)
    ⟨closedZeroFormEval_injective_of_starConvex U hc hcU, fun r =>
      ⟨⟨constZeroForm U r, LinearMap.mem_ker.mpr (exteriorDerivative_constZeroForm U r)⟩,
        toFunction_constZeroForm U r ⟨c, hcU⟩⟩⟩

/-- **Degree zero**: the de Rham cohomology of a nonempty star-shaped open subset of `E` in
degree `0` is `ℝ`, via evaluation of closed `0`-forms at the apex. -/
def deRhamCohomologyZeroEquivOfStarConvex (U : Opens E) {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (hcU : c ∈ U) :
    deRhamCohomology (IM := 𝓘(ℝ, E)) (M := U) 0 ≃ₗ[ℝ] ℝ :=
  deRhamCohomologyZeroEquivClosed.trans (closedZeroFormsEquivOfStarConvex U hc hcU)

theorem deRhamCohomologyZeroEquivOfStarConvex_closedFormToDeRham (U : Opens E) {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (hcU : c ∈ U)
    (α : (exteriorDerivativeLinearMap (IM := 𝓘(ℝ, E)) (M := U) 0).ker) :
    deRhamCohomologyZeroEquivOfStarConvex U hc hcU (closedFormToDeRham 0 α) =
      toFunction (α : DifferentialForm 𝓘(ℝ, E) U 0) ⟨c, hcU⟩ := by
  rw [deRhamCohomologyZeroEquivOfStarConvex, LinearEquiv.trans_apply,
    deRhamCohomologyZeroEquivClosed_closedFormToDeRham]
  rfl

/-- **Positive degree**: the de Rham cohomology of a star-shaped open subset of `E` vanishes
in every positive degree. -/
theorem subsingleton_deRhamCohomology_succ_of_starConvex (U : Opens E) {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (k : ℕ) :
    Subsingleton (deRhamCohomology (IM := 𝓘(ℝ, E)) (M := U) (k + 1)) :=
  subsingleton_deRhamCohomology_succ_of_exact fun α hα =>
    exists_exteriorDerivative_eq_of_starConvex U hc α hα

theorem isZero_deRhamCohomology_succ_of_starConvex (U : Opens E) {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (k : ℕ) :
    Limits.IsZero (deRhamCohomology (IM := 𝓘(ℝ, E)) (M := U) (k + 1)) := by
  have := subsingleton_deRhamCohomology_succ_of_starConvex U hc k
  exact ModuleCat.isZero_of_subsingleton _

/-! ### Invariance under diffeomorphisms -/

section Diffeo

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

theorem pullback_congr_fun {f g : M → N} (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g)
    (h : f = g) {k : ℕ} (α : DifferentialForm J N k) : pullback f hf α = pullback g hg α := by
  subst h
  rfl

theorem pullback_diffeomorph_pullback_symm (φ : M ≃ₘ⟮I, J⟯ N) {k : ℕ}
    (α : DifferentialForm I M k) :
    pullback φ φ.contMDiff (pullback φ.symm φ.symm.contMDiff α) = α := by
  rw [← pullback_comp, pullback_congr_fun _ contMDiff_id
    (show (⇑φ.symm ∘ ⇑φ : M → M) = id from funext fun x => φ.symm_apply_apply x), pullback_id]

theorem pullback_diffeomorph_symm_pullback (φ : M ≃ₘ⟮I, J⟯ N) {k : ℕ}
    (β : DifferentialForm J N k) :
    pullback φ.symm φ.symm.contMDiff (pullback φ φ.contMDiff β) = β := by
  rw [← pullback_comp, pullback_congr_fun _ contMDiff_id
    (show (⇑φ ∘ ⇑φ.symm : N → N) = id from funext fun x => φ.apply_symm_apply x), pullback_id]

variable [BoundarylessManifold I M] [BoundarylessManifold J N]

/-- Exactness of closed forms transfers along a diffeomorphism. -/
theorem exists_exteriorDerivative_eq_of_diffeomorph (φ : M ≃ₘ⟮I, J⟯ N) {k : ℕ}
    (h : ∀ β : DifferentialForm J N (k + 1), exteriorDerivative β = 0 →
      ∃ γ : DifferentialForm J N k, exteriorDerivative γ = β)
    (α : DifferentialForm I M (k + 1)) (hα : exteriorDerivative α = 0) :
    ∃ γ : DifferentialForm I M k, exteriorDerivative γ = α := by
  obtain ⟨γ, hγ⟩ := h (pullback φ.symm φ.symm.contMDiff α) (by
    rw [← exteriorDerivative_pullback, hα]
    exact _root_.map_zero (pullbackLinearMap φ.symm φ.symm.contMDiff (k + 1 + 1)))
  refine ⟨pullback φ φ.contMDiff γ, ?_⟩
  rw [← exteriorDerivative_pullback, hγ, pullback_diffeomorph_pullback_symm]

/-- A diffeomorphism identifies the closed forms (pullback along the inverse). -/
def closedFormsEquivOfDiffeomorph (φ : M ≃ₘ⟮I, J⟯ N) (k : ℕ) :
    (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker ≃ₗ[ℝ]
      (exteriorDerivativeLinearMap (IM := J) (M := N) k).ker where
  toFun α := ⟨pullbackLinearMap φ.symm φ.symm.contMDiff k α, LinearMap.mem_ker.mpr (by
    have hα : exteriorDerivative (α : DifferentialForm I M k) = 0 := LinearMap.mem_ker.mp α.2
    change exteriorDerivative (pullback φ.symm φ.symm.contMDiff (α : DifferentialForm I M k)) = 0
    rw [← exteriorDerivative_pullback, hα]
    exact _root_.map_zero (pullbackLinearMap φ.symm φ.symm.contMDiff (k + 1)))⟩
  invFun β := ⟨pullbackLinearMap φ φ.contMDiff k β, LinearMap.mem_ker.mpr (by
    have hβ : exteriorDerivative (β : DifferentialForm J N k) = 0 := LinearMap.mem_ker.mp β.2
    change exteriorDerivative (pullback φ φ.contMDiff (β : DifferentialForm J N k)) = 0
    rw [← exteriorDerivative_pullback, hβ]
    exact _root_.map_zero (pullbackLinearMap φ φ.contMDiff (k + 1)))⟩
  map_add' α β := Subtype.ext (_root_.map_add (pullbackLinearMap φ.symm φ.symm.contMDiff k)
    (α : DifferentialForm I M k) β)
  map_smul' c α := Subtype.ext (_root_.map_smul (pullbackLinearMap φ.symm φ.symm.contMDiff k) c
    (α : DifferentialForm I M k))
  left_inv α := Subtype.ext (pullback_diffeomorph_pullback_symm φ (α : DifferentialForm I M k))
  right_inv β := Subtype.ext (pullback_diffeomorph_symm_pullback φ (β : DifferentialForm J N k))

/-- A manifold diffeomorphic to a star-shaped open subset of `E` has vanishing de Rham
cohomology in positive degrees. -/
theorem subsingleton_deRhamCohomology_succ_of_diffeomorph_starConvex {U : Opens E} {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (φ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ U) (k : ℕ) :
    Subsingleton (deRhamCohomology (IM := I) (M := M) (k + 1)) :=
  subsingleton_deRhamCohomology_succ_of_exact fun α hα =>
    exists_exteriorDerivative_eq_of_diffeomorph φ
      (fun β hβ => exists_exteriorDerivative_eq_of_starConvex U hc β hβ) α hα

/-- A manifold diffeomorphic to a nonempty star-shaped open subset of `E` has de Rham
cohomology `ℝ` in degree `0`. -/
def deRhamCohomologyZeroEquivOfDiffeomorphStarConvex {U : Opens E} {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (hcU : c ∈ U) (φ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ U) :
    deRhamCohomology (IM := I) (M := M) 0 ≃ₗ[ℝ] ℝ :=
  deRhamCohomologyZeroEquivClosed.trans
    ((closedFormsEquivOfDiffeomorph φ 0).trans (closedZeroFormsEquivOfStarConvex U hc hcU))

/-- An open subset of a manifold that is diffeomorphic to a star-shaped open subset of `E` has
vanishing de Rham cohomology in positive degrees. -/
theorem subsingleton_deRhamCohomology_succ_of_opens_diffeomorph_starConvex (W : Opens M)
    {U : Opens E} {c : E} (hc : StarConvex ℝ c (U : Set E)) (φ : W ≃ₘ⟮I, 𝓘(ℝ, E)⟯ U)
    (k : ℕ) : Subsingleton (deRhamCohomology (IM := I) (M := W) (k + 1)) :=
  subsingleton_deRhamCohomology_succ_of_diffeomorph_starConvex hc φ k

/-- An open subset of a manifold that is diffeomorphic to a nonempty star-shaped open subset of
`E` has de Rham cohomology `ℝ` in degree `0`. -/
def deRhamCohomologyZeroEquivOfOpensDiffeomorphStarConvex (W : Opens M) {U : Opens E} {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (hcU : c ∈ U) (φ : W ≃ₘ⟮I, 𝓘(ℝ, E)⟯ U) :
    deRhamCohomology (IM := I) (M := W) 0 ≃ₗ[ℝ] ℝ :=
  deRhamCohomologyZeroEquivOfDiffeomorphStarConvex hc hcU φ

end Diffeo

section DiffeoCohomology

universe u v w

variable {EM : Type u} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type v} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type w} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type u} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type v} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {N : Type w} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
  [BoundarylessManifold J N]

theorem pullbackCohomologyMap_congr_fun {f g : M → N} (hf : ContMDiff I J ∞ f)
    (hg : ContMDiff I J ∞ g) (h : f = g) (k : ℕ) :
    pullbackCohomologyMap f hf k = pullbackCohomologyMap g hg k := by
  subst h
  rfl

/-- A diffeomorphism induces an isomorphism of de Rham cohomology (pullback along the
inverse, with inverse the pullback along the diffeomorphism). -/
def deRhamCohomologyIsoOfDiffeomorph (φ : M ≃ₘ⟮I, J⟯ N) (k : ℕ) :
    deRhamCohomology (IM := I) (M := M) k ≅ deRhamCohomology (IM := J) (M := N) k where
  hom := pullbackCohomologyMap φ.symm φ.symm.contMDiff k
  inv := pullbackCohomologyMap φ φ.contMDiff k
  hom_inv_id := by
    rw [← pullbackCohomologyMap_comp, pullbackCohomologyMap_congr_fun _ contMDiff_id
      (show (⇑φ.symm ∘ ⇑φ : M → M) = id from funext fun x => φ.symm_apply_apply x),
      pullbackCohomologyMap_id]
  inv_hom_id := by
    rw [← pullbackCohomologyMap_comp, pullbackCohomologyMap_congr_fun _ contMDiff_id
      (show (⇑φ ∘ ⇑φ.symm : N → N) = id from funext fun x => φ.apply_symm_apply x),
      pullbackCohomologyMap_id]

/-- The linear equivalence of de Rham cohomology induced by a diffeomorphism. -/
def deRhamCohomologyEquivOfDiffeomorph (φ : M ≃ₘ⟮I, J⟯ N) (k : ℕ) :
    deRhamCohomology (IM := I) (M := M) k ≃ₗ[ℝ] deRhamCohomology (IM := J) (M := N) k :=
  (deRhamCohomologyIsoOfDiffeomorph φ k).toLinearEquiv

end DiffeoCohomology

end IndexTheory.DeRham

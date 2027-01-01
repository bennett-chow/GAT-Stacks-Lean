import DifferentialGeometry.Tensor.Exterior.Cochain
import DifferentialGeometry.Topology.Manifold.OpenSubtype
import DifferentialGeometry.Bundle.TangentOpenRestriction
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Mayer–Vietoris sequence in de Rham cohomology

Let `M` be a boundaryless smooth manifold modelled on a finite-dimensional space, Hausdorff and
σ-compact, and let `U V : Opens M` cover `M` (`U ⊔ V = ⊤`). Restriction of forms gives the
Mayer–Vietoris short exact sequence of de Rham complexes
`0 → Ω(M) → Ω(U) × Ω(V) → Ω(U ⊓ V) → 0`, `ω ↦ (ω|_U, ω|_V)`, `(α, β) ↦ α|_{U ⊓ V} - β|_{U ⊓ V}`
(`mvShortComplex_shortExact`), hence the long exact sequence in de Rham cohomology with
connecting map `mvConnecting : H^n(U ⊓ V) → H^{n+1}(M)` (`mayerVietoris_exact_middle`,
`mayerVietoris_exact_connecting_right`, `mayerVietoris_exact_connecting_left`). The middle
cohomology is that of the product complex `mvMiddleComplex`.

Smoothness of forms on open subsets is compared with smoothness on `M` through the coordinate
expression `formCoord` in the tangent trivialisations of `M`
(`contMDiffAt_opens_section_iff`). Gluing uses this locality; surjectivity of the difference map
uses a smooth partition of unity subordinate to the cover.
-/

noncomputable section

open Bundle Set Function Filter TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Topology Manifold ContDiff Bundle

namespace IndexTheory.DeRham

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k : ℕ}

/-- The coordinate expression, in the tangent trivialisation of `M` at `x₀`, of a family of
alternating maps on the tangent spaces of `M`. -/
def formCoord (x₀ : M) (F : M → E [⋀^Fin k]→L[ℝ] ℝ) (x : M) : E [⋀^Fin k]→L[ℝ] ℝ :=
  (F x).compContinuousLinearMap ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x)

/-- Smoothness of a raw section of the bundle of `k`-forms on `M`, in coordinates. -/
theorem contMDiffAt_section_iff_formCoord (F : M → E [⋀^Fin k]→L[ℝ] ℝ) (x₀ : M) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ)
        (E := Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
          (Bundle.Trivial M ℝ)) x (F x)) x₀ ↔
      ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞ (formCoord I x₀ F) x₀ := by
  refine (Bundle.Trivialization.contMDiffAt_section_iff
    (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ (Bundle.Trivial M ℝ)) x₀)
    (mem_baseSet_trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) x₀)).trans ?_
  apply Filter.EventuallyEq.contMDiffAt_iff
  exact Filter.Eventually.of_forall fun x =>
    continuousAlternatingMap_trivializationAt_apply (m := k) (IM := I) (M := M) (x₀ := x₀)
      (x := x) (L := F x)

/-- Smoothness of a raw section of the bundle of `k`-forms on an open subset `W`, in the
coordinates of `M`. -/
theorem contMDiffAt_opens_section_iff (W : Opens M) (F : M → E [⋀^Fin k]→L[ℝ] ℝ) (p₀ : W) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun p : W => TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ)
        (E := Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
          (Bundle.Trivial W ℝ)) p (F p)) p₀ ↔
      ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞ (formCoord I (p₀ : M) F) p₀ := by
  refine (Bundle.Trivialization.contMDiffAt_section_iff
    (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ (Bundle.Trivial W ℝ)) p₀)
    (mem_baseSet_trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
        (Bundle.Trivial W ℝ)) p₀)).trans (Iff.trans ?_ contMDiffAt_subtype_iff)
  apply Filter.EventuallyEq.contMDiffAt_iff
  filter_upwards [(chartAt H p₀).open_source.mem_nhds (mem_chart_source H p₀)] with p hp
  refine (continuousAlternatingMap_trivializationAt_apply (m := k) (IM := I) (M := W) (x₀ := p₀)
    (x := p) (L := F p)).trans ?_
  have hp' : (p : M) ∈ (chartAt H (p₀ : M)).source := by
    rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source] at hp
    exact hp
  have hsymm : (trivializationAt E (TangentSpace I) p₀).symmL ℝ p =
      (trivializationAt E (TangentSpace I) (p₀ : M)).symmL ℝ (p : M) := by
    rw [TangentBundle.symmL_trivializationAt_eq_core hp,
      TangentBundle.symmL_trivializationAt_eq_core hp', tangentCoordChange_opens p₀ p p hp']
  exact congrArg (fun T => (F p).compContinuousLinearMap T) hsymm

theorem formCoord_smul (x₀ : M) (c : M → ℝ) (F : M → E [⋀^Fin k]→L[ℝ] ℝ) :
    formCoord I x₀ (fun x => c x • F x) = fun x => c x • formCoord I x₀ F x := by
  funext x
  ext v
  rfl

/-- Extension by zero of a form on an open subset, as a raw family of alternating maps. -/
def extendByZero {W : Opens M} (α : DifferentialForm I W k) (x : M) : E [⋀^Fin k]→L[ℝ] ℝ :=
  open Classical in if h : x ∈ W then α ⟨x, h⟩ else 0

theorem extendByZero_of_mem {W : Opens M} (α : DifferentialForm I W k) {x : M} (h : x ∈ W) :
    extendByZero I α x = α ⟨x, h⟩ :=
  dite_eq_left h

theorem extendByZero_val {W : Opens M} (α : DifferentialForm I W k) (p : W) :
    extendByZero I α p = α p :=
  extendByZero_of_mem I α p.2

theorem contMDiffAt_formCoord_extendByZero {W : Opens M} (α : DifferentialForm I W k) {x : M}
    (hx : x ∈ W) :
    ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞ (formCoord I x (extendByZero I α)) x := by
  refine (contMDiffAt_opens_section_iff I W (extendByZero I α) ⟨x, hx⟩).mp ?_
  have hfun : (fun p : W => TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ)
        (E := Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
          (Bundle.Trivial W ℝ)) p (extendByZero I α p)) =
      fun p => TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) p (α p) := by
    funext p
    rw [extendByZero_val]
  rw [hfun]
  exact α.contMDiff_toFun ⟨x, hx⟩

/-- A form on `M` from a raw family that is smooth in coordinates. -/
def formOfCoord (F : M → E [⋀^Fin k]→L[ℝ] ℝ)
    (hF : ∀ x, ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞ (formCoord I x F) x) :
    DifferentialForm I M k :=
  ⟨F, fun x => (contMDiffAt_section_iff_formCoord I F x).mpr (hF x)⟩

theorem formOfCoord_apply (F : M → E [⋀^Fin k]→L[ℝ] ℝ)
    (hF : ∀ x, ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞ (formCoord I x F) x) (x : M) :
    formOfCoord I F hF x = F x := rfl

/-- A form on an open subset `W` from a raw family on `M` that is smooth in coordinates at the
points of `W`. -/
def formOnOpensOfCoord (W : Opens M) (F : M → E [⋀^Fin k]→L[ℝ] ℝ)
    (hF : ∀ x ∈ W, ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞ (formCoord I x F) x) :
    DifferentialForm I W k :=
  ⟨fun p => F p, fun p => (contMDiffAt_opens_section_iff I W F p).mpr (hF p p.2)⟩

theorem formOnOpensOfCoord_apply (W : Opens M) (F : M → E [⋀^Fin k]→L[ℝ] ℝ)
    (hF : ∀ x ∈ W, ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞ (formCoord I x F) x) (p : W) :
    formOnOpensOfCoord I W F hF p = F p := rfl

theorem pullback_subtype_val_apply (W : Opens M) (η : DifferentialForm I M k) (p : W) :
    pullback (Subtype.val : W → M) contMDiff_subtype_val η p = η p :=
  (congrArg (fun D => (η p).compContinuousLinearMap D) (mfderiv_subtype_val (I := I) W p)).trans
    (ContinuousAlternatingMap.compContinuousLinearMap_id (η p))

theorem pullback_inclusion_apply {W W' : Opens M} (h : W' ≤ W) (α : DifferentialForm I W k)
    (q : W') :
    pullback (Opens.inclusion h) (contMDiff_inclusion h) α q = extendByZero I α q :=
  ((congrArg (fun D => (α (Opens.inclusion h q)).compContinuousLinearMap D)
    (mfderiv_opens_incl (I := I) h q)).trans
    (ContinuousAlternatingMap.compContinuousLinearMap_id (α (Opens.inclusion h q)))).trans
    (extendByZero_of_mem I α (h q.2)).symm

theorem formCoord_apply_congr {x₀ z : M} {F G : M → E [⋀^Fin k]→L[ℝ] ℝ} (h : F z = G z) :
    formCoord I x₀ F z = formCoord I x₀ G z :=
  congrArg (fun L : E [⋀^Fin k]→L[ℝ] ℝ =>
    L.compContinuousLinearMap ((trivializationAt E (TangentSpace I) x₀).symmL ℝ z)) h

/-- A cut-off `c • γ` of a form `γ` on `W`, extended by zero, is smooth in coordinates at every
point of `W` and at every point outside the closed support of `c`. -/
theorem contMDiffAt_formCoord_smul_extendByZero {W : Opens M} (γ : DifferentialForm I W k)
    (c : M → ℝ) (hc : ContMDiff I 𝓘(ℝ) ∞ c) {x : M} (hx : x ∈ W ∨ x ∉ tsupport c) :
    ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞
      (formCoord I x (fun y => c y • extendByZero I γ y)) x := by
  rcases hx with hx | hx
  · rw [formCoord_smul]
    exact hc.contMDiffAt.smul (contMDiffAt_formCoord_extendByZero I γ hx)
  · refine (contMDiffAt_const (c := (0 : E [⋀^Fin k]→L[ℝ] ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    have hy' : c y = 0 := hy
    rw [formCoord_smul]
    simp [hy']

theorem mem_or_mem_of_sup_eq_top {U V : Opens M} (hUV : U ⊔ V = ⊤) (x : M) :
    x ∈ U ∨ x ∈ V := by
  have hx : x ∈ U ⊔ V := by
    rw [hUV]
    exact Opens.mem_top x
  exact Opens.mem_sup.mp hx

theorem eq_of_add_neg_one_smul_eq_zero {X : Type*} [AddCommGroup X] [Module ℝ X] {a b : X}
    (h : a + (-1 : ℝ) • b = 0) : a = b := by
  rw [neg_one_smul, add_neg_eq_zero] at h
  exact h

theorem add_neg_one_smul_self {X : Type*} [AddCommGroup X] [Module ℝ X] (a : X) :
    a + (-1 : ℝ) • a = 0 := by
  rw [neg_one_smul, add_neg_cancel]

theorem smul_add_neg_one_smul_neg_one_smul {X : Type*} [AddCommGroup X] [Module ℝ X] (a b : ℝ)
    (hab : b + a = 1) (v : X) :
    a • v + (-1 : ℝ) • ((-1 : ℝ) • (b • v)) = v := by
  rw [smul_smul, smul_smul, ← add_smul]
  have h : a + -1 * -1 * b = 1 := by linarith
  rw [h, one_smul]

/-! ### The Mayer–Vietoris maps -/

/-- Restriction of forms from `M` to an open subset `W`. -/
def restrictOpens (W : Opens M) (n : ℕ) :
    DifferentialForm I M n →ₗ[ℝ] DifferentialForm I W n :=
  pullbackLinearMap (Subtype.val : W → M) contMDiff_subtype_val n

/-- Restriction of forms along an inclusion `W' ≤ W` of open subsets. -/
def restrictIncl {W W' : Opens M} (h : W' ≤ W) (n : ℕ) :
    DifferentialForm I W n →ₗ[ℝ] DifferentialForm I W' n :=
  pullbackLinearMap (Opens.inclusion h) (contMDiff_inclusion h) n

theorem restrictOpens_apply (W : Opens M) {n : ℕ} (η : DifferentialForm I M n) (p : W) :
    restrictOpens I W n η p = η p :=
  pullback_subtype_val_apply I W η p

theorem restrictIncl_apply {W W' : Opens M} (h : W' ≤ W) {n : ℕ} (α : DifferentialForm I W n)
    (q : W') : restrictIncl I h n α q = extendByZero I α q :=
  pullback_inclusion_apply I h α q

variable (U V : Opens M)

/-- The first Mayer–Vietoris map `ω ↦ (ω|_U, ω|_V)`. -/
def mvRestrict (n : ℕ) :
    DifferentialForm I M n →ₗ[ℝ] DifferentialForm I U n × DifferentialForm I V n :=
  (restrictOpens I U n).prod (restrictOpens I V n)

/-- The second Mayer–Vietoris map `(α, β) ↦ α|_{U ⊓ V} - β|_{U ⊓ V}`. -/
def mvDifference (n : ℕ) :
    DifferentialForm I U n × DifferentialForm I V n →ₗ[ℝ]
      DifferentialForm I (U ⊓ V : Opens M) n :=
  (restrictIncl I (inf_le_left : U ⊓ V ≤ U) n).comp (LinearMap.fst ℝ _ _) -
    (restrictIncl I (inf_le_right : U ⊓ V ≤ V) n).comp (LinearMap.snd ℝ _ _)

theorem mvDifference_apply {n : ℕ} (x : DifferentialForm I U n × DifferentialForm I V n)
    (q : (U ⊓ V : Opens M)) :
    mvDifference I U V n x q = restrictIncl I (inf_le_left : U ⊓ V ≤ U) n x.1 q +
      (-1 : ℝ) • restrictIncl I (inf_le_right : U ⊓ V ≤ V) n x.2 q := rfl

theorem mvDifference_mvRestrict (n : ℕ) (η : DifferentialForm I M n) :
    mvDifference I U V n (mvRestrict I U V n η) = 0 := by
  apply ContMDiffSection.ext
  intro q
  have h1 : restrictIncl I (inf_le_left : U ⊓ V ≤ U) n (restrictOpens I U n η) q = η q :=
    (restrictIncl_apply I _ _ q).trans
      ((extendByZero_of_mem I _ (Opens.mem_inf.mp q.2).1).trans (restrictOpens_apply I U η _))
  have h2 : restrictIncl I (inf_le_right : U ⊓ V ≤ V) n (restrictOpens I V n η) q = η q :=
    (restrictIncl_apply I _ _ q).trans
      ((extendByZero_of_mem I _ (Opens.mem_inf.mp q.2).2).trans (restrictOpens_apply I V η _))
  rw [mvDifference_apply]
  change restrictIncl I (inf_le_left : U ⊓ V ≤ U) n (restrictOpens I U n η) q +
    (-1 : ℝ) • restrictIncl I (inf_le_right : U ⊓ V ≤ V) n (restrictOpens I V n η) q = 0
  rw [h1, h2]
  exact add_neg_one_smul_self (η q)

theorem mvRestrict_injective (hUV : U ⊔ V = ⊤) (n : ℕ) :
    Function.Injective (mvRestrict I U V n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro η hη
  apply ContMDiffSection.ext
  intro x
  rcases mem_or_mem_of_sup_eq_top hUV x with hx | hx
  · have h := congrArg (fun p => p.1 ⟨x, hx⟩) hη
    exact (restrictOpens_apply I U η ⟨x, hx⟩).symm.trans h
  · have h := congrArg (fun p => p.2 ⟨x, hx⟩) hη
    exact (restrictOpens_apply I V η ⟨x, hx⟩).symm.trans h

/-- The raw glued family: `α` on `U`, `β` off `U`. -/
def glueRaw {n : ℕ} (α : DifferentialForm I U n) (β : DifferentialForm I V n) (y : M) :
    E [⋀^Fin n]→L[ℝ] ℝ :=
  open Classical in if y ∈ U then extendByZero I α y else extendByZero I β y

theorem glueRaw_of_mem_left {n : ℕ} (α : DifferentialForm I U n) (β : DifferentialForm I V n)
    {y : M} (hy : y ∈ U) : glueRaw I U V α β y = extendByZero I α y :=
  ite_eq_left hy

theorem glueRaw_of_mem_right {n : ℕ} (α : DifferentialForm I U n) (β : DifferentialForm I V n)
    (hagree : ∀ y, y ∈ U → y ∈ V → extendByZero I α y = extendByZero I β y)
    {y : M} (hy : y ∈ V) : glueRaw I U V α β y = extendByZero I β y := by
  by_cases hyU : y ∈ U
  · exact (glueRaw_of_mem_left I U V α β hyU).trans (hagree y hyU hy)
  · exact ite_eq_right hyU

theorem exists_mvRestrict_eq (hUV : U ⊔ V = ⊤) (n : ℕ)
    (x : DifferentialForm I U n × DifferentialForm I V n) (hx : mvDifference I U V n x = 0) :
    ∃ η, mvRestrict I U V n η = x := by
  obtain ⟨α, β⟩ := x
  have hagree : ∀ y, y ∈ U → y ∈ V → extendByZero I α y = extendByZero I β y := by
    intro y hyU hyV
    have h : mvDifference I U V n (α, β) ⟨y, Opens.mem_inf.mpr ⟨hyU, hyV⟩⟩ = 0 :=
      congrArg (fun φ => φ ⟨y, Opens.mem_inf.mpr ⟨hyU, hyV⟩⟩) hx
    rw [mvDifference_apply] at h
    have h' := eq_of_add_neg_one_smul_eq_zero h
    exact (restrictIncl_apply I _ α _).symm.trans (h'.trans (restrictIncl_apply I _ β _))
  have hF : ∀ y, ContMDiffAt I 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] ℝ) ∞
      (formCoord I y (glueRaw I U V α β)) y := by
    intro y
    rcases mem_or_mem_of_sup_eq_top hUV y with hy | hy
    · refine (contMDiffAt_formCoord_extendByZero I α hy).congr_of_eventuallyEq ?_
      filter_upwards [U.isOpen.mem_nhds hy] with z hz
      exact formCoord_apply_congr I (glueRaw_of_mem_left I U V α β hz)
    · refine (contMDiffAt_formCoord_extendByZero I β hy).congr_of_eventuallyEq ?_
      filter_upwards [V.isOpen.mem_nhds hy] with z hz
      exact formCoord_apply_congr I (glueRaw_of_mem_right I U V α β hagree hz)
  refine ⟨formOfCoord I (glueRaw I U V α β) hF, Prod.ext ?_ ?_⟩
  · apply ContMDiffSection.ext
    intro p
    exact (restrictOpens_apply I U _ p).trans
      ((glueRaw_of_mem_left I U V α β p.2).trans (extendByZero_val I α p))
  · apply ContMDiffSection.ext
    intro p
    exact (restrictOpens_apply I V _ p).trans
      ((glueRaw_of_mem_right I U V α β hagree p.2).trans (extendByZero_val I β p))

theorem mvDifference_surjective [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (hUV : U ⊔ V = ⊤) (n : ℕ) : Function.Surjective (mvDifference I U V n) := by
  intro γ
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun b : Bool => if b then (U : Set M) else V)
    (fun b => by cases b <;> simp [U.isOpen, V.isOpen])
    (fun x _ => by
      rcases mem_or_mem_of_sup_eq_top hUV x with h | h
      · exact mem_iUnion.2 ⟨true, by simpa using h⟩
      · exact mem_iUnion.2 ⟨false, by simpa using h⟩)
  have hsum : ∀ x, ψ true x + ψ false x = 1 := by
    intro x
    have h := ψ.sum_eq_one (mem_univ x)
    rwa [finsum_eq_sum_of_fintype, Fintype.sum_bool] at h
  have hsU : tsupport (ψ true) ⊆ U := by simpa using hψ true
  have hsV : tsupport (ψ false) ⊆ V := by simpa using hψ false
  have hA : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] ℝ) ∞
      (formCoord I x (fun y => ψ false y • extendByZero I γ y)) x := by
    intro x hx
    refine contMDiffAt_formCoord_smul_extendByZero I γ _ (ψ false).contMDiff ?_
    by_cases hxV : x ∈ V
    · exact Or.inl (Opens.mem_inf.mpr ⟨hx, hxV⟩)
    · exact Or.inr fun h => hxV (hsV h)
  have hB : ∀ x ∈ V, ContMDiffAt I 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] ℝ) ∞
      (formCoord I x (fun y => ψ true y • extendByZero I γ y)) x := by
    intro x hx
    refine contMDiffAt_formCoord_smul_extendByZero I γ _ (ψ true).contMDiff ?_
    by_cases hxU : x ∈ U
    · exact Or.inl (Opens.mem_inf.mpr ⟨hxU, hx⟩)
    · exact Or.inr fun h => hxU (hsU h)
  refine ⟨(formOnOpensOfCoord I U _ hA, -formOnOpensOfCoord I V _ hB), ?_⟩
  apply ContMDiffSection.ext
  intro q
  have hqU : (q : M) ∈ U := (Opens.mem_inf.mp q.2).1
  have hqV : (q : M) ∈ V := (Opens.mem_inf.mp q.2).2
  have h1 : restrictIncl I (inf_le_left : U ⊓ V ≤ U) n (formOnOpensOfCoord I U _ hA) q =
      ψ false q • γ q :=
    (restrictIncl_apply I _ _ q).trans
      ((extendByZero_of_mem I _ hqU).trans (congrArg (fun L => ψ false q • L)
        (extendByZero_val I γ q)))
  have h2 : restrictIncl I (inf_le_right : U ⊓ V ≤ V) n (-formOnOpensOfCoord I V _ hB) q =
      (-1 : ℝ) • (ψ true q • γ q) :=
    (restrictIncl_apply I _ _ q).trans
      ((extendByZero_of_mem I _ hqV).trans (congrArg (fun L => (-1 : ℝ) • ψ true q • L)
        (extendByZero_val I γ q)))
  rw [mvDifference_apply]
  change restrictIncl I (inf_le_left : U ⊓ V ≤ U) n (formOnOpensOfCoord I U _ hA) q +
    (-1 : ℝ) • restrictIncl I (inf_le_right : U ⊓ V ≤ V) n (-formOnOpensOfCoord I V _ hB) q = γ q
  rw [h1, h2]
  exact smul_add_neg_one_smul_neg_one_smul (ψ false q) (ψ true q) (hsum q) (γ q)

/-! ### Compatibility with the exterior derivative -/

section Complexes

variable [BoundarylessManifold I M]

theorem exteriorDerivative_restrictOpens (W : Opens M) {n : ℕ} (η : DifferentialForm I M n) :
    exteriorDerivative (restrictOpens I W n η) = restrictOpens I W (n + 1) (exteriorDerivative η) :=
  (exteriorDerivative_pullback (Subtype.val : W → M) contMDiff_subtype_val η).symm

theorem exteriorDerivative_restrictIncl {W W' : Opens M} (h : W' ≤ W) {n : ℕ}
    (α : DifferentialForm I W n) :
    exteriorDerivative (restrictIncl I h n α) = restrictIncl I h (n + 1) (exteriorDerivative α) :=
  (exteriorDerivative_pullback (Opens.inclusion h) (contMDiff_inclusion h) α).symm

omit [BoundarylessManifold I M] in
/-- Restriction is functorial: restricting from `M` to `W` and then to `W' ≤ W` is restricting
from `M` to `W'`. -/
theorem restrictIncl_restrictOpens {W W' : Opens M} (h : W' ≤ W) {n : ℕ}
    (η : DifferentialForm I M n) :
    restrictIncl I h n (restrictOpens I W n η) = restrictOpens I W' n η := by
  apply ContMDiffSection.ext
  intro q
  exact (restrictIncl_apply I h _ q).trans ((extendByZero_of_mem I _ (h q.2)).trans
    ((restrictOpens_apply I W η _).trans (restrictOpens_apply I W' η q).symm))

theorem exteriorDerivative_mvDifference {n : ℕ}
    (x : DifferentialForm I U n × DifferentialForm I V n) :
    exteriorDerivative (mvDifference I U V n x) =
      mvDifference I U V (n + 1) (exteriorDerivative x.1, exteriorDerivative x.2) := by
  change exteriorDerivativeLinearMap n
      (restrictIncl I (inf_le_left : U ⊓ V ≤ U) n x.1 -
        restrictIncl I (inf_le_right : U ⊓ V ≤ V) n x.2) =
    restrictIncl I (inf_le_left : U ⊓ V ≤ U) (n + 1) (exteriorDerivative x.1) -
      restrictIncl I (inf_le_right : U ⊓ V ≤ V) (n + 1) (exteriorDerivative x.2)
  rw [map_sub]
  exact congrArg₂ (· - ·) (exteriorDerivative_restrictIncl I _ x.1)
    (exteriorDerivative_restrictIncl I _ x.2)

/-- The de Rham complex of `U` times the de Rham complex of `V`. -/
def mvMiddleComplex : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of
    (fun n => ModuleCat.of ℝ (DifferentialForm I U n × DifferentialForm I V n))
    (fun n => ModuleCat.ofHom ((exteriorDerivativeLinearMap (IM := I) (M := U) n).prodMap
      (exteriorDerivativeLinearMap (IM := I) (M := V) n)))
    (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      refine Prod.ext ?_ ?_
      · exact exteriorDerivative_sq x.1
      · exact exteriorDerivative_sq x.2)

theorem mvMiddleComplex_d (n : ℕ) :
    (mvMiddleComplex I U V).d n (n + 1) =
      ModuleCat.ofHom ((exteriorDerivativeLinearMap (IM := I) (M := U) n).prodMap
        (exteriorDerivativeLinearMap (IM := I) (M := V) n)) := by
  unfold mvMiddleComplex
  exact CochainComplex.of_d (V := ModuleCat ℝ) (α := ℕ)
    (fun n => ModuleCat.of ℝ (DifferentialForm I U n × DifferentialForm I V n))
    (fun n => ModuleCat.ofHom ((exteriorDerivativeLinearMap (IM := I) (M := U) n).prodMap
      (exteriorDerivativeLinearMap (IM := I) (M := V) n))) n

/-- The first Mayer–Vietoris map as a map of complexes. -/
def mvRestrictHom : deRhamCochainComplex (IM := I) (M := M) ⟶ mvMiddleComplex I U V where
  f n := ModuleCat.ofHom (mvRestrict I U V n)
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [mvMiddleComplex_d, deRhamCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro η
    refine Prod.ext ?_ ?_
    · exact exteriorDerivative_restrictOpens I U η
    · exact exteriorDerivative_restrictOpens I V η

/-- The second Mayer–Vietoris map as a map of complexes. -/
def mvDifferenceHom :
    mvMiddleComplex I U V ⟶ deRhamCochainComplex (IM := I) (M := (U ⊓ V : Opens M)) where
  f n := ModuleCat.ofHom (mvDifference I U V n)
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [mvMiddleComplex_d, deRhamCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact exteriorDerivative_mvDifference I U V x

theorem mvRestrictHom_comp_mvDifferenceHom :
    mvRestrictHom I U V ≫ mvDifferenceHom I U V = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro η
  exact mvDifference_mvRestrict I U V n η

/-- The Mayer–Vietoris short complex of de Rham complexes
`0 → Ω(M) → Ω(U) × Ω(V) → Ω(U ⊓ V) → 0`. -/
def mvShortComplex : ShortComplex (CochainComplex (ModuleCat ℝ) ℕ) :=
  ShortComplex.mk (mvRestrictHom I U V) (mvDifferenceHom I U V)
    (mvRestrictHom_comp_mvDifferenceHom I U V)

/-- The Mayer–Vietoris sequence of de Rham complexes is short exact. -/
theorem mvShortComplex_shortExact [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (hUV : U ⊔ V = ⊤) : (mvShortComplex I U V).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact exists_mvRestrict_eq I U V hUV n x hx
  · exact (ModuleCat.mono_iff_injective _).mpr (mvRestrict_injective I U V hUV n)
  · exact (ModuleCat.epi_iff_surjective _).mpr (mvDifference_surjective I U V hUV n)

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- The Mayer–Vietoris connecting map `H^n(U ⊓ V) → H^{n+1}(M)` in de Rham cohomology. -/
def mvConnecting (hUV : U ⊔ V = ⊤) (n : ℕ) :
    deRhamCohomology (IM := I) (M := (U ⊓ V : Opens M)) n ⟶
      deRhamCohomology (IM := I) (M := M) (n + 1) :=
  (mvShortComplex_shortExact I U V hUV).δ n (n + 1) rfl

/-- Exactness of `H^n(M) → H^n(Ω(U) × Ω(V)) → H^n(U ⊓ V)`. -/
theorem mayerVietoris_exact_middle (hUV : U ⊔ V = ⊤) (n : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (mvRestrictHom I U V) n)
      (HomologicalComplex.homologyMap (mvDifferenceHom I U V) n)
      (by rw [← HomologicalComplex.homologyMap_comp, mvRestrictHom_comp_mvDifferenceHom,
        HomologicalComplex.homologyMap_zero])).Exact :=
  (mvShortComplex_shortExact I U V hUV).homology_exact₂ n

/-- Exactness of `H^n(Ω(U) × Ω(V)) → H^n(U ⊓ V) → H^{n+1}(M)`. -/
theorem mayerVietoris_exact_connecting_right (hUV : U ⊔ V = ⊤) (n : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (mvDifferenceHom I U V) n)
      (mvConnecting I U V hUV n)
      ((mvShortComplex_shortExact I U V hUV).comp_δ n (n + 1) rfl)).Exact :=
  (mvShortComplex_shortExact I U V hUV).homology_exact₃ n (n + 1) rfl

/-- Exactness of `H^n(U ⊓ V) → H^{n+1}(M) → H^{n+1}(Ω(U) × Ω(V))`. -/
theorem mayerVietoris_exact_connecting_left (hUV : U ⊔ V = ⊤) (n : ℕ) :
    (ShortComplex.mk (mvConnecting I U V hUV n)
      (HomologicalComplex.homologyMap (mvRestrictHom I U V) (n + 1))
      ((mvShortComplex_shortExact I U V hUV).δ_comp n (n + 1) rfl)).Exact :=
  (mvShortComplex_shortExact I U V hUV).homology_exact₁ n (n + 1) rfl

end Complexes

end IndexTheory.DeRham

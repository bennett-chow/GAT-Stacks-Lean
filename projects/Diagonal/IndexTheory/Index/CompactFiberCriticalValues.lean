import DifferentialGeometry.Analysis.Calculus.Sard
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.GDelta.Basic

/-!+# Compact finite-kernel slabs of critical values

For a continuous family on a compact fiber, the image of a closed subset under
`(x,y) ↦ (y,g(x,y))` is closed. If every fixed-parameter image has empty interior,
that image is nowhere dense. Finite-dimensional Sard supplies the latter
hypothesis for the actual nonsurjective partial derivative.

This is a local ingredient for a Fredholm Sard–Smale argument. It does not
construct Fredholm normal charts or a countable atlas, and does not assert
infinite-dimensional Lebesgue measure exists. The range parameter need not be
finite dimensional or locally compact.

The openness-of-surjectivity proof below adapts the private proof in the pinned
`DifferentialGeometry.Analysis.Calculus.Sard` (Apache-2.0), making its exact
finite-codomain contract available here.
-/

noncomputable section
namespace IndexTheory.Index.CompactFiberCriticalValues

open Set Topology MeasureTheory
open scoped ContDiff

section Topological

variable {K Y Z : Type*} [TopologicalSpace K] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- The actual image retaining the range parameter. -/
def fiberImage (g : K × Y → Z) (s : Set (K × Y)) : Set (Y × Z) :=
  (fun p : K × Y => (p.2, g p)) '' s

omit [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace Z] in
theorem mem_fiberImage (g : K × Y → Z) (s : Set (K × Y)) (y : Y) (z : Z) :
    (y, z) ∈ fiberImage g s ↔ ∃ x : K, (x, y) ∈ s ∧ g (x, y) = z := by
  constructor
  · rintro ⟨⟨x, y'⟩, hs, h⟩
    have hy : y' = y := congrArg Prod.fst h
    subst y'
    exact ⟨x, hs, congrArg Prod.snd h⟩
  · rintro ⟨x, hs, h⟩
    exact ⟨(x, y), hs, Prod.ext rfl h⟩

/-- Compactness is required only in the fiber, not in the parameter space. -/
theorem isClosed_fiberImage [CompactSpace K] [T2Space Z]
    {g : K × Y → Z} (hg : Continuous g) {s : Set (K × Y)} (hs : IsClosed s) :
    IsClosed (fiberImage g s) := by
  let t : Set (K × (Y × Z)) :=
    {p | (p.1, p.2.1) ∈ s ∧ g (p.1, p.2.1) = p.2.2}
  have ht : IsClosed t :=
    (hs.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      (isClosed_eq (hg.comp (continuous_fst.prodMk continuous_snd.fst))
        continuous_snd.snd)
  have heq : Prod.snd '' t = fiberImage g s := by
    ext p
    rcases p with ⟨y, z⟩
    rw [mem_fiberImage]
    constructor
    · rintro ⟨⟨x, y', z'⟩, hx, h⟩
      change (y', z') = (y, z) at h
      cases h
      exact ⟨x, hx.1, hx.2⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨(x, y, z), ⟨hx, h⟩, rfl⟩
  rw [← heq]
  exact isClosedMap_snd_of_compactSpace t ht

omit [TopologicalSpace K] in
/-- Empty interior in each fixed-parameter slice rules out product interior. -/
theorem interior_fiberImage_eq_empty {g : K × Y → Z} {s : Set (K × Y)}
    (h : ∀ y : Y, interior {z : Z | ∃ x : K, (x, y) ∈ s ∧ g (x, y) = z} = ∅) :
    interior (fiberImage g s) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨y, z⟩ hz
  let V : Set Z := (fun w : Z => (y, w)) ⁻¹' interior (fiberImage g s)
  have hV : IsOpen V := isOpen_interior.preimage (continuous_const.prodMk continuous_id)
  have hsub : V ⊆ {w : Z | ∃ x : K, (x, y) ∈ s ∧ g (x, y) = w} := by
    intro w hw
    exact (mem_fiberImage g s y w).mp (interior_subset hw)
  have hz' : z ∈ interior {w : Z | ∃ x : K, (x, y) ∈ s ∧ g (x, y) = w} :=
    interior_maximal hsub hV hz
  simp only [h y, mem_empty_iff_false] at hz'

theorem isNowhereDense_fiberImage [CompactSpace K] [T2Space Z]
    {g : K × Y → Z} (hg : Continuous g) {s : Set (K × Y)} (hs : IsClosed s)
    (h : ∀ y : Y, interior {z : Z | ∃ x : K, (x, y) ∈ s ∧ g (x, y) = z} = ∅) :
    IsNowhereDense (fiberImage g s) :=
  (isClosed_fiberImage hg hs).isNowhereDense_iff.mpr (interior_fiberImage_eq_empty h)

end Topological

section FiniteSard

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Y]

/-- Surjectivity is open in operator norm when the target is finite dimensional. -/
theorem isOpen_surjective_finiteTarget :
    IsOpen {L : E →L[ℝ] F | Function.Surjective L} := by
  rw [isOpen_iff_mem_nhds]
  intro L hL
  obtain ⟨R, hR⟩ :=
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hL
  have hLR : L.comp R = ContinuousLinearMap.id ℝ F := by
    ext x
    exact hR x
  have hnh : Set.range (fun A : F ≃L[ℝ] F => (A : F →L[ℝ] F)) ∈ 𝓝 (L.comp R) := by
    rw [hLR]
    exact (ContinuousLinearEquiv.refl ℝ F).nhds
  have hc : Continuous (fun S : E →L[ℝ] F => S.comp R) :=
    continuous_id.clm_comp continuous_const
  apply Filter.mem_of_superset (hc.continuousAt.preimage_mem_nhds hnh)
  rintro S ⟨A, hA⟩
  change (A : F →L[ℝ] F) = S.comp R at hA
  have hs : Function.Surjective (S.comp R) := by
    rw [← hA]
    exact A.surjective
  exact Function.Surjective.of_comp hs

/-- The actual partial derivative with respect to the finite kernel variable. -/
def fiberDerivative (g : E × Y → F) (p : E × Y) : E →L[ℝ] F :=
  fderiv ℝ (fun x : E => g (x, p.2)) p.1

/-- Critical values whose finite kernel coordinate belongs to a chosen slab. -/
def criticalValueSlab (g : E × Y → F) (K : Set E) : Set (Y × F) :=
  fiberImage (fun p : K × Y => g (p.1, p.2))
    {p : K × Y | ¬ Function.Surjective (fiberDerivative g (p.1, p.2))}

omit [FiniteDimensional ℝ F] [TopologicalSpace Y] in
theorem mem_criticalValueSlab (g : E × Y → F) (K : Set E) (y : Y) (z : F) :
    (y, z) ∈ criticalValueSlab g K ↔
      ∃ x ∈ K, ¬ Function.Surjective (fiberDerivative g (x, y)) ∧ g (x, y) = z := by
  rw [criticalValueSlab, mem_fiberImage]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, x.property, hx, h⟩
  · rintro ⟨x, hxK, hx, h⟩
    exact ⟨⟨x, hxK⟩, hx, h⟩

/-- Continuous variation of the actual partial derivative makes criticality closed. -/
theorem isClosed_criticalValueSlab {g : E × Y → F} {K : Set E}
    (hK : IsCompact K)
    (hg : Continuous (fun p : K × Y => g (p.1, p.2)))
    (hd : Continuous (fun p : K × Y => fiberDerivative g (p.1, p.2))) :
    IsClosed (criticalValueSlab g K) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact isClosed_fiberImage hg
    ((isOpen_surjective_finiteTarget (E := E) (F := F)).isClosed_compl.preimage hd)

variable [FiniteDimensional ℝ E]

/-- Finite Sard is applied separately for each parameter, only in E and F. -/
theorem interior_criticalValueSlab_eq_empty {g : E × Y → F} {K U : Set E}
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hg : ∀ y : Y, ContDiffOn ℝ ∞ (fun x : E => g (x, y)) U) :
    interior (criticalValueSlab g K) = ∅ := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  apply interior_fiberImage_eq_empty
  intro y
  apply (Measure.addHaar : Measure F).interior_eq_empty_of_null
  apply measure_mono_null _ ((hg y).sard hU Measure.addHaar)
  rintro z ⟨x, hx, h⟩
  exact ⟨x, ⟨hKU x.property, hx⟩, h⟩

/-- The compact-slab critical values are closed and nowhere dense. -/
theorem criticalValueSlab_closed_nowhereDense {g : E × Y → F} {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hg : Continuous (fun p : K × Y => g (p.1, p.2)))
    (hd : Continuous (fun p : K × Y => fiberDerivative g (p.1, p.2)))
    (hsmooth : ∀ y : Y, ContDiffOn ℝ ∞ (fun x : E => g (x, y)) U) :
    IsClosed (criticalValueSlab g K) ∧ IsNowhereDense (criticalValueSlab g K) := by
  have hc := isClosed_criticalValueSlab hK hg hd
  exact ⟨hc, hc.isNowhereDense_iff.mpr
    (interior_criticalValueSlab_eq_empty hU hKU hsmooth)⟩

end FiniteSard

section SmoothFamily

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Restrict only the range parameter to the open parameter chart. -/
def parameterRestriction (g : E × Y → F) (V : Set Y) : E × V → F :=
  fun p => g (p.1, p.2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem fiberDerivative_parameterRestriction {g : E × Y → F} {U : Set E} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g (U ×ˢ V))
    {x : E} (hx : x ∈ U) (y : V) :
    fiberDerivative (parameterRestriction g V) (x, y) =
      (fderiv ℝ g (x, (y : Y))).comp (ContinuousLinearMap.inl ℝ E Y) := by
  have hp : (x, (y : Y)) ∈ U ×ˢ V := ⟨hx, y.property⟩
  have hgd := (hg.contDiffAt ((hU.prod hV).mem_nhds hp)).differentiableAt (by simp)
  exact (hgd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x (y : Y))).fderiv

/-- Joint C∞ smoothness on an actual open product supplies all partial-derivative
continuity hypotheses. The conclusion is relative to the parameter chart V. -/
theorem criticalValueSlab_closed_nowhereDense_of_contDiffOn
    {g : E × Y → F} {K U : Set E} {V : Set Y}
    (hK : IsCompact K) (hU : IsOpen U) (hV : IsOpen V) (hKU : K ⊆ U)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ V)) :
    IsClosed (criticalValueSlab (parameterRestriction g V) K) ∧
      IsNowhereDense (criticalValueSlab (parameterRestriction g V) K) := by
  have hc : Continuous (fun p : K × V => ((p.1 : E), (p.2 : Y))) :=
    continuous_fst.subtype_val.prodMk continuous_snd.subtype_val
  have hm : ∀ p : K × V, ((p.1 : E), (p.2 : Y)) ∈ U ×ˢ V :=
    fun p => ⟨hKU p.1.property, p.2.property⟩
  have hgc : Continuous (fun p : K × V => g (p.1, p.2)) :=
    hg.continuousOn.comp_continuous hc hm
  have hdc : Continuous (fun p : K × V => fderiv ℝ g (p.1, p.2)) :=
    (hg.continuousOn_fderiv_of_isOpen (hU.prod hV) (by simp)).comp_continuous hc hm
  have hd : Continuous (fun p : K × V =>
      fiberDerivative (parameterRestriction g V) (p.1, p.2)) := by
    have heq : (fun p : K × V => fiberDerivative (parameterRestriction g V) (p.1, p.2)) =
        (fun p : K × V => (fderiv ℝ g (p.1, p.2)).comp
          (ContinuousLinearMap.inl ℝ E Y)) := by
      funext p
      exact fiberDerivative_parameterRestriction hU hV hg (hKU p.1.property) p.2
    rw [heq]
    exact hdc.clm_comp continuous_const
  apply criticalValueSlab_closed_nowhereDense hK hU hKU hgc hd
  intro y
  have hi : ContDiffOn ℝ ∞ (fun x : E => (x, (y : Y))) U :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  exact hg.comp hi (fun x hx => ⟨hx, y.property⟩)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The normal-form derivative is onto exactly when its finite-coordinate
partial derivative is onto. This connects the Sard critical set to the actual
critical set of `(x,y) ↦ (y,g(x,y))`. -/
theorem surjective_normalDerivative_iff (T : (E × Y) →L[ℝ] F) :
    Function.Surjective ((ContinuousLinearMap.snd ℝ E Y).prod T) ↔
      Function.Surjective (T.comp (ContinuousLinearMap.inl ℝ E Y)) := by
  constructor
  · intro h z
    obtain ⟨⟨x, y⟩, hxy⟩ := h (0, z)
    have hy : y = 0 := congrArg Prod.fst hxy
    subst y
    exact ⟨x, congrArg Prod.snd hxy⟩
  · intro h p
    rcases p with ⟨y, z⟩
    obtain ⟨x, hx⟩ := h (z - T (0, y))
    refine ⟨(x, y), Prod.ext rfl ?_⟩
    change T (x, y) = z
    change T (x, 0) = z - T (0, y) at hx
    calc
      T (x, y) = T ((x, 0) + (0, y)) := by congr 1; simp
      _ = T (x, 0) + T (0, y) := map_add T _ _
      _ = z := by rw [hx, sub_add_cancel]

end SmoothFamily

end IndexTheory.Index.CompactFiberCriticalValues

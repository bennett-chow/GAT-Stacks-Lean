import IndexTheory.Index.CompactFiberCriticalValues
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Compactness.SigmaCompact

/-!+# Countable critical values and common regular parameters

An open finite-dimensional kernel chart admits a countable compact covering.
The actual critical values of a smooth normal-form map are therefore meagre,
by the compact-fiber Sard theorem. Meagreness transports through inducing
target chart maps, so a supplied countable cover of critical values gives an
ambient meagre set. Baire then gives dense common regular values for two maps.

The countable normal charts themselves, their existence for a Fredholm map,
and the geometric Banach manifold are not assumed as completed conclusions.
This file proves the precise topological assembly once those actual charts
and their critical-value coverage are provided.
-/

noncomputable section
namespace IndexTheory.Index.CountableCriticalValues

open Set Topology TopologicalSpace Filter
open CompactFiberCriticalValues
open scoped ContDiff

section ChartTransport

variable {P : Type*} [TopologicalSpace P]
  {ι : Type*} [Countable ι] {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]

/-- A countable critical-value cover in actual inducing target charts is meagre
in the ambient target. Relative closedness is never asserted to be ambient
closedness. Open target embeddings in particular satisfy this contract. -/
theorem isMeagre_of_countable_chart_cover
    (e : ∀ i, Z i → P) (he : ∀ i, IsInducing (e i))
    (s : ∀ i, Set (Z i)) (hs : ∀ i, IsMeagre (s i))
    {bad : Set P} (hcover : bad ⊆ ⋃ i, e i '' s i) : IsMeagre bad :=
  (isMeagre_iUnion (fun i => (he i).isMeagre_image (hs i))).mono hcover

/-- Relative nowhere-dense chart pieces give an ambient meagre cover. -/
theorem isMeagre_of_countable_nowhereDense_chart_cover
    (e : ∀ i, Z i → P) (he : ∀ i, IsInducing (e i))
    (s : ∀ i, Set (Z i)) (hs : ∀ i, IsNowhereDense (s i))
    {bad : Set P} (hcover : bad ⊆ ⋃ i, e i '' s i) : IsMeagre bad :=
  isMeagre_of_countable_chart_cover e he s (fun i => (hs i).isMeagre) hcover

end ChartTransport

section FiniteKernelCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Only the finite-dimensional open kernel chart is exhausted by compact sets. -/
theorem exists_compact_kernel_cover {U : Set E} (hU : IsOpen U) :
    ∃ K : ℕ → Set E, (∀ n, IsCompact (K n)) ∧
      (∀ n, K n ⊆ U) ∧ (⋃ n, K n) = U := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let K : ℕ → Set E := fun n => Subtype.val '' compactCovering U n
  refine ⟨K, ?_, ?_, ?_⟩
  · intro n
    exact (isCompact_compactCovering U n).image continuous_subtype_val
  · intro n x hx
    rcases hx with ⟨x, _, rfl⟩
    exact x.property
  · change (⋃ n, Subtype.val '' compactCovering U n) = U
    rw [← image_iUnion, iUnion_compactCovering, image_univ, Subtype.range_coe]

end FiniteKernelCover

section NormalForm

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The entire open kernel chart has meagre critical values, obtained from
an actual countable compact covering and finite-dimensional Sard. -/
theorem isMeagre_criticalValueSlab_of_contDiffOn
    {g : E × Y → F} {U : Set E} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g (U ×ˢ V)) :
    IsMeagre (criticalValueSlab (parameterRestriction g V) U) := by
  obtain ⟨K, hK, hKU, hcover⟩ := exists_compact_kernel_cover hU
  have hn : ∀ n, IsMeagre (criticalValueSlab (parameterRestriction g V) (K n)) :=
    fun n => (criticalValueSlab_closed_nowhereDense_of_contDiffOn
      (hK n) hU hV (hKU n) hg).2.isMeagre
  apply (isMeagre_iUnion hn).mono
  rintro ⟨y, z⟩ hp
  obtain ⟨x, hxU, hx, h⟩ := (mem_criticalValueSlab _ _ y z).mp hp
  have hxcover : x ∈ ⋃ n, K n := hcover.symm ▸ hxU
  obtain ⟨n, hxn⟩ := mem_iUnion.mp hxcover
  exact mem_iUnion.mpr ⟨n, (mem_criticalValueSlab _ _ y z).mpr ⟨x, hxn, hx, h⟩⟩

end NormalForm

section ActualCriticalValues

variable {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Actual critical values of a map at points in a specified source set. -/
def criticalValuesWithin (f : X → P) (U : Set X) : Set P :=
  f '' {x | x ∈ U ∧ ¬ Function.Surjective (fderiv ℝ f x)}

/-- Regularity at every preimage in the specified source set. -/
def regularValuesWithin (f : X → P) (U : Set X) : Set P :=
  {y | ∀ x ∈ U, f x = y → Function.Surjective (fderiv ℝ f x)}

theorem regularValuesWithin_eq_compl (f : X → P) (U : Set X) :
    regularValuesWithin f U = (criticalValuesWithin f U)ᶜ := by
  ext y
  constructor
  · intro h
    rintro ⟨x, ⟨hx, hn⟩, hxy⟩
    exact hn (h x hx hxy)
  · intro h x hx hxy
    by_contra hn
    exact h ⟨x, ⟨hx, hn⟩, hxy⟩

/-- Proven meagreness of the actual critical values gives residual regularity. -/
theorem regularValuesWithin_mem_residual {f : X → P} {U : Set X}
    (h : IsMeagre (criticalValuesWithin f U)) :
    regularValuesWithin f U ∈ residual P := by
  rw [regularValuesWithin_eq_compl]
  exact h

end ActualCriticalValues

section NormalFormCriticalValues

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The actual Fredholm normal-form map. -/
def normalMap (g : E × Y → F) : E × Y → Y × F := fun p => (p.2, g p)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem fderiv_normalMap {g : E × Y → F} {p : E × Y}
    (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ (normalMap g) p = (ContinuousLinearMap.snd ℝ E Y).prod (fderiv ℝ g p) :=
  ((ContinuousLinearMap.snd ℝ E Y).hasFDerivAt.prodMk hg.hasFDerivAt).fderiv

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The actual normal-map critical values coincide with the included finite
partial-derivative critical values. This also handles zero-dimensional fibers. -/
theorem criticalValuesWithin_normalMap_eq
    {g : E × Y → F} {U : Set E} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g (U ×ˢ V)) :
    criticalValuesWithin (normalMap g) (U ×ˢ V) =
      (fun p : V × F => ((p.1 : Y), p.2)) ''
        criticalValueSlab (parameterRestriction g V) U := by
  have hcrit : ∀ (x : E) (hx : x ∈ U) (y : V),
      Function.Surjective (fderiv ℝ (normalMap g) (x, (y : Y))) ↔
        Function.Surjective (fiberDerivative (parameterRestriction g V) (x, y)) := by
    intro x hx y
    have hp : (x, (y : Y)) ∈ U ×ˢ V := ⟨hx, y.property⟩
    have hgd := (hg.contDiffAt ((hU.prod hV).mem_nhds hp)).differentiableAt (by simp)
    rw [fderiv_normalMap hgd, surjective_normalDerivative_iff,
      fiberDerivative_parameterRestriction hU hV hg hx y]
  ext p
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hc⟩, rfl⟩
    refine ⟨(⟨y, hy⟩, g (x, y)), ?_, rfl⟩
    apply (mem_criticalValueSlab _ _ _ _).mpr
    exact ⟨x, hx, fun h => hc ((hcrit x hx ⟨y, hy⟩).mpr h), rfl⟩
  · rintro ⟨⟨y, z⟩, h, rfl⟩
    obtain ⟨x, hx, hc, hxz⟩ := (mem_criticalValueSlab _ _ y z).mp h
    refine ⟨(x, y), ⟨⟨hx, y.property⟩, ?_⟩, Prod.ext rfl hxz⟩
    exact fun h => hc ((hcrit x hx y).mp h)

/-- Finite-dimensional Sard plus compact exhaustion proves actual normal-form
critical values meagre in the full target Y×F, not merely in its chart. -/
theorem isMeagre_criticalValuesWithin_normalMap
    {g : E × Y → F} {U : Set E} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g (U ×ˢ V)) :
    IsMeagre (criticalValuesWithin (normalMap g) (U ×ˢ V)) := by
  rw [criticalValuesWithin_normalMap_eq hU hV hg]
  have hi : IsInducing (fun p : V × F => ((p.1 : Y), p.2)) :=
    IsInducing.subtypeVal.prodMap IsInducing.id
  exact hi.isMeagre_image (isMeagre_criticalValueSlab_of_contDiffOn hU hV hg)

end NormalFormCriticalValues

section CommonRegularValues

variable {X₁ X₂ P : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The two regular-value sets use exactly the same target and parameter. -/
theorem common_regularValuesWithin_residual
    {f₁ : X₁ → P} {f₂ : X₂ → P} {U₁ : Set X₁} {U₂ : Set X₂}
    (h₁ : IsMeagre (criticalValuesWithin f₁ U₁))
    (h₂ : IsMeagre (criticalValuesWithin f₂ U₂)) :
    regularValuesWithin f₁ U₁ ∩ regularValuesWithin f₂ U₂ ∈ residual P :=
  inter_mem (regularValuesWithin_mem_residual h₁) (regularValuesWithin_mem_residual h₂)

theorem dense_common_regularValuesWithin [BaireSpace P]
    {f₁ : X₁ → P} {f₂ : X₂ → P} {U₁ : Set X₁} {U₂ : Set X₂}
    (h₁ : IsMeagre (criticalValuesWithin f₁ U₁))
    (h₂ : IsMeagre (criticalValuesWithin f₂ U₂)) :
    Dense (regularValuesWithin f₁ U₁ ∩ regularValuesWithin f₂ U₂) :=
  dense_of_mem_residual (common_regularValuesWithin_residual h₁ h₂)

/-- Common regular values exist in every nonempty open parameter set. -/
theorem exists_common_regularValueWithin_open [BaireSpace P]
    {f₁ : X₁ → P} {f₂ : X₂ → P} {U₁ : Set X₁} {U₂ : Set X₂}
    (h₁ : IsMeagre (criticalValuesWithin f₁ U₁))
    (h₂ : IsMeagre (criticalValuesWithin f₂ U₂))
    {W : Set P} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ y ∈ W, y ∈ regularValuesWithin f₁ U₁ ∧ y ∈ regularValuesWithin f₂ U₂ := by
  obtain ⟨y, hyW, hy⟩ := (dense_common_regularValuesWithin h₁ h₂).inter_open_nonempty W hW hne
  exact ⟨y, hyW, hy⟩

end CommonRegularValues

end IndexTheory.Index.CountableCriticalValues

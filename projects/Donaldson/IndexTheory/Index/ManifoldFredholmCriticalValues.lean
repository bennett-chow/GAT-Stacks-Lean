import IndexTheory.Index.FredholmCriticalValues
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Critical values of actual smooth Fredholm maps on Banach manifolds

Actual manifold derivatives are transported through actual extended charts.
Their critical images are covered by a countable family of chart critical
images, each meagre by the proved open-domain Fredholm Sard theorem.

The critical-image transport follows the pinned DifferentialGeometry
`Topology/Manifold/Sard.lean` proof, replacing compact finite-dimensional
source/Haar-null arguments by countable charts and Fredholm meagreness.
The upstream Apache-2.0 license is retained in the review notes.
-/

noncomputable section
namespace IndexTheory.Index.ManifoldFredholmCriticalValues
open Manifold Set Topology Filter TopologicalSpace
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Intrinsic critical values use the actual manifold derivative. -/
def criticalValues (f : M → F) : Set F :=
  f '' {x | ¬ Function.Surjective (mfderiv I 𝓘(ℝ, F) f x)}

/-- Intrinsic regularity requires surjectivity at every actual preimage. -/
def regularValues (f : M → F) : Set F :=
  {y | ∀ x, f x = y → Function.Surjective (mfderiv I 𝓘(ℝ, F) f x)}

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem regularValues_eq_compl (f : M → F) :
    regularValues (I := I) f = (criticalValues (I := I) f)ᶜ := by
  ext y
  constructor
  · intro h
    rintro ⟨x, hc, hxy⟩
    exact hc (h x hxy)
  · intro h x hxy
    by_contra hc
    exact h ⟨x, hc, hxy⟩

/-- Fredholmness of the intrinsic derivative supplies Fredholmness of the
actual coordinate derivative, using invertible chart tangent maps. -/
theorem isFredholm_fderiv_in_chart {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hFredholm : ∀ x, (mfderiv I 𝓘(ℝ, F) f x).IsFredholm)
    (p : M) {z : E} (hz : z ∈ (extChartAt I p).target) :
    (fderiv ℝ (f ∘ (extChartAt I p).symm) z).IsFredholm := by
  have hinv : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm z :=
    (mdifferentiableOn_extChartAt_symm (I := I) (x := p) z hz).mdifferentiableAt
      ((isOpen_extChartAt_target p).mem_nhds hz)
  have hi := isInvertible_mfderivWithin_extChartAt_symm (I := I) hz
  rw [I.range_eq_univ, mfderivWithin_univ] at hi
  have hm : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f ∘ (extChartAt I p).symm) z).IsFredholm := by
    rw [mfderiv_comp z (hf.mdifferentiableAt (by simp)) hinv]
    exact (hFredholm _).comp hi.isFredholm
  rw [mfderiv_eq_fderiv] at hm
  exact ContinuousLinearMap.isFredholm_comp_equiv.mp
    (ContinuousLinearMap.isFredholm_equiv_comp.mp hm)

/-- Surjectivity of the coordinate derivative implies surjectivity of the
actual intrinsic derivative; this is the critical-image coverage direction. -/
theorem surjective_mfderiv_of_surjective_fderiv_chart {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (p : M) {z : E} (hz : z ∈ (extChartAt I p).target)
    (h : Function.Surjective (fderiv ℝ (f ∘ (extChartAt I p).symm) z)) :
    Function.Surjective (mfderiv I 𝓘(ℝ, F) f ((extChartAt I p).symm z)) := by
  have hinv : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm z :=
    (mdifferentiableOn_extChartAt_symm (I := I) (x := p) z hz).mdifferentiableAt
      ((isOpen_extChartAt_target p).mem_nhds hz)
  have hm : Function.Surjective
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f ∘ (extChartAt I p).symm) z) := by
    rw [mfderiv_eq_fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f ((extChartAt I p).symm z))).symm.surjective.comp
      (h.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).surjective)
  rw [mfderiv_comp z (hf.mdifferentiableAt (by simp)) hinv] at hm
  exact Function.Surjective.of_comp hm

/-- Full derivative-surjectivity equivalence in an actual extended chart. -/
theorem surjective_fderiv_chart_iff {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (p : M) {z : E} (hz : z ∈ (extChartAt I p).target) :
    Function.Surjective (fderiv ℝ (f ∘ (extChartAt I p).symm) z) ↔
      Function.Surjective (mfderiv I 𝓘(ℝ, F) f ((extChartAt I p).symm z)) := by
  refine ⟨surjective_mfderiv_of_surjective_fderiv_chart hf p hz, ?_⟩
  intro h
  have hinv : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm z :=
    (mdifferentiableOn_extChartAt_symm (I := I) (x := p) z hz).mdifferentiableAt
      ((isOpen_extChartAt_target p).mem_nhds hz)
  have hi := isInvertible_mfderivWithin_extChartAt_symm (I := I) hz
  rw [I.range_eq_univ, mfderivWithin_univ] at hi
  have hm : Function.Surjective
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f ∘ (extChartAt I p).symm) z) := by
    rw [mfderiv_comp z (hf.mdifferentiableAt (by simp)) hinv]
    exact h.comp hi.bijective.surjective
  rw [mfderiv_eq_fderiv] at hm
  intro w
  obtain ⟨v, hv⟩ := hm ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
    (f ((extChartAt I p).symm z))).symm w)
  exact ⟨NormedSpace.fromTangentSpace z v,
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f ((extChartAt I p).symm z))).symm.injective hv⟩

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- The chart target is Lindelöf because it is the continuous image of the
actual chart source in a second-countable manifold. Model separability is
not added as an independent hypothesis. -/
theorem isLindelof_chart_target [SecondCountableTopology M] (p : M) :
    IsLindelof (extChartAt I p).target := by
  rw [← (extChartAt I p).image_source_eq_target]
  exact (HereditarilyLindelofSpace.isLindelof _).image_of_continuousOn
    (continuousOn_extChartAt (I := I) (x := p))

/-- Intrinsic critical values of a C∞ Fredholm map on an actual
second-countable boundaryless Banach manifold are meagre. -/
theorem isMeagre_criticalValues [CompleteSpace E] [SecondCountableTopology M]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hFredholm : ∀ x, (mfderiv I 𝓘(ℝ, F) f x).IsFredholm) :
    IsMeagre (criticalValues (I := I) f) := by
  classical
  let c (p : M) := extChartAt I p
  let bad (p : M) := CountableCriticalValues.criticalValuesWithin
    (f ∘ (c p).symm) (c p).target
  have hbad (p : M) : IsMeagre (bad p) := by
    have hlocal : ContDiffOn ℝ ∞ (f ∘ (c p).symm) (c p).target :=
      contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
    exact FredholmCriticalValues.isMeagre_criticalValuesWithin_of_isLindelof
      (isOpen_extChartAt_target p) (isLindelof_chart_target p) hlocal
      (fun z hz => isFredholm_fderiv_in_chart hf hFredholm p hz)
  have hcover : (univ : Set M) ⊆ ⋃ p : M, (c p).source := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_extChartAt_source x⟩
  obtain ⟨s, hs, hscov⟩ := isLindelof_univ.elim_countable_subcover
    (fun p : M => (c p).source) (fun p => isOpen_extChartAt_source p) hcover
  apply (isMeagre_biUnion hs (fun p _ => hbad p)).mono
  rintro y ⟨x, hxcrit, rfl⟩
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hscov (mem_univ x))
  refine mem_iUnion₂.mpr ⟨p, hp, (c p) x, ⟨(c p).map_source hxp, ?_⟩, ?_⟩
  · intro hsurj
    have h := surjective_mfderiv_of_surjective_fderiv_chart hf p ((c p).map_source hxp) hsurj
    rw [(c p).left_inv hxp] at h
    exact hxcrit h
  · exact congrArg f ((c p).left_inv hxp)

/-- Regular values of the actual manifold map form a residual set. -/
theorem regularValues_mem_residual [CompleteSpace E] [SecondCountableTopology M]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hFredholm : ∀ x, (mfderiv I 𝓘(ℝ, F) f x).IsFredholm) :
    regularValues (I := I) f ∈ residual F := by
  rw [regularValues_eq_compl]
  exact isMeagre_criticalValues hf hFredholm

/-- Two actual smooth Fredholm maps on the same manifold have a residual
set of common regular values in their same target. -/
theorem common_regularValues_mem_residual [CompleteSpace E] [SecondCountableTopology M]
    {f₁ f₂ : M → F} (hf₁ : ContMDiff I 𝓘(ℝ, F) ∞ f₁)
    (hf₂ : ContMDiff I 𝓘(ℝ, F) ∞ f₂)
    (hFredholm₁ : ∀ x, (mfderiv I 𝓘(ℝ, F) f₁ x).IsFredholm)
    (hFredholm₂ : ∀ x, (mfderiv I 𝓘(ℝ, F) f₂ x).IsFredholm) :
    regularValues (I := I) f₁ ∩ regularValues (I := I) f₂ ∈ residual F :=
  inter_mem (regularValues_mem_residual hf₁ hFredholm₁)
    (regularValues_mem_residual hf₂ hFredholm₂)

/-- In a Baire target, the same actual common-regular set is dense. -/
theorem dense_common_regularValues [CompleteSpace E] [SecondCountableTopology M]
    [BaireSpace F] {f₁ f₂ : M → F} (hf₁ : ContMDiff I 𝓘(ℝ, F) ∞ f₁)
    (hf₂ : ContMDiff I 𝓘(ℝ, F) ∞ f₂)
    (hFredholm₁ : ∀ x, (mfderiv I 𝓘(ℝ, F) f₁ x).IsFredholm)
    (hFredholm₂ : ∀ x, (mfderiv I 𝓘(ℝ, F) f₂ x).IsFredholm) :
    Dense (regularValues (I := I) f₁ ∩ regularValues (I := I) f₂) :=
  dense_of_mem_residual (common_regularValues_mem_residual hf₁ hf₂ hFredholm₁ hFredholm₂)

/-- A single parameter in any nonempty open target set is regular for BOTH
actual maps, at EVERY preimage point on the same actual source manifold. -/
theorem exists_common_regularValue_open [CompleteSpace E] [SecondCountableTopology M]
    [BaireSpace F] {f₁ f₂ : M → F} (hf₁ : ContMDiff I 𝓘(ℝ, F) ∞ f₁)
    (hf₂ : ContMDiff I 𝓘(ℝ, F) ∞ f₂)
    (hFredholm₁ : ∀ x, (mfderiv I 𝓘(ℝ, F) f₁ x).IsFredholm)
    (hFredholm₂ : ∀ x, (mfderiv I 𝓘(ℝ, F) f₂ x).IsFredholm)
    {W : Set F} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ y ∈ W, (∀ x, f₁ x = y → Function.Surjective (mfderiv I 𝓘(ℝ, F) f₁ x)) ∧
      (∀ x, f₂ x = y → Function.Surjective (mfderiv I 𝓘(ℝ, F) f₂ x)) := by
  obtain ⟨y, hyW, hy⟩ := (dense_common_regularValues hf₁ hf₂ hFredholm₁ hFredholm₂).inter_open_nonempty
    W hW hne
  exact ⟨y, hyW, hy⟩

end IndexTheory.Index.ManifoldFredholmCriticalValues

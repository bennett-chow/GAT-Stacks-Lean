import IndexTheory.Index.FredholmNormalForm
import IndexTheory.Index.CountableCriticalValues
import Mathlib.Topology.Compactness.Lindelof

/-!
# Critical values of actual smooth Fredholm maps

The source normal chart is produced by the inverse function theorem at the
actual derivative. The chain rule proves its critical-point correspondence.
Finite-dimensional Sard and countable compact slabs then give local meagreness;
a Lindelöf source cover gives the open-domain Fredholm Sard theorem.

The source-coordinate derivative lemma adapts the private
`surjective_fderiv_comp_symm_iff` from the pinned DifferentialGeometry
`Analysis/Calculus/Sard.lean` (Apache-2.0; license retained in the review notes).
-/

noncomputable section
namespace IndexTheory.Index.FredholmCriticalValues
open Set Topology Filter TopologicalSpace
open FredholmNormalForm CountableCriticalValues
open scoped ContDiff

variable {E F X Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Actual source-chart inversion preserves derivative surjectivity. -/
theorem surjective_fderiv_comp_symm_iff (e : OpenPartialHomeomorph E X)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f e.source)
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    {y : X} (hy : y ∈ e.target) :
    Function.Surjective (fderiv ℝ (f ∘ e.symm) y) ↔
      Function.Surjective (fderiv ℝ f (e.symm y)) := by
  have hx := e.map_target hy
  have hd := (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hi := (hei.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hfd := (hf.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hleft : (e.symm ∘ e) =ᶠ[𝓝 (e.symm y)] id := by
    filter_upwards [e.open_source.mem_nhds hx] with x hx using e.left_inv hx
  have hi' : HasFDerivAt e.symm (fderiv ℝ e.symm y) (e (e.symm y)) := by
    simpa only [e.right_inv hy] using hi.hasFDerivAt
  have hinv : (fderiv ℝ e.symm y).comp (fderiv ℝ e (e.symm y)) =
      ContinuousLinearMap.id ℝ E := by
    have hchain : HasFDerivAt (e.symm ∘ e)
        ((fderiv ℝ e.symm y).comp (fderiv ℝ e (e.symm y))) (e.symm y) := by
      simpa only [e.right_inv hy] using hi'.comp (e.symm y) hd.hasFDerivAt
    exact hchain.unique ((hasFDerivAt_id _).congr_of_eventuallyEq hleft)
  have hsurj : Function.Surjective (fderiv ℝ e.symm y) := by
    intro x
    refine ⟨fderiv ℝ e (e.symm y) x, ?_⟩
    exact congrArg (fun L : E →L[ℝ] E => L x) hinv
  rw [fderiv_comp y hfd hi]
  change Function.Surjective ((fderiv ℝ f (e.symm y)) ∘ (fderiv ℝ e.symm y)) ↔ _
  exact ⟨Function.Surjective.of_comp, fun h => h.comp hsurj⟩

/-- A genuine target linear equivalence preserves derivative surjectivity. -/
theorem surjective_fderiv_targetEquiv_iff (Q : F ≃L[ℝ] Z)
    {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) :
    Function.Surjective (fderiv ℝ (Q ∘ f) x) ↔
      Function.Surjective (fderiv ℝ f x) := by
  rw [fderiv_comp x Q.differentiableAt hf, Q.fderiv]
  change Function.Surjective (Q ∘ fderiv ℝ f x) ↔ _
  constructor
  · intro h y
    obtain ⟨v, hv⟩ := h (Q y)
    exact ⟨v, Q.injective hv⟩
  · exact fun h => Q.surjective.comp h

/-- The critical-point correspondence is derived from the actual normal-form
identity and chain rule, with no critical-set correspondence hypothesis. -/
theorem surjective_fderiv_normalForm_iff {D : E →L[ℝ] F}
    (p : D.FredholmPackage) {f : E → F}
    (e : OpenPartialHomeomorph E (p.decDom.X₀ × p.decCodom.X₁))
    (heq : (e : E → p.decDom.X₀ × p.decCodom.X₁) = coordinateMap p f)
    (hf : ContDiffOn ℝ ∞ f e.source)
    (hei : ContDiffOn ℝ ∞ e.symm e.target)
    {z : p.decDom.X₀ × p.decCodom.X₁} (hz : z ∈ e.target) :
    Function.Surjective (fderiv ℝ (normalMap (remainder p f e)) z) ↔
      Function.Surjective (fderiv ℝ f (e.symm z)) := by
  have he : ContDiffOn ℝ ∞ e e.source := by
    rw [heq]
    exact contDiffOn_coordinateMap p hf
  have hn : normalMap (remainder p f e) =ᶠ[𝓝 z]
      ((targetCoordinates p) ∘ f) ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact (normalForm_eq p f e heq hw).symm
  rw [hn.fderiv_eq,
    surjective_fderiv_comp_symm_iff e
      ((targetCoordinates p).contDiff.comp_contDiffOn hf) he hei hz]
  exact surjective_fderiv_targetEquiv_iff (targetCoordinates p)
    ((hf.contDiffAt (e.open_source.mem_nhds (e.map_target hz))).differentiableAt (by simp))

/-- A Fredholm derivative at a point produces an actual open neighborhood
whose original-map critical values are meagre in the original target. -/
theorem exists_open_isMeagre_criticalValuesWithin [CompleteSpace E]
    {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {a : E} (ha : a ∈ s) (hFredholm : (fderiv ℝ f a).IsFredholm) :
    ∃ t : Set E, IsOpen t ∧ a ∈ t ∧ t ⊆ s ∧
      IsMeagre (criticalValuesWithin f t) := by
  obtain ⟨p, e, heq, hae, hes, hei, hg, _⟩ :=
    exists_smooth_normalForm hs hf ha hFredholm
  obtain ⟨U, V, hU, haU, hV, haV, hUV⟩ := exists_open_product_in_target p e hae
  let : FiniteDimensional ℝ p.decDom.X₀ := p.decDom.finite_X₀
  let : FiniteDimensional ℝ p.decCodom.X₀ := p.decCodom.finite_X₀
  let t := e.source ∩ e ⁻¹' (U ×ˢ V)
  refine ⟨t, e.isOpen_inter_preimage (hU.prod hV), ⟨hae, haU, haV⟩,
    fun _ hx => hes hx.1, ?_⟩
  have hn := isMeagre_criticalValuesWithin_normalMap hU hV (hg.mono hUV)
  have hm := (targetCoordinates p).symm.toHomeomorph.isInducing.isMeagre_image hn
  apply hm.mono
  rintro y ⟨x, ⟨hx, hc⟩, rfl⟩
  have hxtarget := e.map_source hx.1
  refine ⟨normalMap (remainder p f e) (e x), ?_, ?_⟩
  · refine ⟨e x, ⟨hx.2, ?_⟩, rfl⟩
    intro hsurj
    have h := (surjective_fderiv_normalForm_iff p e heq (hf.mono hes) hei hxtarget).mp hsurj
    rw [e.left_inv hx.1] at h
    exact hc h
  · have h := normalForm_eq p f e heq hxtarget
    rw [e.left_inv hx.1] at h
    change (targetCoordinates p).symm (normalMap (remainder p f e) (e x)) = f x
    rw [normalMap, ← h]
    exact (targetCoordinates p).symm_apply_apply (f x)

/-- Actual smooth Fredholm maps on an open Lindelöf source have meagre
critical values. The countable cover consists of the proved local charts. -/
theorem isMeagre_criticalValuesWithin_of_isLindelof [CompleteSpace E]
    {f : E → F} {s : Set E} (hs : IsOpen s) (hsl : IsLindelof s)
    (hf : ContDiffOn ℝ ∞ f s)
    (hFredholm : ∀ x ∈ s, (fderiv ℝ f x).IsFredholm) :
    IsMeagre (criticalValuesWithin f s) := by
  classical
  have hlocal : ∀ x : s, ∃ t : Set E, IsOpen t ∧ (x : E) ∈ t ∧ t ⊆ s ∧
      IsMeagre (criticalValuesWithin f t) :=
    fun x => exists_open_isMeagre_criticalValuesWithin hs hf x.property (hFredholm x x.property)
  choose t hto hxt hts htm using hlocal
  obtain ⟨c, hc, hcover⟩ := hsl.elim_nhds_subcover'
    (fun x hx => t ⟨x, hx⟩) (fun x hx => (hto ⟨x, hx⟩).mem_nhds (hxt ⟨x, hx⟩))
  apply (isMeagre_biUnion hc (fun x _ => htm x)).mono
  rintro y ⟨x, ⟨hxs, hcrit⟩, rfl⟩
  obtain ⟨i, hic, hxit⟩ := mem_iUnion₂.mp (hcover hxs)
  exact mem_iUnion₂.mpr ⟨i, hic, ⟨x, ⟨hxit, hcrit⟩, rfl⟩⟩

/-- Open-domain Sard for a smooth Fredholm map on a second-countable Banach
source. No target completeness, separability, or finite dimension is needed
for this meagreness conclusion. -/
theorem isMeagre_criticalValuesWithin [CompleteSpace E] [SecondCountableTopology E]
    {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hFredholm : ∀ x ∈ s, (fderiv ℝ f x).IsFredholm) :
    IsMeagre (criticalValuesWithin f s) :=
  isMeagre_criticalValuesWithin_of_isLindelof hs
    (HereditarilyLindelofSpace.isLindelof s) hf hFredholm

/-- In a normed source, separability supplies the countable source topology. -/
theorem isMeagre_criticalValuesWithin_of_separable [CompleteSpace E] [SeparableSpace E]
    {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hFredholm : ∀ x ∈ s, (fderiv ℝ f x).IsFredholm) :
    IsMeagre (criticalValuesWithin f s) :=
  isMeagre_criticalValuesWithin hs hf hFredholm

/-- Residual regular values for the actual smooth Fredholm map. -/
theorem regularValuesWithin_mem_residual_of_fredholm
    [CompleteSpace E] [SecondCountableTopology E]
    {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hFredholm : ∀ x ∈ s, (fderiv ℝ f x).IsFredholm) :
    regularValuesWithin f s ∈ residual F :=
  regularValuesWithin_mem_residual (isMeagre_criticalValuesWithin hs hf hFredholm)

/-- Two actual smooth Fredholm maps have a common regular value in every
nonempty open part of their same Baire target. -/
theorem exists_common_regularValueWithin_open_of_fredholm
    [CompleteSpace E] [SecondCountableTopology E]
    [CompleteSpace X] [SecondCountableTopology X] [BaireSpace F]
    {f₁ : E → F} {f₂ : X → F} {s₁ : Set E} {s₂ : Set X}
    (hs₁ : IsOpen s₁) (hs₂ : IsOpen s₂)
    (hf₁ : ContDiffOn ℝ ∞ f₁ s₁) (hf₂ : ContDiffOn ℝ ∞ f₂ s₂)
    (hFredholm₁ : ∀ x ∈ s₁, (fderiv ℝ f₁ x).IsFredholm)
    (hFredholm₂ : ∀ x ∈ s₂, (fderiv ℝ f₂ x).IsFredholm)
    {W : Set F} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ y ∈ W, y ∈ regularValuesWithin f₁ s₁ ∧ y ∈ regularValuesWithin f₂ s₂ :=
  exists_common_regularValueWithin_open
    (isMeagre_criticalValuesWithin hs₁ hf₁ hFredholm₁)
    (isMeagre_criticalValuesWithin hs₂ hf₂ hFredholm₂) hW hne

end IndexTheory.Index.FredholmCriticalValues

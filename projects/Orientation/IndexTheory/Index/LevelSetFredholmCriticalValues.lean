import IndexTheory.Index.SplitSubmersionLevelSet
import IndexTheory.Index.FredholmCriticalValues

/-!
# Common regular values on an actual split level set

The source is the actual level subset of an actual open Banach domain.
Bounded right inverses construct local level charts with varying actual
kernel models. Their proved tangent maps identify actual restricted
ambient derivatives with actual chart derivatives. Local Fredholm Sard and
a countable cover of the actual level set then give intrinsic critical-image
meagreness and common regular values. No global fixed-model manifold or
classification of infinite-dimensional kernels is required.
-/

noncomputable section
namespace IndexTheory.Index.LevelSetFredholmCriticalValues
open Set Topology Filter TopologicalSpace
open SplitSubmersionLevelSet
open scoped ContDiff

variable {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual ambient derivative restricted to the actual level tangent kernel. -/
def restrictedDerivative (f : E → F) (g : E → Z) (x : E) :
    (fderiv ℝ f x).ker →L[ℝ] Z :=
  (fderiv ℝ g x).comp (fderiv ℝ f x).ker.subtypeL

/-- Actual original-map critical values at points of the actual level subset. -/
def criticalValuesWithin (f : E → F) (g : E → Z) (s : Set E) (y : F) : Set Z :=
  g '' {x | x ∈ s ∧ f x = y ∧ ¬ Function.Surjective (restrictedDerivative f g x)}

/-- Regularity at every preimage on the same actual level subset. -/
def regularValuesWithin (f : E → F) (g : E → Z) (s : Set E) (y : F) : Set Z :=
  {z | ∀ x ∈ s, f x = y → g x = z → Function.Surjective (restrictedDerivative f g x)}

theorem regularValuesWithin_eq_compl (f : E → F) (g : E → Z) (s : Set E) (y : F) :
    regularValuesWithin f g s y = (criticalValuesWithin f g s y)ᶜ := by
  ext z
  constructor
  · intro h
    rintro ⟨x, ⟨hx, hxy, hc⟩, hxz⟩
    exact hc (h x hx hxy hxz)
  · intro h x hx hxy hxz
    by_contra hc
    exact h ⟨x, ⟨hx, hxy, hc⟩, hxz⟩

/-- Pointwise split-surjectivity and a Fredholm restricted derivative produce
an actual open source neighborhood with meagre ORIGINAL g critical values.
Only the derivative at the given center is required to be Fredholm here. -/
theorem exists_open_isMeagre_criticalValuesWithin [CompleteSpace E]
    {f : E → F} {g : E → Z} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    {a : E} (ha : a ∈ s) {y : F} (hay : f a = y)
    (R : F →L[ℝ] E) (hR : (fderiv ℝ f a).comp R = ContinuousLinearMap.id ℝ F)
    (hFredholm : (restrictedDerivative f g a).IsFredholm) :
    ∃ u : Set E, IsOpen u ∧ a ∈ u ∧ u ⊆ s ∧ IsMeagre (criticalValuesWithin f g u y) := by
  obtain ⟨e, he, hae, hes, hei⟩ := exists_smooth_coordinateChart hs hf ha R hR
  let P := kernelProjection (fderiv ℝ f a) R hR
  have hva : P a ∈ parameterDomain e y := by
    rw [← hay]
    exact basePoint_mem_parameterDomain e he hae
  have hpa : parametrization e y (P a) = a := parametrization_kernelProjection e he hae hay
  have hgp : ContDiffOn ℝ ∞ (g ∘ parametrization e y) (parameterDomain e y) :=
    hg.comp (contDiffOn_parametrization e hei y) (fun _ hv => hes (e.map_target hv))
  have hga : DifferentiableAt ℝ g (parametrization e y (P a)) := by
    rw [hpa]
    exact (hg.contDiffAt (hs.mem_nhds ha)).differentiableAt (by simp)
  have hgpFredholm : (fderiv ℝ (g ∘ parametrization e y) (P a)).IsFredholm := by
    apply (isFredholm_fderiv_restrictedMap_iff e he (hf.mono hes) hei y hva hga).mpr
    rw [hpa]
    exact hFredholm
  obtain ⟨t, hto, hat, htV, htm⟩ :=
    FredholmCriticalValues.exists_open_isMeagre_criticalValuesWithin
      (isOpen_parameterDomain e y) hgp hva hgpFredholm
  let u := e.source ∩ P ⁻¹' t
  refine ⟨u, e.open_source.inter (hto.preimage P.continuous), ⟨hae, hat⟩,
    fun _ hx => hes hx.1, ?_⟩
  apply htm.mono
  rintro z ⟨x, ⟨hx, hxy, hc⟩, rfl⟩
  have hv : P x ∈ parameterDomain e y := htV hx.2
  have hpx : parametrization e y (P x) = x := parametrization_kernelProjection e he hx.1 hxy
  have hgd : DifferentiableAt ℝ g (parametrization e y (P x)) := by
    rw [hpx]
    exact (hg.contDiffAt (hs.mem_nhds (hes hx.1))).differentiableAt (by simp)
  refine ⟨P x, ⟨hx.2, ?_⟩, congrArg g hpx⟩
  intro hsurj
  have h := (surjective_fderiv_restrictedMap_iff e he (hf.mono hes) hei y hv hgd).mp hsurj
  rw [hpx] at h
  exact hc h

/-- Actual level-set critical-image meagreness follows from its own Lindelöf
property. The local kernel Banach models can vary from point to point. -/
theorem isMeagre_criticalValuesWithin_of_isLindelof [CompleteSpace E]
    {f : E → F} {g : E → Z} {s : Set E} {y : F} (hs : IsOpen s)
    (hlevel : IsLindelof {x | x ∈ s ∧ f x = y})
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (hSplit : ∀ x ∈ s, f x = y →
      ∃ R : F →L[ℝ] E, (fderiv ℝ f x).comp R = ContinuousLinearMap.id ℝ F)
    (hFredholm : ∀ x ∈ s, f x = y → (restrictedDerivative f g x).IsFredholm) :
    IsMeagre (criticalValuesWithin f g s y) := by
  classical
  let L := {x | x ∈ s ∧ f x = y}
  have hlocal : ∀ x : L, ∃ u : Set E, IsOpen u ∧ (x : E) ∈ u ∧ u ⊆ s ∧
      IsMeagre (criticalValuesWithin f g u y) := by
    intro x
    obtain ⟨R, hR⟩ := hSplit x x.property.1 x.property.2
    exact exists_open_isMeagre_criticalValuesWithin hs hf hg x.property.1 x.property.2 R hR
      (hFredholm x x.property.1 x.property.2)
  choose u huo hxu hus hum using hlocal
  obtain ⟨c, hc, hcover⟩ := hlevel.elim_nhds_subcover'
    (fun x hx => u ⟨x, hx⟩) (fun x hx => (huo ⟨x, hx⟩).mem_nhds (hxu ⟨x, hx⟩))
  apply (isMeagre_biUnion hc (fun x _ => hum x)).mono
  rintro z ⟨x, ⟨hxs, hxy, hcrit⟩, rfl⟩
  obtain ⟨i, hic, hxui⟩ := mem_iUnion₂.mp (hcover ⟨hxs, hxy⟩)
  exact mem_iUnion₂.mpr ⟨i, hic, ⟨x, ⟨hxui, hxy, hcrit⟩, rfl⟩⟩

/-- A second-countable ambient Banach space supplies actual countability of
the level topology; no global manifold on that level is postulated. -/
theorem isMeagre_criticalValuesWithin [CompleteSpace E] [SecondCountableTopology E]
    {f : E → F} {g : E → Z} {s : Set E} {y : F} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (hSplit : ∀ x ∈ s, f x = y →
      ∃ R : F →L[ℝ] E, (fderiv ℝ f x).comp R = ContinuousLinearMap.id ℝ F)
    (hFredholm : ∀ x ∈ s, f x = y → (restrictedDerivative f g x).IsFredholm) :
    IsMeagre (criticalValuesWithin f g s y) :=
  isMeagre_criticalValuesWithin_of_isLindelof hs
    (HereditarilyLindelofSpace.isLindelof _) hf hg hSplit hFredholm

/-- The corresponding all-preimage regular-value set is residual. -/
theorem regularValuesWithin_mem_residual [CompleteSpace E] [SecondCountableTopology E]
    {f : E → F} {g : E → Z} {s : Set E} {y : F} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (hSplit : ∀ x ∈ s, f x = y →
      ∃ R : F →L[ℝ] E, (fderiv ℝ f x).comp R = ContinuousLinearMap.id ℝ F)
    (hFredholm : ∀ x ∈ s, f x = y → (restrictedDerivative f g x).IsFredholm) :
    regularValuesWithin f g s y ∈ residual Z := by
  rw [regularValuesWithin_eq_compl]
  exact isMeagre_criticalValuesWithin hs hf hg hSplit hFredholm

/-- Both maps use the SAME actual level set and SAME parameter target. -/
theorem common_regularValuesWithin_mem_residual
    [CompleteSpace E] [SecondCountableTopology E]
    {f : E → F} {g₁ g₂ : E → Z} {s : Set E} {y : F} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hg₁ : ContDiffOn ℝ ∞ g₁ s) (hg₂ : ContDiffOn ℝ ∞ g₂ s)
    (hSplit : ∀ x ∈ s, f x = y →
      ∃ R : F →L[ℝ] E, (fderiv ℝ f x).comp R = ContinuousLinearMap.id ℝ F)
    (hFredholm₁ : ∀ x ∈ s, f x = y → (restrictedDerivative f g₁ x).IsFredholm)
    (hFredholm₂ : ∀ x ∈ s, f x = y → (restrictedDerivative f g₂ x).IsFredholm) :
    regularValuesWithin f g₁ s y ∩ regularValuesWithin f g₂ s y ∈ residual Z :=
  inter_mem (regularValuesWithin_mem_residual hs hf hg₁ hSplit hFredholm₁)
    (regularValuesWithin_mem_residual hs hf hg₂ hSplit hFredholm₂)

/-- A single parameter in any nonempty open Baire-target set is regular for
both maps at every preimage in the same actual level subset. -/
theorem exists_common_regularValue_open
    [CompleteSpace E] [SecondCountableTopology E] [BaireSpace Z]
    {f : E → F} {g₁ g₂ : E → Z} {s : Set E} {y : F} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hg₁ : ContDiffOn ℝ ∞ g₁ s) (hg₂ : ContDiffOn ℝ ∞ g₂ s)
    (hSplit : ∀ x ∈ s, f x = y →
      ∃ R : F →L[ℝ] E, (fderiv ℝ f x).comp R = ContinuousLinearMap.id ℝ F)
    (hFredholm₁ : ∀ x ∈ s, f x = y → (restrictedDerivative f g₁ x).IsFredholm)
    (hFredholm₂ : ∀ x ∈ s, f x = y → (restrictedDerivative f g₂ x).IsFredholm)
    {W : Set Z} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ z ∈ W,
      (∀ x ∈ s, f x = y → g₁ x = z → Function.Surjective (restrictedDerivative f g₁ x)) ∧
      (∀ x ∈ s, f x = y → g₂ x = z → Function.Surjective (restrictedDerivative f g₂ x)) := by
  have hd := dense_of_mem_residual
    (common_regularValuesWithin_mem_residual hs hf hg₁ hg₂ hSplit hFredholm₁ hFredholm₂)
  obtain ⟨z, hzW, hz⟩ := hd.inter_open_nonempty W hW hne
  exact ⟨z, hzW, hz⟩

end IndexTheory.Index.LevelSetFredholmCriticalValues

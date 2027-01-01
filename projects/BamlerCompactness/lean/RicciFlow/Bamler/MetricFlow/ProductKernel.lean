/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.MeasureTheory.MetricVariance.ProdL2
import RicciFlow.Probability.Kernel.ParallelComp
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Product kernels of two metric flows (partial support for journal Proposition 3.39)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Definition 3.38 and Proposition 3.39 (p. 1157). The Cartesian product of two metric flows over
the same time set has slices `𝒳¹_t × 𝒳²_t` with the Euclidean distance
`d¹²_t² = d¹_t² + d²_t²` and conjugate heat kernels `ν¹_{x₁;s} ⊗ ν²_{x₂;s}`.

**Scope.** This file proves the parts of the construction that do not need the Gaussian
regularization law:
- the product slices carry exactly the Euclidean product distance (Mathlib's `WithLp 2`,
  not the default maximum metric);
- the product kernels are Markov and satisfy the identity and reproduction laws;
- products of conjugate heat flows reproduce under the product kernels;
- independent-pair variance is additive, which gives the kernel-level `(H₁ + H₂)`
  concentration bound.

Products of forward heat flows, the kernel-level content of (a), are in `ProductHeat.lean`.

**Not a metric flow in general.** The Gaussian regularization law of these Euclidean product
kernels, Definition 3.1(6) for `𝒳¹²`, fails in general:
`ProductCounterexample.exists_not_gaussianRegularizationLaw_productKernel` gives two actual metric
flows over `{0, 1}` whose Euclidean product kernels violate it. The ℓ¹ product `productL1` is a
metric flow (`ProductFlowL1`). See the project notes.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

universe u

noncomputable section

namespace Bamler.MetricFlow

variable {I : Set ℝ} (F G : MetricFlow.{u} I)

/-- The product slice with Bamler's Euclidean product distance. -/
abbrev ProductSlice (t : I) : Type u := WithLp 2 (F.Slice t × G.Slice t)

/-- The product distance is Euclidean: `d¹²_t² = d¹_t² + d²_t²`. -/
theorem dist_productSlice {t : I} (x y : ProductSlice F G t) :
    dist x y = (dist x.fst y.fst ^ (2 : ℝ) + dist x.snd y.snd ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  simpa using WithLp.prod_dist_eq_add (p := 2) (by norm_num) x y

/-- The squared extended product distance is the sum of the squared factor distances. -/
theorem edist_sq_productSlice {t : I} (x y : ProductSlice F G t) :
    edist x y ^ 2 = edist x.fst y.fst ^ 2 + edist x.snd y.snd ^ 2 :=
  WithLp.edist_sq_prod x y

/-- Transport a kernel on a product to the Euclidean product slices. -/
private def lpKernel {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y'] (κ : Kernel (X × Y) (X' × Y')) :
    Kernel (WithLp 2 (X × Y)) (WithLp 2 (X' × Y')) :=
  (κ.map (MeasurableEquiv.toLp 2 (X' × Y'))).comap (MeasurableEquiv.toLp 2 (X × Y)).symm
    (MeasurableEquiv.measurable _)

private theorem lpKernel_apply {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y'] (κ : Kernel (X × Y) (X' × Y'))
    (x : WithLp 2 (X × Y)) :
    lpKernel κ x = (κ ((MeasurableEquiv.toLp 2 (X × Y)).symm x)).map
      (MeasurableEquiv.toLp 2 (X' × Y')) := by
  rw [lpKernel, Kernel.comap_apply, Kernel.map_apply _ (MeasurableEquiv.measurable _)]

/-- The product conjugate heat kernels `ν¹_{x₁;s} ⊗ ν²_{x₂;s}` on the Euclidean product slices. -/
def productKernel (s t : I) (hst : s ≤ t) :
    Kernel (ProductSlice F G t) (ProductSlice F G s) :=
  lpKernel ((F.kernel s t hst) ∥ₖ (G.kernel s t hst))

/-- A product kernel row is the transported product of the factor rows. -/
theorem productKernel_apply {s t : I} (hst : s ≤ t) (x : ProductSlice F G t) :
    productKernel F G s t hst x =
      ((F.kernel s t hst x.fst).prod (G.kernel s t hst x.snd)).map
        (MeasurableEquiv.toLp 2 (F.Slice s × G.Slice s)) := by
  rw [productKernel, lpKernel_apply, Kernel.parallelComp_apply]
  rfl

instance productKernel_isMarkov (s t : I) (hst : s ≤ t) :
    IsMarkovKernel (productKernel F G s t hst) := by
  unfold productKernel lpKernel
  have := Kernel.IsMarkovKernel.map ((F.kernel s t hst) ∥ₖ (G.kernel s t hst))
    (MeasurableEquiv.measurable (MeasurableEquiv.toLp 2 (F.Slice s × G.Slice s)))
  exact Kernel.IsMarkovKernel.comap _ (MeasurableEquiv.measurable _)

/-- At equal times the product kernel is the identity. -/
theorem productKernel_refl (t : I) : productKernel F G t t le_rfl = Kernel.id := by
  ext1 x
  rw [productKernel_apply, F.kernel_refl, G.kernel_refl, Kernel.id_apply, Kernel.id_apply,
    Measure.dirac_prod_dirac, Measure.map_dirac' (MeasurableEquiv.measurable _), Kernel.id_apply]
  rfl

private theorem lpKernel_comp {X Y X' Y' X'' Y'' : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y'] [MeasurableSpace X'']
    [MeasurableSpace Y''] (η : Kernel (X' × Y') (X'' × Y'')) (κ : Kernel (X × Y) (X' × Y')) :
    lpKernel η ∘ₖ lpKernel κ = lpKernel (η ∘ₖ κ) := by
  ext x A hA
  rw [Kernel.comp_apply' _ _ _ hA, lpKernel_apply,
    lintegral_map (Kernel.measurable_coe _ hA) (MeasurableEquiv.measurable _), lpKernel_apply,
    Measure.map_apply (MeasurableEquiv.measurable _) hA,
    Kernel.comp_apply' _ _ _ ((MeasurableEquiv.measurable _) hA)]
  congr 1
  funext y
  rw [lpKernel_apply, Measure.map_apply (MeasurableEquiv.measurable _) hA,
    MeasurableEquiv.symm_apply_apply]

/-- The product kernels satisfy the reproduction formula. -/
theorem productKernel_comp (r s t : I) (hrs : r ≤ s) (hst : s ≤ t) :
    productKernel F G r s hrs ∘ₖ productKernel F G s t hst =
      productKernel F G r t (hrs.trans hst) := by
  unfold productKernel
  rw [lpKernel_comp, Kernel.parallelComp_comp_parallelComp, F.kernel_comp, G.kernel_comp]

private theorem map_comp_eq_lpKernel_comp {X Y X' Y' : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    (κ : Kernel (X × Y) (X' × Y')) (m : Measure (X × Y)) :
    (κ ∘ₘ m).map (MeasurableEquiv.toLp 2 (X' × Y')) =
      lpKernel κ ∘ₘ m.map (MeasurableEquiv.toLp 2 (X × Y)) := by
  ext A hA
  rw [Measure.map_apply (MeasurableEquiv.measurable _) hA,
    Measure.bind_apply ((MeasurableEquiv.measurable _) hA) (Kernel.aemeasurable _),
    Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hA) (MeasurableEquiv.measurable _)]
  congr 1
  funext x
  rw [lpKernel_apply, Measure.map_apply (MeasurableEquiv.measurable _) hA,
    MeasurableEquiv.symm_apply_apply]

/-- Products of conjugate heat flows reproduce under the product kernels: the kernel-level
content of journal Proposition 3.39(b). -/
theorem prod_reproduction (μ : F.ConjugateHeatFlow) (ν : G.ConjugateHeatFlow) (s t : I)
    (hst : s ≤ t) :
    (((μ.probability s : Measure (F.Slice s)).prod (ν.probability s : Measure (G.Slice s))).map
        (MeasurableEquiv.toLp 2 (F.Slice s × G.Slice s))) =
      productKernel F G s t hst ∘ₘ
        (((μ.probability t : Measure (F.Slice t)).prod
          (ν.probability t : Measure (G.Slice t))).map
          (MeasurableEquiv.toLp 2 (F.Slice t × G.Slice t))) := by
  rw [μ.reproduction s t hst, ν.reproduction s t hst, Measure.prod_comp_prod,
    map_comp_eq_lpKernel_comp]
  rfl

/-- The product kernels of an `H₁`-concentrated and an `H₂`-concentrated flow satisfy the
`(H₁ + H₂)`-concentration inequality on the Euclidean product slices: the kernel-level content of
journal Proposition 3.39(c). -/
theorem metricVariance_productKernel_le {H₁ H₂ : NNReal} (hF : F.IsHConcentrated H₁)
    (hG : G.IsHConcentrated H₂) {s t : I} (hst : s ≤ t) (x y : ProductSlice F G t) :
    metricVariance (productKernel F G s t hst x) (productKernel F G s t hst y) ≤
      edist x y ^ 2 + ENNReal.ofReal (((H₁ + H₂ : NNReal) : ℝ) * ((t : ℝ) - (s : ℝ))) := by
  have hts : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.mpr hst
  rw [productKernel_apply, productKernel_apply, metricVariance_prod_withLp,
    edist_sq_productSlice, NNReal.coe_add, add_mul,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  calc _ ≤ (edist x.fst y.fst ^ 2 + ENNReal.ofReal ((H₁ : ℝ) * ((t : ℝ) - s))) +
        (edist x.snd y.snd ^ 2 + ENNReal.ofReal ((H₂ : ℝ) * ((t : ℝ) - s))) :=
      add_le_add (hF s t hst x.fst y.fst) (hG s t hst x.snd y.snd)
    _ = _ := by ring

end Bamler.MetricFlow

end

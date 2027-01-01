/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ProductGaussianL1Mixture
import RicciFlow.Bamler.MetricFlow.ProductKernel
import RicciFlow.Bamler.MetricFlow.ForwardHeat

/-!
# The `ℓ¹` Cartesian product of metric flows

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Definition 3.38
and Proposition 3.39 (p. 1157), asserts that the Cartesian product with the Euclidean distance
`(d¹²)² = (d¹)² + (d²)²` is a metric flow. That is false in general
(`ProductGaussianCounterexample.lean`). This file proves the corrected statement for the `ℓ¹`
(sum) distance `d¹ + d²`.

**Slices and kernels.** `ProductSliceL1 F G t = WithLp 1 (F.Slice t × G.Slice t)` carries the
sum distance (`dist_productSliceL1`). The kernels `productKernelL1` are the products
`ν¹_{x₁;s} ⊗ ν²_{x₂;s}` of journal Definition 3.38, exactly as for `productKernel`, transported to
the `ℓ¹` slices. They are Markov, the identity at equal times, and reproduce.

**The Gaussian law** (`restrictedGaussianLaw_productKernelL1`). Let `f` be `T^{-1/2}`-Lipschitz
for `d¹ + d²`. Moving only the first coordinate:
1. integrate out the second variable;
2. by the mixture lemma (`lipschitzWith_gaussianQuantileReal_integral`),
   `h(y₁) = K(∫ Φ(f(y₁, y₂)) dν²_{x₂;s}(y₂))` is `T^{-1/2}`-Lipschitz;
3. by Fubini the evolution is `∫ Φ(h) dν¹_{x₁;s}`, so the first factor's law makes
   `x₁ ↦ K(∫ Φ(f) dν)` `(t - s + T)^{-1/2}`-Lipschitz.

The second coordinate is symmetric, and the triangle inequality through `(x₁', x₂)` gives the
law for `d¹ + d²`.

**The flow and Proposition 3.39(a),(b).**
* `productL1 F G` is the metric flow, built by `MetricFlow.ofRestrictedGaussianLaw`.
* `HeatFlow.productL1` gives (a): products `u_t v_t` of heat flows are heat flows on it.
* `ConjugateHeatFlow.productL1` gives (b): products `μ_t ⊗ ν_t` of conjugate heat flows are
  conjugate heat flows on it.

For (c) see `ProductFlowL1Concentration.lean`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

universe u

noncomputable section

namespace Bamler.MetricFlow

variable {I : Set ℝ} (F G : MetricFlow.{u} I)

/-! ### Slices and kernels -/

/-- The product slice with the `ℓ¹` distance `d¹ + d²`. -/
abbrev ProductSliceL1 (t : I) : Type u := WithLp 1 (F.Slice t × G.Slice t)

/-- The `ℓ¹` product distance is the sum of the factor distances. -/
theorem dist_productSliceL1 {t : I} (x y : ProductSliceL1 F G t) :
    dist x y = dist x.fst y.fst + dist x.snd y.snd := by
  simpa using WithLp.prod_dist_eq_add (p := 1) (by norm_num) x y

/-- Transport a kernel on a product to the `ℓ¹` product slices. -/
private def l1Kernel {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y'] (κ : Kernel (X × Y) (X' × Y')) :
    Kernel (WithLp 1 (X × Y)) (WithLp 1 (X' × Y')) :=
  (κ.map (MeasurableEquiv.toLp 1 (X' × Y'))).comap (MeasurableEquiv.toLp 1 (X × Y)).symm
    (MeasurableEquiv.measurable _)

private theorem l1Kernel_apply {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y'] (κ : Kernel (X × Y) (X' × Y'))
    (x : WithLp 1 (X × Y)) :
    l1Kernel κ x = (κ ((MeasurableEquiv.toLp 1 (X × Y)).symm x)).map
      (MeasurableEquiv.toLp 1 (X' × Y')) := by
  rw [l1Kernel, Kernel.comap_apply, Kernel.map_apply _ (MeasurableEquiv.measurable _)]

/-- The product kernels `ν¹_{x₁;s} ⊗ ν²_{x₂;s}` on the `ℓ¹` product slices. -/
def productKernelL1 (s t : I) (hst : s ≤ t) :
    Kernel (ProductSliceL1 F G t) (ProductSliceL1 F G s) :=
  l1Kernel ((F.kernel s t hst) ∥ₖ (G.kernel s t hst))

/-- An `ℓ¹` product kernel row is the transported product of the factor rows. -/
theorem productKernelL1_apply {s t : I} (hst : s ≤ t) (x : ProductSliceL1 F G t) :
    productKernelL1 F G s t hst x =
      ((F.kernel s t hst x.fst).prod (G.kernel s t hst x.snd)).map
        (MeasurableEquiv.toLp 1 (F.Slice s × G.Slice s)) := by
  rw [productKernelL1, l1Kernel_apply, Kernel.parallelComp_apply]
  rfl

/-- The `ℓ¹` product kernels are Markov. -/
instance productKernelL1_isMarkov (s t : I) (hst : s ≤ t) :
    IsMarkovKernel (productKernelL1 F G s t hst) := by
  unfold productKernelL1 l1Kernel
  have := Kernel.IsMarkovKernel.map ((F.kernel s t hst) ∥ₖ (G.kernel s t hst))
    (MeasurableEquiv.measurable (MeasurableEquiv.toLp 1 (F.Slice s × G.Slice s)))
  exact Kernel.IsMarkovKernel.comap _ (MeasurableEquiv.measurable _)

/-- At equal times the `ℓ¹` product kernel is the identity. -/
theorem productKernelL1_refl (t : I) : productKernelL1 F G t t le_rfl = Kernel.id := by
  ext1 x
  rw [productKernelL1_apply, F.kernel_refl, G.kernel_refl, Kernel.id_apply, Kernel.id_apply,
    Measure.dirac_prod_dirac, Measure.map_dirac' (MeasurableEquiv.measurable _), Kernel.id_apply]
  rfl

private theorem l1Kernel_comp {X Y X' Y' X'' Y'' : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y'] [MeasurableSpace X'']
    [MeasurableSpace Y''] (η : Kernel (X' × Y') (X'' × Y'')) (κ : Kernel (X × Y) (X' × Y')) :
    l1Kernel η ∘ₖ l1Kernel κ = l1Kernel (η ∘ₖ κ) := by
  ext x A hA
  rw [Kernel.comp_apply' _ _ _ hA, l1Kernel_apply,
    lintegral_map (Kernel.measurable_coe _ hA) (MeasurableEquiv.measurable _), l1Kernel_apply,
    Measure.map_apply (MeasurableEquiv.measurable _) hA,
    Kernel.comp_apply' _ _ _ ((MeasurableEquiv.measurable _) hA)]
  congr 1
  funext y
  rw [l1Kernel_apply, Measure.map_apply (MeasurableEquiv.measurable _) hA,
    MeasurableEquiv.symm_apply_apply]

/-- The `ℓ¹` product kernels satisfy the reproduction formula. -/
theorem productKernelL1_comp (r s t : I) (hrs : r ≤ s) (hst : s ≤ t) :
    productKernelL1 F G r s hrs ∘ₖ productKernelL1 F G s t hst =
      productKernelL1 F G r t (hrs.trans hst) := by
  unfold productKernelL1
  rw [l1Kernel_comp, Kernel.parallelComp_comp_parallelComp, F.kernel_comp, G.kernel_comp]

private theorem map_comp_eq_l1Kernel_comp {X Y X' Y' : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    (κ : Kernel (X × Y) (X' × Y')) (m : Measure (X × Y)) :
    (κ ∘ₘ m).map (MeasurableEquiv.toLp 1 (X' × Y')) =
      l1Kernel κ ∘ₘ m.map (MeasurableEquiv.toLp 1 (X × Y)) := by
  ext A hA
  rw [Measure.map_apply (MeasurableEquiv.measurable _) hA,
    Measure.bind_apply ((MeasurableEquiv.measurable _) hA) (Kernel.aemeasurable _),
    Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hA) (MeasurableEquiv.measurable _)]
  congr 1
  funext x
  rw [l1Kernel_apply, Measure.map_apply (MeasurableEquiv.measurable _) hA,
    MeasurableEquiv.symm_apply_apply]

variable {F G}

/-- Integrals against an `ℓ¹` product kernel row are integrals against the product measure. -/
theorem integral_productKernelL1 {s t : I} (hst : s ≤ t) (x : ProductSliceL1 F G t)
    (φ : ProductSliceL1 F G s → ℝ) :
    ∫ y, φ y ∂productKernelL1 F G s t hst x =
      ∫ q, φ (WithLp.toLp 1 q) ∂(F.kernel s t hst x.fst).prod (G.kernel s t hst x.snd) := by
  rw [productKernelL1_apply, integral_map_equiv]
  rfl

/-- Inserting a fixed second coordinate is an isometric embedding into the `ℓ¹` slice. -/
theorem lipschitzWith_toLp_left {s : I} (y₂ : G.Slice s) :
    LipschitzWith 1 fun y₁ : F.Slice s => (WithLp.toLp 1 (y₁, y₂) : ProductSliceL1 F G s) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_productSliceL1]
  simp

/-- Inserting a fixed first coordinate is an isometric embedding into the `ℓ¹` slice. -/
theorem lipschitzWith_toLp_right {s : I} (y₁ : F.Slice s) :
    LipschitzWith 1 fun y₂ : G.Slice s => (WithLp.toLp 1 (y₁, y₂) : ProductSliceL1 F G s) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_productSliceL1]
  simp

/-! ### The Gaussian law of the `ℓ¹` product -/

/-- Moving the first coordinate: for a fixed second time-`t` coordinate `x₂`, the evolution of
`Φ ∘ f` is `Φ ∘ g` for a `(t - s + T)^{-1/2}`-Lipschitz function `g` of the first coordinate. -/
theorem exists_gaussian_productKernelL1_left {s t : I} (hst : s < t) {T : NNReal} (hT : 0 < T)
    {f : ProductSliceL1 F G s → ℝ} (hf : LipschitzWith (NNReal.sqrt T)⁻¹ f) (x₂ : G.Slice t) :
    ∃ g : F.Slice t → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal ((t : ℝ) - (s : ℝ)) + T))⁻¹ g ∧
      ∀ x : ProductSliceL1 F G t, x.snd = x₂ →
        ∫ y, gaussianProfile (f y) ∂productKernelL1 F G s t hst.le x =
          gaussianProfile (g x.fst) := by
  have hfm : Measurable f := hf.continuous.measurable
  have hm (y₁ : F.Slice s) : Measurable fun y₂ : G.Slice s => f (WithLp.toLp 1 (y₁, y₂)) :=
    hfm.comp ((MeasurableEquiv.toLp 1 (F.Slice s × G.Slice s)).measurable.comp
      measurable_prodMk_left)
  have hL (y₂ : G.Slice s) : LipschitzWith (NNReal.sqrt T)⁻¹
      fun y₁ : F.Slice s => f (WithLp.toLp 1 (y₁, y₂)) := by
    have h := hf.comp (lipschitzWith_toLp_left (F := F) (G := G) y₂)
    rw [mul_one] at h
    exact h
  obtain ⟨g, hg, hgeq⟩ := F.restrictedGaussianLaw s t hst T hT _
    (lipschitzWith_gaussianQuantileReal_integral (G.kernel s t hst.le x₂)
      (f := fun y₁ y₂ => f (WithLp.toLp 1 (y₁, y₂))) hL hm)
  refine ⟨g, hg, fun x hx => ?_⟩
  have hint : Integrable (fun q : F.Slice s × G.Slice s => gaussianProfile (f (WithLp.toLp 1 q)))
      ((F.kernel s t hst.le x.fst).prod (G.kernel s t hst.le x.snd)) :=
    integrable_gaussianProfile_comp _
      (hfm.comp (MeasurableEquiv.toLp 1 (F.Slice s × G.Slice s)).measurable)
  rw [integral_productKernelL1, integral_prod _ hint, hx, ← hgeq x.fst]
  congr 1
  funext y₁
  exact (gaussianProfile_gaussianQuantileReal
    (integral_gaussianProfile_mem_Ioo (G.kernel s t hst.le x₂) (hm y₁))).symm

/-- Moving the second coordinate: for a fixed first time-`t` coordinate `x₁`, the evolution of
`Φ ∘ f` is `Φ ∘ g` for a `(t - s + T)^{-1/2}`-Lipschitz function `g` of the second coordinate. -/
theorem exists_gaussian_productKernelL1_right {s t : I} (hst : s < t) {T : NNReal} (hT : 0 < T)
    {f : ProductSliceL1 F G s → ℝ} (hf : LipschitzWith (NNReal.sqrt T)⁻¹ f) (x₁ : F.Slice t) :
    ∃ g : G.Slice t → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal ((t : ℝ) - (s : ℝ)) + T))⁻¹ g ∧
      ∀ x : ProductSliceL1 F G t, x.fst = x₁ →
        ∫ y, gaussianProfile (f y) ∂productKernelL1 F G s t hst.le x =
          gaussianProfile (g x.snd) := by
  have hfm : Measurable f := hf.continuous.measurable
  have hm (y₂ : G.Slice s) : Measurable fun y₁ : F.Slice s => f (WithLp.toLp 1 (y₁, y₂)) :=
    hfm.comp ((MeasurableEquiv.toLp 1 (F.Slice s × G.Slice s)).measurable.comp
      measurable_prodMk_right)
  have hL (y₁ : F.Slice s) : LipschitzWith (NNReal.sqrt T)⁻¹
      fun y₂ : G.Slice s => f (WithLp.toLp 1 (y₁, y₂)) := by
    have h := hf.comp (lipschitzWith_toLp_right (F := F) (G := G) y₁)
    rw [mul_one] at h
    exact h
  obtain ⟨g, hg, hgeq⟩ := G.restrictedGaussianLaw s t hst T hT _
    (lipschitzWith_gaussianQuantileReal_integral (F.kernel s t hst.le x₁)
      (f := fun y₂ y₁ => f (WithLp.toLp 1 (y₁, y₂))) hL hm)
  refine ⟨g, hg, fun x hx => ?_⟩
  have hint : Integrable (fun q : F.Slice s × G.Slice s => gaussianProfile (f (WithLp.toLp 1 q)))
      ((F.kernel s t hst.le x.fst).prod (G.kernel s t hst.le x.snd)) :=
    integrable_gaussianProfile_comp _
      (hfm.comp (MeasurableEquiv.toLp 1 (F.Slice s × G.Slice s)).measurable)
  rw [integral_productKernelL1, integral_prod_symm _ hint, hx, ← hgeq x.snd]
  congr 1
  funext y₂
  exact (gaussianProfile_gaussianQuantileReal
    (integral_gaussianProfile_mem_Ioo (F.kernel s t hst.le x₁) (hm y₂))).symm

variable (F G)

/-- **The `ℓ¹` product law.** The product kernels on the `ℓ¹` product slices satisfy the
restricted Gaussian law of journal Lemma 3.3: corrected journal Proposition 3.39, first
assertion, for the sum distance `d¹ + d²`. -/
theorem restrictedGaussianLaw_productKernelL1 : RestrictedGaussianLaw (productKernelL1 F G) := by
  intro s t hst T hT f hf
  have hU (x : ProductSliceL1 F G t) :
      (∫ y, gaussianProfile (f y) ∂productKernelL1 F G s t hst.le x) ∈ Ioo (0 : ℝ) 1 :=
    integral_gaussianProfile_mem_Ioo _ hf.continuous.measurable
  refine ⟨fun x => gaussianQuantileReal (∫ y, gaussianProfile (f y) ∂productKernelL1 F G s t
    hst.le x), ?_, fun x => (gaussianProfile_gaussianQuantileReal (hU x)).symm⟩
  apply LipschitzWith.of_dist_le_mul
  intro x x'
  obtain ⟨g₁, hg₁, he₁⟩ := exists_gaussian_productKernelL1_left hst hT hf x.snd
  obtain ⟨g₂, hg₂, he₂⟩ := exists_gaussian_productKernelL1_right hst hT hf x'.fst
  set z : ProductSliceL1 F G t := WithLp.toLp 1 (x'.fst, x.snd) with hz
  have h1 : gaussianQuantileReal (∫ y, gaussianProfile (f y) ∂productKernelL1 F G s t hst.le x) =
      g₁ x.fst := by
    rw [he₁ x rfl, gaussianQuantileReal_gaussianProfile]
  have h2 : gaussianQuantileReal (∫ y, gaussianProfile (f y) ∂productKernelL1 F G s t hst.le z) =
      g₁ x'.fst := by
    rw [he₁ z rfl, gaussianQuantileReal_gaussianProfile]
    rfl
  have h3 : gaussianQuantileReal (∫ y, gaussianProfile (f y) ∂productKernelL1 F G s t hst.le z) =
      g₂ x.snd := by
    rw [he₂ z rfl, gaussianQuantileReal_gaussianProfile]
    rfl
  have h4 : gaussianQuantileReal (∫ y, gaussianProfile (f y) ∂productKernelL1 F G s t hst.le x') =
      g₂ x'.snd := by
    rw [he₂ x' rfl, gaussianQuantileReal_gaussianProfile]
  calc dist (gaussianQuantileReal (∫ y, gaussianProfile (f y) ∂productKernelL1 F G s t hst.le x))
        (gaussianQuantileReal (∫ y, gaussianProfile (f y) ∂productKernelL1 F G s t hst.le x'))
      ≤ dist (gaussianQuantileReal (∫ y, gaussianProfile (f y) ∂productKernelL1 F G s t
          hst.le x))
          (gaussianQuantileReal (∫ y, gaussianProfile (f y) ∂productKernelL1 F G s t hst.le z)) +
        dist (gaussianQuantileReal (∫ y, gaussianProfile (f y) ∂productKernelL1 F G s t
          hst.le z))
          (gaussianQuantileReal (∫ y, gaussianProfile (f y) ∂productKernelL1 F G s t
            hst.le x')) := dist_triangle _ _ _
    _ = dist (g₁ x.fst) (g₁ x'.fst) + dist (g₂ x.snd) (g₂ x'.snd) := by
        congr 1
        · rw [h1, h2]
        · rw [h3, h4]
    _ ≤ _ * dist x.fst x'.fst + _ * dist x.snd x'.snd :=
        add_le_add (hg₁.dist_le_mul _ _) (hg₂.dist_le_mul _ _)
    _ = _ := by rw [dist_productSliceL1]; ring

/-! ### The `ℓ¹` product flow and journal Proposition 3.39(a),(b) -/

/-- **The `ℓ¹` Cartesian product of two metric flows**: slices `𝒳¹_t × 𝒳²_t` with the sum
distance and kernels `ν¹_{x₁;s} ⊗ ν²_{x₂;s}`. -/
def productL1 : MetricFlow.{u} I :=
  MetricFlow.ofRestrictedGaussianLaw (ProductSliceL1 F G) (productKernelL1 F G)
    (productKernelL1_refl F G) (productKernelL1_comp F G)
    (restrictedGaussianLaw_productKernelL1 F G)

/-- The slices of the `ℓ¹` product flow are the `ℓ¹` product slices. -/
theorem productL1_slice (t : I) : (productL1 F G).Slice t = ProductSliceL1 F G t := rfl

/-- The kernels of the `ℓ¹` product flow are the `ℓ¹` product kernels. -/
theorem productL1_kernel (s t : I) (hst : s ≤ t) :
    (productL1 F G).kernel s t hst = productKernelL1 F G s t hst := rfl

variable {F G}

/-- **Journal Proposition 3.39(a) for the `ℓ¹` product.** If `(u_t)` and `(v_t)` are heat flows
on `𝒳¹` and `𝒳²`, then `(u_t v_t)` is a heat flow on the `ℓ¹` product. -/
def HeatFlow.productL1 (u : F.HeatFlow) (v : G.HeatFlow) : (productL1 F G).HeatFlow where
  value t := fun x : ProductSliceL1 F G t => u.value t x.fst * v.value t x.snd
  integrable s t hst := by
    change ∀ x : ProductSliceL1 F G t, Integrable
      (fun y : ProductSliceL1 F G s => u.value s y.fst * v.value s y.snd)
      (productKernelL1 F G s t hst x)
    intro x
    rw [productKernelL1_apply, integrable_map_equiv]
    exact (u.integrable s t hst x.fst).mul_prod (v.integrable s t hst x.snd)
  reproduction s t hst := by
    change ∀ x : ProductSliceL1 F G t, u.value t x.fst * v.value t x.snd =
      ∫ y : ProductSliceL1 F G s, u.value s y.fst * v.value s y.snd ∂productKernelL1 F G s t hst x
    intro x
    rw [productKernelL1_apply, integral_map_equiv]
    change _ = ∫ p : F.Slice s × G.Slice s, u.value s p.1 * v.value s p.2 ∂_
    rw [integral_prod_mul, ← u.reproduction, ← v.reproduction]

/-- The values of the product heat flow. -/
theorem HeatFlow.productL1_value (u : F.HeatFlow) (v : G.HeatFlow) (t : I)
    (x : ProductSliceL1 F G t) :
    (u.productL1 v).value t x = u.value t x.fst * v.value t x.snd := rfl

/-- The product of two probability measures, as a probability measure on the `ℓ¹` product. -/
def productProbabilityL1 {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) : ProbabilityMeasure (WithLp 1 (X × Y)) :=
  ⟨((μ : Measure X).prod (ν : Measure Y)).map (MeasurableEquiv.toLp 1 (X × Y)), inferInstance⟩

/-- **Journal Proposition 3.39(b) for the `ℓ¹` product.** If `(μ_t)` and `(ν_t)` are conjugate
heat flows on `𝒳¹` and `𝒳²`, then `(μ_t ⊗ ν_t)` is a conjugate heat flow on the `ℓ¹` product. -/
def ConjugateHeatFlow.productL1 (μ : F.ConjugateHeatFlow) (ν : G.ConjugateHeatFlow) :
    (productL1 F G).ConjugateHeatFlow where
  probability t := productProbabilityL1 (μ.probability t) (ν.probability t)
  reproduction s t hst := by
    change ((μ.probability s : Measure (F.Slice s)).prod
        (ν.probability s : Measure (G.Slice s))).map
        (MeasurableEquiv.toLp 1 (F.Slice s × G.Slice s)) =
      productKernelL1 F G s t hst ∘ₘ
        ((μ.probability t : Measure (F.Slice t)).prod
          (ν.probability t : Measure (G.Slice t))).map
          (MeasurableEquiv.toLp 1 (F.Slice t × G.Slice t))
    rw [μ.reproduction s t hst, ν.reproduction s t hst, Measure.prod_comp_prod,
      map_comp_eq_l1Kernel_comp]
    rfl

/-- The time slices of the product conjugate heat flow. -/
theorem ConjugateHeatFlow.productL1_probability (μ : F.ConjugateHeatFlow)
    (ν : G.ConjugateHeatFlow) (t : I) :
    ((μ.productL1 ν).probability t : Measure ((MetricFlow.productL1 F G).Slice t)) =
      ((μ.probability t : Measure (F.Slice t)).prod (ν.probability t : Measure (G.Slice t))).map
        (MeasurableEquiv.toLp 1 (F.Slice t × G.Slice t)) := rfl

end Bamler.MetricFlow

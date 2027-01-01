import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.Restriction

/-! Sobolev regularity of a finite sum of weak derivatives of locally weighted scalar fields. -/
noncomputable section

open Set TopologicalSpace MeasureTheory TauCeti Filter
open scoped Distributions ContDiff Topology

namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {V Ω : Opens E}

/-- A square-integrable scalar is determined by its integrals against all compact smooth
tests on the open set. -/
private theorem eq_of_test_pairings {f g : Lp ℝ 2 (μ.restrict V)}
    (h : ∀ φ : 𝓓(V, ℝ), (∫ y in (V : Set E), φ y * f y ∂μ) =
      ∫ y in (V : Set E), φ y * g y ∂μ) : f = g := by
  have hloc (z : Lp ℝ 2 (μ.restrict V)) : LocallyIntegrableOn (z : E → ℝ) V μ :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp z).locallyIntegrable (by norm_num))
  have hzero := V.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hloc f).sub (hloc g))
  apply Lp.ext
  rw [Filter.EventuallyEq, ae_restrict_iff' V.isOpen.measurableSet]
  apply (hzero ?_).mono
  · intro y hy hyV
    exact sub_eq_zero.mp (hy hyV)
  · intro ψ hψ hψc hψs
    let φ : 𝓓(V, ℝ) := ⟨ψ, hψ, hψc, hψs⟩
    have hi (z : Lp ℝ 2 (μ.restrict V)) : Integrable (fun y => ψ y * z y) μ :=
      integrable_smul_of_locallyIntegrableOn (hloc z) φ
    have he : (∫ y, ψ y * f y ∂μ) = ∫ y, ψ y * g y ∂μ :=
      (setIntegral_smul_eq_integral_smul (μ := μ) (w := f) φ).symm.trans
        ((h φ).trans (setIntegral_smul_eq_integral_smul (μ := μ) (w := g) φ))
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub (hi f) (hi g), he, sub_self]

/-- If each scalar field belongs to H^(m+1) on V, the distributional sum of the directional
derivatives of its product with a smooth local weight is the value of an H^m function on V.
The given L² representative Z is identified by its test integrals. -/
theorem exists_Wkp_value_eq_weighted_divergence {ι : Type*} [Fintype ι]
    (m : ℕ) (hV : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ Ω)
    {J : E → ℝ} (hJ : ContDiffOn ℝ ∞ J Ω) (v : ι → E) (t : ι → E → ℝ)
    (ht : ∀ j, ∃ u : Wkp μ V 2 (m + 1), Wkp.value (m + 1) u =ᵐ[μ.restrict V] t j)
    (Z : Lp ℝ 2 (μ.restrict V))
    (hZ : ∀ φ : 𝓓(V, ℝ), (∑ j, ∫ y in (V : Set E),
      J y * lineDeriv ℝ (φ : E → ℝ) y (v j) * t j y ∂μ) =
        -(∫ y in (V : Set E), φ y * Z y ∂μ)) :
    ∃ z : Wkp μ V 2 m, Wkp.value m z = Z := by
  classical
  choose u hu using ht
  choose w hw using fun j => Wkp.exists_value_ae_eq_mul_of_contDiffOn Ω.isOpen hV hVΩ
    (m + 1) hJ (u j)
  choose d hd using fun j => Wkp.exists_hasWeakLineDerivOn_value m (w j) (v j)
  have hweak (j : ι) : HasWeakLineDerivOn μ V (fun y => J y * t j y)
      (Wkp.value m (d j)) (v j) := by
    apply (hd j).congr_ae
    filter_upwards [hw j, hu j] with y hy hz
    rw [hy, hz]
  refine ⟨∑ j, d j, eq_of_test_pairings (fun φ => ?_)⟩
  have hparts (j : ι) :
      (∫ y in (V : Set E), J y * lineDeriv ℝ (φ : E → ℝ) y (v j) * t j y ∂μ) =
        -(∫ y in (V : Set E), φ y * Wkp.value m (d j) y ∂μ) := by
    calc
      _ = ∫ y in (V : Set E), lineDeriv ℝ (φ : E → ℝ) y (v j) * (J y * t j y) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
      _ = ∫ y, lineDeriv ℝ (φ : E → ℝ) y (v j) * (J y * t j y) ∂μ :=
        setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (v j)
      _ = -(∫ y, φ y * Wkp.value m (d j) y ∂μ) :=
        (hweak j).integral_lineDeriv_smul_eq_neg_integral_smul φ
      _ = _ := congrArg Neg.neg
        (setIntegral_smul_eq_integral_smul (μ := μ) (w := Wkp.value m (d j)) φ).symm
  have hsum := hZ φ
  rw [Finset.sum_congr rfl (fun j _ => hparts j), Finset.sum_neg_distrib] at hsum
  calc
    _ = ∫ y in (V : Set E), ∑ j, φ y * Wkp.value m (d j) y ∂μ := by
      apply integral_congr_ae
      filter_upwards [Wkp.value_finsetSum_ae m Finset.univ d] with y hy
      rw [hy, Finset.mul_sum]
    _ = ∑ j, ∫ y in (V : Set E), φ y * Wkp.value m (d j) y ∂μ :=
      integral_finsetSum _ fun j _ =>
        (integrable_smul_of_locallyIntegrableOn (hweak j).locallyIntegrableOn_deriv φ).integrableOn
    _ = _ := neg_injective hsum

end Smoothability

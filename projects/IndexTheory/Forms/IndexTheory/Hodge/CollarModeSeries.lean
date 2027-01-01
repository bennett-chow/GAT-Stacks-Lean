import IndexTheory.Geometry.CylindricalEndModes
import IndexTheory.Geometry.CollarPull
import IndexTheory.Geometry.ModeSeriesEigen3
import IndexTheory.Hodge.CylindricalEndPairing

/-!
# Collar modes: local mode equations and mode-series solutions of the signature operator

Tools for the link between the heat-kernel APS index on `K` and `apsIndexEnd` on the elongation.
* Local mode equations on product collars (`hasDerivAt_evenCoef_of_slices`, `…_oddCoef_…`) and
  their integration on intervals (`eq_mul_exp_of_hasDerivAt`).
* Along an isometric neck `c` (cut-off collar pullback, OSO's `CollarPull`): `Ω⁻` membership,
  commutation with `D`, and the mode equation `a_i' = σ λ_i a_i` for `Dφ = 0` on `c(Y × J)`
  (`Collar.hasDerivAt_neckCoef`, `σ = -1` on `Ω⁻`, `+1` on `Ω⁺`).
* On a cylindrical end, for both signs: `CylindricalEnd.exists_plus_model`,
  `CylindricalEnd.hasDerivAt_endCoef`, `CylindricalEnd.endCoef_eq_exp`.
* Mode series: `Collar.eoTuple` (independent even and odd coefficients), the `Ω⁻` tuple
  `minusOfTuple`, coefficient identification (`eoTuple_evenCoef`, `eoTuple_oddCoef`), and
  `eoPlus_dirac_eq_zero` / `eoMinus_dirac_eq_zero` (`D = 0` where `a' = ±λ a`), via pointwise
  vanishing of `Ω^±` collar forms with zero normal slices.
* Coefficient decay: `summable_evenCoef_mul_pow` (`Σ |⟨ξᵢ, x⟩| (1 + |λᵢ|)ᴹ < ∞` for smooth `x`),
  `coeffRapid_cutoff_exp` (rapid coefficients `cᵢ β(u) e^{κᵢ(u - u₀)}`).
-/

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

section LocalModes

open Collar SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

private theorem lm_inner_basis_B (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (i : evenSigIdx h oY)
    (v : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) :
    inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (evenSignatureOperator3 h oY v)) =
      evenSigEigenvalue h oY i * inner ℝ (evenSigBasis h oY i) (evenFormToL2 h v) := by
  have hspec := evenSigEigenvalue_spec h oY
  have hsym : inner ℝ (evenFormToL2 h (evenSignatureOperator3 h oY (evenSigForm h oY i)))
      (evenFormToL2 h v) = inner ℝ (evenFormToL2 h (evenSigForm h oY i))
        (evenFormToL2 h (evenSignatureOperator3 h oY v)) := by
    rw [inner_evenFormToL2, inner_evenFormToL2]
    exact evenSignatureOperator3_symmetric h oY _ v
  rw [← hspec.1 i, ← hsym, hspec.2.1 i, map_smul]
  exact real_inner_smul_left (evenFormToL2 h (evenSigForm h oY i)) (evenFormToL2 h v) _

private theorem lm_star_iso (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2)
    (X : DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3) :
    metricFormL2Inner h ξ.1 ((evenOddStar h oY).symm X).1 +
        metricFormL2Inner h ξ.2 ((evenOddStar h oY).symm X).2 =
      metricFormL2Inner h (evenOddStar h oY ξ).1 X.1 +
        metricFormL2Inner h (evenOddStar h oY ξ).2 X.2 := by
  obtain ⟨β, γ⟩ := X
  obtain ⟨a, c⟩ := ξ
  rw [evenOddStar_symm_apply, evenOddStar_apply]
  simp only
  have h1 : metricFormL2Inner h a (metricHodgeStar3Three h oY γ) =
      metricFormL2Inner h (metricHodgeStar3Zero h oY a) γ := by
    conv_rhs => rw [← metricHodgeStar3Zero_three h oY γ]
    simp only [metricFormL2Inner, metricExteriorInnerAt_metricHodgeStar3Zero]
  have h2 : metricFormL2Inner h c (metricHodgeStar3One h oY β) =
      metricFormL2Inner h (metricHodgeStar3Two h oY c) β := by
    conv_rhs => rw [← metricHodgeStar3Two_one h oY β]
    rw [metricFormL2Inner_metricHodgeStar3Two]
  rw [h1, h2, add_comm]

private theorem lm_odd_coeff (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (i : evenSigIdx h oY)
    (X : DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3) :
    inner ℝ (evenSigBasis h oY i) (evenFormToL2 h ((evenOddStar h oY).symm X)) =
      metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY i)).1 X.1 +
        metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY i)).2 X.2 := by
  rw [← (evenSigEigenvalue_spec h oY).1 i, inner_evenFormToL2, lm_star_iso]

private theorem lm_odd_B (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (i : evenSigIdx h oY)
    (X : DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3) :
    inner ℝ (evenSigBasis h oY i)
        (evenFormToL2 h ((evenOddStar h oY).symm (oddSignatureOperator3 h oY X))) =
      evenSigEigenvalue h oY i *
        inner ℝ (evenSigBasis h oY i) (evenFormToL2 h ((evenOddStar h oY).symm X)) := by
  have hS : (evenOddStar h oY).symm (oddSignatureOperator3 h oY X) =
      evenSignatureOperator3 h oY ((evenOddStar h oY).symm X) := by
    have := oddSignatureOperator3_evenOddStar h oY ((evenOddStar h oY).symm X)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [this, LinearEquiv.symm_apply_apply]
  rw [hS, lm_inner_basis_B]

private theorem lm_neg (h : SmoothRiemannianMetric (𝓡 3) Y) {k : ℕ}
    (a b : DifferentialForm (𝓡 3) Y k) :
    metricFormL2Inner h a (-b) = -metricFormL2Inner h a b := by
  rw [show -b = (-1 : ℝ) • b from (neg_one_smul ℝ b).symm, metricFormL2Inner_smul_right]
  ring

/-- **Local mode equation, even part.** If on an open set `J` of times the even slices of
`(w₀, w₂)` have derivative `σ B_ev` of themselves, then each mode coefficient
`a_i(t) = ⟨ξ_i, (w₀, w₂)|_t⟩` satisfies `a_i' = σ λ_i a_i` on `J`. -/
theorem hasDerivAt_evenCoef_of_slices (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    (w₀ w₀' : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0)
    (w₂ w₂' : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2) {J : Set ℝ} (hJ : IsOpen J)
    (hd0 : ∀ s ∈ J, ∀ y : Y, HasDerivAt
      (fun r => (slice r w₀ y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ))
      (slice s w₀' y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ) s)
    (hd2 : ∀ s ∈ J, ∀ y : Y, HasDerivAt
      (fun r => (slice r w₂ y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ))
      (slice s w₂' y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) s)
    (σ : ℝ) (hB : ∀ s ∈ J, (slice s w₀', slice s w₂') =
      σ • evenSignatureOperator3 h oY (slice s w₀, slice s w₂))
    (i : evenSigIdx h oY) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun r => inner ℝ (evenSigBasis h oY i)
      (evenFormToL2 h (slice r w₀, slice r w₂)))
      (σ * evenSigEigenvalue h oY i *
        inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (slice t w₀, slice t w₂))) t := by
  have hbasis : evenSigBasis h oY i = evenFormToL2 h (evenSigForm h oY i) :=
    ((evenSigEigenvalue_spec h oY).1 i).symm
  have hpair : ∀ x : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2,
      inner ℝ (evenSigBasis h oY i) (evenFormToL2 h x) =
        metricFormL2Inner h (evenSigForm h oY i).1 x.1 +
          metricFormL2Inner h (evenSigForm h oY i).2 x.2 := by
    intro x
    rw [hbasis, inner_evenFormToL2]
  have hfun : (fun r => inner ℝ (evenSigBasis h oY i)
      (evenFormToL2 h (slice r w₀, slice r w₂))) = fun r =>
        metricFormL2Inner h (evenSigForm h oY i).1 (slice r w₀) +
          metricFormL2Inner h (evenSigForm h oY i).2 (slice r w₂) := by
    funext r
    exact hpair _
  have e0 := hasDerivAt_metricFormL2Inner_slice h (evenSigForm h oY i).1 w₀ w₀' hJ hd0 ht
  have e2 := hasDerivAt_metricFormL2Inner_slice h (evenSigForm h oY i).2 w₂ w₂' hJ hd2 ht
  rw [hfun]
  refine (e0.add e2).congr_deriv ?_
  have hBt := hB t ht
  have e1 : slice t w₀' = (σ • evenSignatureOperator3 h oY (slice t w₀, slice t w₂)).1 :=
    congrArg Prod.fst hBt
  have e3 : slice t w₂' = (σ • evenSignatureOperator3 h oY (slice t w₀, slice t w₂)).2 :=
    congrArg Prod.snd hBt
  rw [e1, e3, Prod.smul_fst, Prod.smul_snd, metricFormL2Inner_smul_right,
    metricFormL2Inner_smul_right]
  have key := lm_inner_basis_B h oY i (slice t w₀, slice t w₂)
  rw [hpair, hpair] at key
  rw [hpair]
  linear_combination σ * key

/-- **Local mode equation, odd part.** If on `J` the odd slices `X = (w₁, -w₃)|_t` have derivative
`σ B_odd X`, then the coefficients `⟨ξ_i, S⁻¹X⟩` satisfy `a_i' = σ λ_i a_i` on `J`. -/
theorem hasDerivAt_oddCoef_of_slices (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    (w₁ w₁' : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1)
    (w₃ w₃' : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3) {J : Set ℝ} (hJ : IsOpen J)
    (hd1 : ∀ s ∈ J, ∀ y : Y, HasDerivAt
      (fun r => (slice r w₁ y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ))
      (slice s w₁' y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ) s)
    (hd3 : ∀ s ∈ J, ∀ y : Y, HasDerivAt
      (fun r => (slice r w₃ y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ))
      (slice s w₃' y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ) s)
    (σ : ℝ) (hB : ∀ s ∈ J, (slice s w₁', -slice s w₃') =
      σ • oddSignatureOperator3 h oY (slice s w₁, -slice s w₃))
    (i : evenSigIdx h oY) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun r => inner ℝ (evenSigBasis h oY i)
      (evenFormToL2 h ((evenOddStar h oY).symm (slice r w₁, -slice r w₃))))
      (σ * evenSigEigenvalue h oY i * inner ℝ (evenSigBasis h oY i)
        (evenFormToL2 h ((evenOddStar h oY).symm (slice t w₁, -slice t w₃)))) t := by
  have hfun : (fun r => inner ℝ (evenSigBasis h oY i)
      (evenFormToL2 h ((evenOddStar h oY).symm (slice r w₁, -slice r w₃)))) = fun r =>
        metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY i)).1 (slice r w₁) -
          metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY i)).2 (slice r w₃) := by
    funext r
    rw [lm_odd_coeff]
    show _ + metricFormL2Inner h _ (-slice r w₃) = _
    rw [lm_neg]
    ring
  have e1 := hasDerivAt_metricFormL2Inner_slice h (evenOddStar h oY (evenSigForm h oY i)).1 w₁ w₁'
    hJ hd1 ht
  have e3 := hasDerivAt_metricFormL2Inner_slice h (evenOddStar h oY (evenSigForm h oY i)).2 w₃ w₃'
    hJ hd3 ht
  rw [hfun]
  refine (e1.sub e3).congr_deriv ?_
  have hBt := hB t ht
  have f1 : slice t w₁' = (σ • oddSignatureOperator3 h oY (slice t w₁, -slice t w₃)).1 :=
    congrArg Prod.fst hBt
  have f3 : slice t w₃' = -(σ • oddSignatureOperator3 h oY (slice t w₁, -slice t w₃)).2 := by
    rw [← congrArg Prod.snd hBt, neg_neg]
  rw [f1, f3, Prod.smul_fst, Prod.smul_snd, lm_neg, metricFormL2Inner_smul_right,
    metricFormL2Inner_smul_right]
  have key := lm_odd_B h oY i (slice t w₁, -slice t w₃)
  rw [lm_odd_coeff, lm_odd_coeff] at key
  have e4 := lm_odd_coeff h oY i (slice t w₁, -slice t w₃)
  rw [e4]
  linear_combination σ * key

/-- **Integration of the mode equation on an interval**: `a' = κ a` on a preconnected open `J`
gives `a(t) = a(s) e^{κ (t - s)}`. -/
theorem eq_mul_exp_of_hasDerivAt {a : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : IsPreconnected J)
    {κ : ℝ} (hd : ∀ t ∈ J, HasDerivAt a (κ * a t) t) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    a t = a s * Real.exp (κ * (t - s)) := by
  have hb : ∀ r ∈ J, HasDerivAt (fun r => a r * Real.exp (-κ * r)) 0 r := by
    intro r hr
    have h1 := (hd r hr).mul (((hasDerivAt_id r).const_mul (-κ)).exp)
    refine h1.congr_deriv ?_
    simp only [id, mul_one]
    ring
  have hc := hJ.is_const_of_deriv_eq_zero hJc
    (fun r hr => (hb r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hb r hr).deriv) ht hs
  have hc' : a t * Real.exp (-κ * t) = a s * Real.exp (-κ * s) := hc
  have e1 : a t = a t * Real.exp (-κ * t) * Real.exp (κ * t) := by
    rw [mul_assoc, ← Real.exp_add, show -κ * t + κ * t = 0 by ring, Real.exp_zero, mul_one]
  rw [e1, hc', mul_assoc, ← Real.exp_add]
  congr 2
  ring

end LocalModes

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

section PlusSliceEquations

open Collar

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

/-- **The collar equation for `Ω⁺` with `Dφ = 0` near a slice**: the `t`-derivative of the even
slices is `+B_ev` of them. -/
theorem plus_slices_deriv_eq (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    {φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hmem : φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus) (s : ℝ)
    (hz : ∀ y : Y,
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.1 (y, s) = 0 ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.2.2.1 (y, s)
        = 0) :
    (slice s (normal (DifferentialForm.exteriorDerivative φ.1)),
      slice s (normal (DifferentialForm.exteriorDerivative φ.2.2.1) +
        DifferentialForm.exteriorDerivative (normal φ.2.2.1))) =
      evenSignatureOperator3 h oY (slice s φ.1, slice s φ.2.2.1) := by
  refine Prod.ext ?_ ?_
  · ext y u
    have hu : u = ![] := funext fun i => Fin.elim0 i
    rw [hu]
    have h1 := collar_dirac_zero h oY hmem y s
    rw [slice_normal_apply_eq_zero (hz y).1] at h1
    have h3 := (hasDerivAt_slice_zero φ.1 y s).unique h1
    rw [h3]
    simp
  · ext y u
    have h1 := collar_dirac_two h oY hmem y s u
    rw [slice_normal_apply_eq_zero (hz y).2] at h1
    have h2 : HasDerivAt (fun r => slice r φ.2.2.1 y u)
        (slice s (normal (DifferentialForm.exteriorDerivative φ.2.2.1) +
          DifferentialForm.exteriorDerivative (normal φ.2.2.1)) y u) s := by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply φ.2.2.1 y s u
    have h3 := h2.unique h1
    show slice s (normal (DifferentialForm.exteriorDerivative φ.2.2.1) +
      DifferentialForm.exteriorDerivative (normal φ.2.2.1)) y u = _
    rw [h3]
    simp

/-- **The odd collar equation for `Ω⁺` with `Dφ = 0` near a slice**: `+B_odd`. -/
theorem plus_oddSlices_deriv_eq (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    {φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hmem : φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus) (s : ℝ)
    (hz : ∀ y : Y,
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.2.1 (y, s) = 0 ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.2.2.2 (y, s)
        = 0) :
    (slice s (normal (DifferentialForm.exteriorDerivative φ.2.1) +
        DifferentialForm.exteriorDerivative (normal φ.2.1)),
      -slice s (normal (DifferentialForm.exteriorDerivative φ.2.2.2.1) +
        DifferentialForm.exteriorDerivative (normal φ.2.2.2.1))) =
      oddSignatureOperator3 h oY (slice s φ.2.1, -slice s φ.2.2.2.1) := by
  refine Prod.ext ?_ ?_
  · ext y u
    have h1 := collar_dirac_one h oY hmem y s u
    rw [slice_normal_apply_eq_zero (hz y).1] at h1
    have h2 : HasDerivAt (fun r => slice r φ.2.1 y u)
        (slice s (normal (DifferentialForm.exteriorDerivative φ.2.1) +
          DifferentialForm.exteriorDerivative (normal φ.2.1)) y u) s := by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply φ.2.1 y s u
    have h3 := h2.unique h1
    show slice s (normal (DifferentialForm.exteriorDerivative φ.2.1) +
      DifferentialForm.exteriorDerivative (normal φ.2.1)) y u = _
    rw [h3]
    simp
  · ext y u
    have h1 := collar_dirac_three h oY hmem y s u
    rw [slice_normal_eq_zero (fun y => (hz y).2), neg_zero] at h1
    have h2 : HasDerivAt (fun r => (-slice r φ.2.2.2.1) y u)
        ((-slice s (normal (DifferentialForm.exteriorDerivative φ.2.2.2.1) +
          DifferentialForm.exteriorDerivative (normal φ.2.2.2.1))) y u) s := by
      have h4 : HasDerivAt (fun r => slice r φ.2.2.2.1 y u)
          (slice s (normal (DifferentialForm.exteriorDerivative φ.2.2.2.1) +
            DifferentialForm.exteriorDerivative (normal φ.2.2.2.1)) y u) s := by
        rw [slice_add, slice_exteriorDerivative]
        exact hasDerivAt_slice_apply φ.2.2.2.1 y s u
      have h5 := h4.neg
      convert h5 using 1
      · funext r
        rw [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          Pi.neg_apply]
        ring
      · rw [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        ring
    have h3 := h2.unique h1
    show (-slice s (normal (DifferentialForm.exteriorDerivative φ.2.2.2.1) +
      DifferentialForm.exteriorDerivative (normal φ.2.2.2.1))) y u = _
    rw [h3]
    simp

end PlusSliceEquations

namespace Collar

section NeckPullDirac

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

omit [T2Space Y] [FiniteDimensional ℝ EM] in
theorem collarPull_apply_eq_zero_of {k : ℕ} (β : DifferentialForm 𝓘(ℝ, EM) M k) {p : Y × ℝ}
    (hβ : β (c p) = 0) : collarPull c χ hχ β p = 0 := by
  by_cases hp : p ∈ c.source
  · rw [collarPull_apply_of_mem c χ hχ β hp, hβ]
    ext v
    simp
  · have h0 : χ p = 0 := by
      by_contra hne
      exact hp (hχ (subset_tsupport _ hne))
    exact collarPull_apply_of_eq_zero c χ hχ β h0

omit [T2Space Y] [FiniteDimensional ℝ EM] in
theorem collarPull_add_apply {k : ℕ} (β β' : DifferentialForm 𝓘(ℝ, EM) M k) (p : Y × ℝ) :
    collarPull c χ hχ (β + β') p = collarPull c χ hχ β p + collarPull c χ hχ β' p := by
  by_cases hp : p ∈ c.source
  · rw [collarPull_apply_of_mem c χ hχ _ hp, collarPull_apply_of_mem c χ hχ _ hp,
      collarPull_apply_of_mem c χ hχ _ hp, DifferentialForm.add_apply]
    ext v
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
    ring
  · have h0 : χ p = 0 := by
      by_contra hne
      exact hp (hχ (subset_tsupport _ hne))
    rw [collarPull_apply_of_eq_zero c χ hχ _ h0, collarPull_apply_of_eq_zero c χ hχ _ h0,
      collarPull_apply_of_eq_zero c χ hχ _ h0, add_zero]

omit [T2Space Y] [FiniteDimensional ℝ EM] in
private theorem np_neg {k : ℕ} (β : DifferentialForm 𝓘(ℝ, EM) M k) :
    collarPull c χ hχ (-β) = -collarPull c χ hχ β := by
  apply ContMDiffSection.ext
  intro p
  by_cases hp : p ∈ c.source
  · rw [DifferentialForm.neg_apply, collarPull_apply_of_mem c χ hχ _ hp,
      collarPull_apply_of_mem c χ hχ _ hp, DifferentialForm.neg_apply]
    ext v
    simp only [ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
    ring
  · have h0 : χ p = 0 := by
      by_contra hne
      exact hp (hχ (subset_tsupport _ hne))
    rw [DifferentialForm.neg_apply, collarPull_apply_of_eq_zero c χ hχ _ h0,
      collarPull_apply_of_eq_zero c χ hχ _ h0, smul_zero]

/-- **The cut-off collar pullback maps `Ω⁻(M)` into `Ω⁻` of the product.** -/
theorem collarPullT_mem_minus (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4} (hp : φ ∈ (signatureComplex4 g o).minus) :
    collarPullT c χ hχ φ ∈
      (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus := by
  obtain ⟨a, b, e, f, k⟩ := φ
  rw [mem_signatureComplex4_minus] at hp ⊢
  obtain ⟨h0, h1, h2, h3, h4⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show -metricHodgeStarFourForm _ _ (collarPull c χ hχ k) = -collarPull c χ hχ a
    rw [← collarPull_hodgeStarFourForm hc hχV, ← np_neg, ← np_neg, h0]
  · show metricHodgeStarThreeForm _ _ (collarPull c χ hχ f) = -collarPull c χ hχ b
    rw [← collarPull_hodgeStarThreeForm hc hχV, ← np_neg, h1]
  · show metricHodgeStarTwoForm _ _ (collarPull c χ hχ e) = -collarPull c χ hχ e
    rw [← collarPull_hodgeStarTwoForm hc hχV, ← np_neg, h2]
  · show -metricHodgeStarOneForm _ _ (collarPull c χ hχ b) = -collarPull c χ hχ f
    rw [← collarPull_hodgeStarOneForm hc hχV, ← np_neg, ← np_neg, h3]
  · show -metricHodgeStarZeroForm4 _ _ (collarPull c χ hχ a) = -collarPull c χ hχ k
    rw [← collarPull_hodgeStarZeroForm4 hc hχV, ← np_neg, ← np_neg, h4]

/-- **The signature operator commutes with the cut-off collar pullback where `χ = 1`**, component
by component. -/
theorem collarPullT_dirac_apply (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {U : Set (Y × ℝ)} (hU : IsOpen U) (hUS : U ⊆ c.source) (hχ1 : ∀ p ∈ U, χ p = 1)
    (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) {p : Y × ℝ} (hp : p ∈ U) :
    ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
        (collarPullT c χ hχ φ)).1 p = collarPull c χ hχ ((signatureComplex4 g o).dirac φ).1 p ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
        (collarPullT c χ hχ φ)).2.1 p =
          collarPull c χ hχ ((signatureComplex4 g o).dirac φ).2.1 p ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
        (collarPullT c χ hχ φ)).2.2.1 p =
          collarPull c χ hχ ((signatureComplex4 g o).dirac φ).2.2.1 p ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
        (collarPullT c χ hχ φ)).2.2.2.1 p =
          collarPull c χ hχ ((signatureComplex4 g o).dirac φ).2.2.2.1 p ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
        (collarPullT c χ hχ φ)).2.2.2.2 p =
          collarPull c χ hχ ((signatureComplex4 g o).dirac φ).2.2.2.2 p := by
  obtain ⟨a, b, e, f, k⟩ := φ
  simp only [signatureComplex4_dirac_apply, collarPullT]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact collarPull_codifferentialOneForm_apply hc hχV hU hUS hχ1 b hp
  · rw [DifferentialForm.add_apply, collarPull_add_apply,
      collarPull_exteriorDerivative_apply c χ hχ hU hUS hχ1 a hp,
      collarPull_codifferentialTwoForm_apply hc hχV hU hUS hχ1 e hp]
  · rw [DifferentialForm.add_apply, collarPull_add_apply,
      collarPull_exteriorDerivative_apply c χ hχ hU hUS hχ1 b hp,
      collarPull_codifferentialThreeForm_apply hc hχV hU hUS hχ1 f hp]
  · rw [DifferentialForm.add_apply, collarPull_add_apply,
      collarPull_exteriorDerivative_apply c χ hχ hU hUS hχ1 e hp,
      collarPull_codifferentialFourForm_apply hc hχV hU hUS hχ1 k hp]
  · exact collarPull_exteriorDerivative_apply c χ hχ hU hUS hχ1 f hp

end NeckPullDirac

section NeckSliceDefs

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]

/-- The even neck slices `((χ c^*φ₀)|_t, (χ c^*φ₂)|_t)`. -/
def neckEvenSlices (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)
    (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ c.source)
    (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) (t : ℝ) :
    DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2 :=
  (slice t (collarPull c χ hχ φ.1), slice t (collarPull c χ hχ φ.2.2.1))

/-- The odd neck slices `S⁻¹((χ c^*φ₁)|_t, -(χ c^*φ₃)|_t)`. -/
def neckOddSlices (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ c.source)
    (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) (t : ℝ) :
    DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2 :=
  (evenOddStar h oY).symm (slice t (collarPull c χ hχ φ.2.1),
    -slice t (collarPull c χ hχ φ.2.2.2.1))

end NeckSliceDefs

section NeckModes

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

/-- **Mode equation along the neck.** Let `c` be an isometric neck, `χ = 1` on an open `U`, and let
`φ ∈ Ω^∓` solve `Dφ = 0` on `c(Y × J)` with `Y × J ⊆ U`. Then the even and odd neck coefficients
satisfy `a_i' = σ λ_i a_i` on `J`, with `σ = -1` on `Ω⁻` and `σ = +1` on `Ω⁺`. -/
theorem hasDerivAt_neckCoef (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {U : Set (Y × ℝ)} (hU : IsOpen U) (hUS : U ⊆ c.source) (hχ1 : ∀ p ∈ U, χ p = 1)
    {J : Set ℝ} (hJ : IsOpen J) (hJU : ∀ y : Y, ∀ s ∈ J, (y, s) ∈ U)
    {φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4} (σ : ℝ)
    (hσ : (φ ∈ (signatureComplex4 g o).minus ∧ σ = -1) ∨
      (φ ∈ (signatureComplex4 g o).plus ∧ σ = 1))
    (hD : ∀ y : Y, ∀ s ∈ J,
      ((signatureComplex4 g o).dirac φ).2.1 (c (y, s)) = 0 ∧
        ((signatureComplex4 g o).dirac φ).2.2.1 (c (y, s)) = 0 ∧
        ((signatureComplex4 g o).dirac φ).2.2.2.1 (c (y, s)) = 0 ∧
        ((signatureComplex4 g o).dirac φ).2.2.2.2 (c (y, s)) = 0)
    (i : evenSigIdx h oY) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun r => inner ℝ (evenSigBasis h oY i)
        (evenFormToL2 h (neckEvenSlices c χ hχ φ r)))
      (σ * evenSigEigenvalue h oY i *
        inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (neckEvenSlices c χ hχ φ t))) t ∧
    HasDerivAt (fun r => inner ℝ (evenSigBasis h oY i)
        (evenFormToL2 h (neckOddSlices c h oY χ hχ φ r)))
      (σ * evenSigEigenvalue h oY i *
        inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (neckOddSlices c h oY χ hχ φ t))) t := by
  set w := collarPullT c χ hχ φ with hw
  have hz : ∀ y : Y, ∀ s ∈ J,
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac w).2.1 (y, s) = 0 ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac w).2.2.1 (y, s) = 0 ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac w).2.2.2.1 (y, s)
        = 0 ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac w).2.2.2.2 (y, s)
        = 0 := by
    intro y s hs
    obtain ⟨-, e1, e2, e3, e4⟩ := collarPullT_dirac_apply hc hχV hU hUS hχ1 φ (hJU y s hs)
    have hD' := hD y s hs
    exact ⟨e1.trans (collarPull_apply_eq_zero_of _ hD'.1),
      e2.trans (collarPull_apply_eq_zero_of _ hD'.2.1),
      e3.trans (collarPull_apply_eq_zero_of _ hD'.2.2.1),
      e4.trans (collarPull_apply_eq_zero_of _ hD'.2.2.2)⟩
  have hd0 : ∀ s ∈ J, ∀ y : Y, HasDerivAt
      (fun r => (slice r w.1 y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ))
      (slice s (normal (DifferentialForm.exteriorDerivative w.1)) y :
        EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ) s := fun s _ y =>
    hasDerivAt_slice_of_apply _ _ y s fun u => by
      have hu : u = ![] := funext fun i => Fin.elim0 i
      rw [hu]
      exact hasDerivAt_slice_zero w.1 y s
  have hd2 : ∀ s ∈ J, ∀ y : Y, HasDerivAt
      (fun r => (slice r w.2.2.1 y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ))
      (slice s (normal (DifferentialForm.exteriorDerivative w.2.2.1) +
        DifferentialForm.exteriorDerivative (normal w.2.2.1)) y :
          EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) s := fun s _ y =>
    hasDerivAt_slice_of_apply _ _ y s fun u => by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply w.2.2.1 y s u
  have hd1 : ∀ s ∈ J, ∀ y : Y, HasDerivAt
      (fun r => (slice r w.2.1 y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ))
      (slice s (normal (DifferentialForm.exteriorDerivative w.2.1) +
        DifferentialForm.exteriorDerivative (normal w.2.1)) y :
          EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ) s := fun s _ y =>
    hasDerivAt_slice_of_apply _ _ y s fun u => by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply w.2.1 y s u
  have hd3 : ∀ s ∈ J, ∀ y : Y, HasDerivAt
      (fun r => (slice r w.2.2.2.1 y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ))
      (slice s (normal (DifferentialForm.exteriorDerivative w.2.2.2.1) +
        DifferentialForm.exteriorDerivative (normal w.2.2.2.1)) y :
          EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ) s := fun s _ y =>
    hasDerivAt_slice_of_apply _ _ y s fun u => by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply w.2.2.2.1 y s u
  have hBe : ∀ s ∈ J, (slice s (normal (DifferentialForm.exteriorDerivative w.1)),
      slice s (normal (DifferentialForm.exteriorDerivative w.2.2.1) +
        DifferentialForm.exteriorDerivative (normal w.2.2.1))) =
      σ • evenSignatureOperator3 h oY (slice s w.1, slice s w.2.2.1) := by
    intro s hs
    rcases hσ with ⟨hm, rfl⟩ | ⟨hm, rfl⟩
    · rw [neg_one_smul]
      exact minus_slices_deriv_eq h oY (collarPullT_mem_minus hc hχV hm) s fun y =>
        ⟨(hz y s hs).1, (hz y s hs).2.2.1⟩
    · rw [one_smul]
      exact plus_slices_deriv_eq h oY (collarPullT_mem_plus hc hχV hm) s fun y =>
        ⟨(hz y s hs).1, (hz y s hs).2.2.1⟩
  have hBo : ∀ s ∈ J, (slice s (normal (DifferentialForm.exteriorDerivative w.2.1) +
        DifferentialForm.exteriorDerivative (normal w.2.1)),
      -slice s (normal (DifferentialForm.exteriorDerivative w.2.2.2.1) +
        DifferentialForm.exteriorDerivative (normal w.2.2.2.1))) =
      σ • oddSignatureOperator3 h oY (slice s w.2.1, -slice s w.2.2.2.1) := by
    intro s hs
    rcases hσ with ⟨hm, rfl⟩ | ⟨hm, rfl⟩
    · rw [neg_one_smul]
      exact minus_oddSlices_deriv_eq h oY (collarPullT_mem_minus hc hχV hm) s fun y =>
        ⟨(hz y s hs).2.1, (hz y s hs).2.2.2⟩
    · rw [one_smul]
      exact plus_oddSlices_deriv_eq h oY (collarPullT_mem_plus hc hχV hm) s fun y =>
        ⟨(hz y s hs).2.1, (hz y s hs).2.2.2⟩
  exact ⟨hasDerivAt_evenCoef_of_slices h oY _ _ _ _ hJ hd0 hd2 σ hBe i ht,
    hasDerivAt_oddCoef_of_slices h oY _ _ _ _ hJ hd1 hd3 σ hBo i ht⟩

end NeckModes

end Collar

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

section EndModesBoth

open Collar SpectralEta

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

local notation "ΩU" k => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k

namespace CylindricalEnd

/-- **The model of an `Ω⁺` form on the end** (as `exists_minus_model`). -/
theorem exists_plus_model (C : CylindricalEnd U Y g o h oY)
    {ψ : (ΩU 0) × (ΩU 1) × (ΩU 2) × (ΩU 3) × (ΩU 4)}
    (hψ : ψ ∈ (signatureComplex4 g o).plus) :
    ∃ ψ' ∈ (signatureComplex4 (Collar.productMetric h) (timeFirstOrientation h oY)).plus,
      (∀ q : Y × ℝ, 0 ≤ q.2 → C.PullAtAll ψ' ψ q) ∧
      ∀ q : Y × ℝ, 0 < q.2 →
        C.PullAtAll ((signatureComplex4 (Collar.productMetric h) (timeFirstOrientation h oY)).dirac
          ψ') ((signatureComplex4 g o).dirac ψ) q := by
  set w : (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0) ×
      (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1) ×
      (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2) ×
      (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3) ×
      (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) :=
    (DifferentialForm.pullback C.toFun C.contMDiff ψ.1,
      DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1,
      DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1,
      DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1,
      DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.2) with hw
  have hwp : ∀ q, C.PullAtAll w ψ q := fun q =>
    ⟨C.pullAt_pullback _ q, C.pullAt_pullback _ q, C.pullAt_pullback _ q,
      C.pullAt_pullback _ q, C.pullAt_pullback _ q⟩
  set ψ' := (1 / 2 : ℝ) •
    (w + (signatureComplex4 (Collar.productMetric h) (timeFirstOrientation h oY)).tau w) with hψ'
  have hmem : ψ' ∈
      (signatureComplex4 (Collar.productMetric h) (timeFirstOrientation h oY)).plus := by
    rw [StarComplex4.Data.mem_plus, hψ', map_smul, map_add, StarComplex4.Data.tau_tau, add_comm]
  have htau : (signatureComplex4 g o).tau ψ = ψ := (signatureComplex4 g o).mem_plus.mp hψ
  have hpull : ∀ q : Y × ℝ, 0 ≤ q.2 → C.PullAtAll ψ' ψ q := by
    intro q hq
    have ht := C.pullAtAll_tau hq (hwp q)
    rw [htau] at ht
    have e : ψ = (1 / 2 : ℝ) • (ψ + ψ) := by
      rw [← two_smul ℝ ψ, smul_smul]
      norm_num
    rw [e]
    obtain ⟨a1, a2, a3, a4, a5⟩ := hwp q
    obtain ⟨b1, b2, b3, b4, b5⟩ := ht
    exact ⟨(a1.add C b1).smul C _, (a2.add C b2).smul C _, (a3.add C b3).smul C _,
      (a4.add C b4).smul C _, (a5.add C b5).smul C _⟩
  exact ⟨ψ', hmem, hpull, fun q hq => C.pullAtAll_dirac (fun r hr => hpull r hr.le) hq⟩

private theorem em_slice_congr (C : CylindricalEnd U Y g o h oY) {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    {α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k} {s : ℝ}
    (hw : ∀ y : Y, C.PullAt w α (y, s)) :
    slice s (DifferentialForm.pullback C.toFun C.contMDiff α) = slice s w := by
  ext y u
  rw [slice_apply_apply, slice_apply_apply, (C.pullAt_pullback α (y, s)), ← hw y]

private theorem em_eq_zero_of (C : CylindricalEnd U Y g o h oY) {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    {α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k} {p : Y × ℝ}
    (h1 : C.PullAt w α p) (hα : α = 0) : w p = 0 := by
  rw [hα] at h1
  exact h1.eq_zero C

variable [CompactSpace Y]

/-- **Mode equations on the end, both signs.** If `ψ ∈ Ω^∓(U)` and `Dψ = 0`, then for `t > 0` the
even and odd end coefficients satisfy `a_i' = σ λ_i a_i` (`σ = -1` on `Ω⁻`, `σ = +1` on `Ω⁺`). -/
theorem hasDerivAt_endCoef (C : CylindricalEnd U Y g o h oY)
    {ψ : (ΩU 0) × (ΩU 1) × (ΩU 2) × (ΩU 3) × (ΩU 4)} (σ : ℝ)
    (hσ : (ψ ∈ (signatureComplex4 g o).minus ∧ σ = -1) ∨
      (ψ ∈ (signatureComplex4 g o).plus ∧ σ = 1))
    (hD : (signatureComplex4 g o).dirac ψ = 0) (i : evenSigIdx h oY) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.evenSlices ψ r)))
      (σ * evenSigEigenvalue h oY i *
        inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.evenSlices ψ t))) t ∧
    HasDerivAt (fun r => inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.oddSlices ψ r)))
      (σ * evenSigEigenvalue h oY i *
        inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.oddSlices ψ t))) t := by
  have hmodel : ∃ ψ' : (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0) ×
      (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1) ×
      (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2) ×
      (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3) ×
      (DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4),
      ((ψ' ∈ (signatureComplex4 (Collar.productMetric h) (timeFirstOrientation h oY)).minus ∧
          σ = -1) ∨
        (ψ' ∈ (signatureComplex4 (Collar.productMetric h) (timeFirstOrientation h oY)).plus ∧
          σ = 1)) ∧
      (∀ q : Y × ℝ, 0 ≤ q.2 → C.PullAtAll ψ' ψ q) ∧
      ∀ q : Y × ℝ, 0 < q.2 →
        C.PullAtAll ((signatureComplex4 (Collar.productMetric h) (timeFirstOrientation h oY)).dirac
          ψ') ((signatureComplex4 g o).dirac ψ) q := by
    rcases hσ with ⟨hm, hs⟩ | ⟨hm, hs⟩
    · obtain ⟨ψ', h1, h2, h3⟩ := C.exists_minus_model hm
      exact ⟨ψ', Or.inl ⟨h1, hs⟩, h2, h3⟩
    · obtain ⟨ψ', h1, h2, h3⟩ := C.exists_plus_model hm
      exact ⟨ψ', Or.inr ⟨h1, hs⟩, h2, h3⟩
  obtain ⟨ψ', hmem, hpull, hDp⟩ := hmodel
  have hz : ∀ q : Y × ℝ, 0 < q.2 →
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ').2.1 q = 0 ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ').2.2.1 q = 0 ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ').2.2.2.1 q = 0 ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ').2.2.2.2 q
        = 0 := by
    intro q hq
    have hq' := hDp q hq
    exact ⟨em_eq_zero_of C hq'.2.1 (congrArg (fun φ => φ.2.1) hD),
      em_eq_zero_of C hq'.2.2.1 (congrArg (fun φ => φ.2.2.1) hD),
      em_eq_zero_of C hq'.2.2.2.1 (congrArg (fun φ => φ.2.2.2.1) hD),
      em_eq_zero_of C hq'.2.2.2.2 (congrArg (fun φ => φ.2.2.2.2) hD)⟩
  have hJ : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have hd0 : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ y : Y, HasDerivAt
      (fun r => (slice r ψ'.1 y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ))
      (slice s (normal (DifferentialForm.exteriorDerivative ψ'.1)) y :
        EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ) s := fun s _ y =>
    hasDerivAt_slice_of_apply _ _ y s fun u => by
      have hu : u = ![] := funext fun i => Fin.elim0 i
      rw [hu]
      exact hasDerivAt_slice_zero ψ'.1 y s
  have hd2 : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ y : Y, HasDerivAt
      (fun r => (slice r ψ'.2.2.1 y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ))
      (slice s (normal (DifferentialForm.exteriorDerivative ψ'.2.2.1) +
        DifferentialForm.exteriorDerivative (normal ψ'.2.2.1)) y :
          EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) s := fun s _ y =>
    hasDerivAt_slice_of_apply _ _ y s fun u => by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply ψ'.2.2.1 y s u
  have hd1 : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ y : Y, HasDerivAt
      (fun r => (slice r ψ'.2.1 y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ))
      (slice s (normal (DifferentialForm.exteriorDerivative ψ'.2.1) +
        DifferentialForm.exteriorDerivative (normal ψ'.2.1)) y :
          EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ) s := fun s _ y =>
    hasDerivAt_slice_of_apply _ _ y s fun u => by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply ψ'.2.1 y s u
  have hd3 : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ y : Y, HasDerivAt
      (fun r => (slice r ψ'.2.2.2.1 y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ))
      (slice s (normal (DifferentialForm.exteriorDerivative ψ'.2.2.2.1) +
        DifferentialForm.exteriorDerivative (normal ψ'.2.2.2.1)) y :
          EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ) s := fun s _ y =>
    hasDerivAt_slice_of_apply _ _ y s fun u => by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply ψ'.2.2.2.1 y s u
  have hBe : ∀ s ∈ Set.Ioi (0 : ℝ), (slice s (normal (DifferentialForm.exteriorDerivative ψ'.1)),
      slice s (normal (DifferentialForm.exteriorDerivative ψ'.2.2.1) +
        DifferentialForm.exteriorDerivative (normal ψ'.2.2.1))) =
      σ • evenSignatureOperator3 h oY (slice s ψ'.1, slice s ψ'.2.2.1) := by
    intro s hs
    rcases hmem with ⟨hm, rfl⟩ | ⟨hm, rfl⟩
    · rw [neg_one_smul]
      exact minus_slices_deriv_eq h oY hm s fun y =>
        ⟨(hz (y, s) hs).1, (hz (y, s) hs).2.2.1⟩
    · rw [one_smul]
      exact plus_slices_deriv_eq h oY hm s fun y =>
        ⟨(hz (y, s) hs).1, (hz (y, s) hs).2.2.1⟩
  have hBo : ∀ s ∈ Set.Ioi (0 : ℝ),
      (slice s (normal (DifferentialForm.exteriorDerivative ψ'.2.1) +
        DifferentialForm.exteriorDerivative (normal ψ'.2.1)),
      -slice s (normal (DifferentialForm.exteriorDerivative ψ'.2.2.2.1) +
        DifferentialForm.exteriorDerivative (normal ψ'.2.2.2.1))) =
      σ • oddSignatureOperator3 h oY (slice s ψ'.2.1, -slice s ψ'.2.2.2.1) := by
    intro s hs
    rcases hmem with ⟨hm, rfl⟩ | ⟨hm, rfl⟩
    · rw [neg_one_smul]
      exact minus_oddSlices_deriv_eq h oY hm s fun y =>
        ⟨(hz (y, s) hs).2.1, (hz (y, s) hs).2.2.2⟩
    · rw [one_smul]
      exact plus_oddSlices_deriv_eq h oY hm s fun y =>
        ⟨(hz (y, s) hs).2.1, (hz (y, s) hs).2.2.2⟩
  have heven : ∀ r : ℝ, 0 < r → C.evenSlices ψ r = (slice r ψ'.1, slice r ψ'.2.2.1) :=
    fun r hr => Prod.ext (em_slice_congr C fun y => (hpull (y, r) hr.le).1)
      (em_slice_congr C fun y => (hpull (y, r) hr.le).2.2.1)
  have hodd : ∀ r : ℝ, 0 < r → C.oddSlices ψ r =
      (evenOddStar h oY).symm (slice r ψ'.2.1, -slice r ψ'.2.2.2.1) := by
    intro r hr
    unfold CylindricalEnd.oddSlices
    rw [em_slice_congr C fun y => (hpull (y, r) hr.le).2.1,
      em_slice_congr C fun y => (hpull (y, r) hr.le).2.2.2.1]
  have he := hasDerivAt_evenCoef_of_slices h oY _ _ _ _ hJ hd0 hd2 σ hBe i (show t ∈ Set.Ioi 0 from ht)
  have ho := hasDerivAt_oddCoef_of_slices h oY _ _ _ _ hJ hd1 hd3 σ hBo i (show t ∈ Set.Ioi 0 from ht)
  refine ⟨?_, ?_⟩
  · rw [heven t ht]
    refine he.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with r hr
    rw [heven r hr]
  · rw [hodd t ht]
    refine ho.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with r hr
    rw [hodd r hr]

/-- **Exponential form of the end coefficients**: for `s, t > 0`,
`a_i(t) = a_i(s) e^{σ λ_i (t - s)}` (even and odd). -/
theorem endCoef_eq_exp (C : CylindricalEnd U Y g o h oY)
    {ψ : (ΩU 0) × (ΩU 1) × (ΩU 2) × (ΩU 3) × (ΩU 4)} (σ : ℝ)
    (hσ : (ψ ∈ (signatureComplex4 g o).minus ∧ σ = -1) ∨
      (ψ ∈ (signatureComplex4 g o).plus ∧ σ = 1))
    (hD : (signatureComplex4 g o).dirac ψ = 0) (i : evenSigIdx h oY) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) :
    inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.evenSlices ψ t)) =
        inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.evenSlices ψ s)) *
          Real.exp (σ * evenSigEigenvalue h oY i * (t - s)) ∧
      inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.oddSlices ψ t)) =
        inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.oddSlices ψ s)) *
          Real.exp (σ * evenSigEigenvalue h oY i * (t - s)) :=
  ⟨eq_mul_exp_of_hasDerivAt isOpen_Ioi isPreconnected_Ioi
      (fun _ hr => (C.hasDerivAt_endCoef σ hσ hD i hr).1) hs ht,
    eq_mul_exp_of_hasDerivAt isOpen_Ioi isPreconnected_Ioi
      (fun _ hr => (C.hasDerivAt_endCoef σ hσ hD i hr).2) hs ht⟩

end CylindricalEnd

end EndModesBoth

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open DifferentialGeometry.Integral.Measure

section SeriesTools

open Collar SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- **Completeness of the eigenbasis**: a smooth even pair with all coefficients zero is zero. -/
theorem eq_zero_of_evenCoef_eq_zero (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    (x : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2)
    (hx : ∀ i, inner ℝ (evenSigBasis h oY i) (evenFormToL2 h x) = 0) : x = 0 := by
  have hs := (evenSigBasis h oY).hasSum_repr (evenFormToL2 h x)
  have hz : (fun i => (evenSigBasis h oY).repr (evenFormToL2 h x) i • evenSigBasis h oY i) =
      fun _ => 0 := by
    funext i
    rw [HilbertBasis.repr_apply_apply, hx i, zero_smul]
  rw [hz] at hs
  have h0 : evenFormToL2 h x = 0 := (hasSum_zero.unique hs).symm
  exact evenFormToL2_injective h (h0.trans (map_zero _).symm)

/-- **Pairing a pointwise series**: if `S = Σ aᵢ ξᵢ` pointwise and `Σ |aᵢ| (1 + ‖ξᵢ‖²) < ∞`, then
`⟨η, S⟩ = Σ aᵢ ⟨η, ξᵢ⟩` in `L²(Y)`. -/
theorem hasSum_metricFormL2Inner_of_hasSum (h : SmoothRiemannianMetric (𝓡 3) Y) {k : ℕ}
    {ι : Type*} [Countable ι] (η : DifferentialForm (𝓡 3) Y k) (ξ : ι → DifferentialForm (𝓡 3) Y k)
    (a : ι → ℝ) (S : DifferentialForm (𝓡 3) Y k)
    (hS : ∀ y, HasSum (fun i => a i • ξ i y) (S y))
    (hb : Summable fun i => |a i| * (1 + metricFormL2Inner h (ξ i) (ξ i))) :
    HasSum (fun i => a i * metricFormL2Inner h η (ξ i)) (metricFormL2Inner h η S) := by
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  have hη : 0 ≤ metricFormL2Inner h η η := by
    unfold metricFormL2Inner
    exact MeasureTheory.integral_nonneg fun y => metricExteriorInnerAt_self_nonneg h y _
  let F : ι → Y → ℝ := fun i y => a i * metricExteriorInnerAt h y (η y) (ξ i y)
  have hFi : ∀ i, MeasureTheory.Integrable (F i) (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) :=
    fun i => (integrable_metricExteriorInnerAt h η (ξ i)).const_mul (a i)
  have hpt : ∀ i y, ‖F i y‖ ≤ |a i| * ((metricExteriorInnerAt h y (η y) (η y) +
      metricExteriorInnerAt h y (ξ i y) (ξ i y)) / 2) := by
    intro i y
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 := metricExteriorInnerAt_sq_le h y (η y) (ξ i y)
    have h2 := metricExteriorInnerAt_self_nonneg h y (η y)
    have h3 := metricExteriorInnerAt_self_nonneg h y (ξ i y)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (metricExteriorInnerAt h y (η y) (ξ i y) +
      (metricExteriorInnerAt h y (η y) (η y) + metricExteriorInnerAt h y (ξ i y) (ξ i y)) / 2),
      sq_nonneg (metricExteriorInnerAt h y (η y) (η y) - metricExteriorInnerAt h y (ξ i y) (ξ i y))]
  have hint : ∀ i, ∫ y, ‖F i y‖ ∂(riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) ≤
      |a i| * ((metricFormL2Inner h η η + metricFormL2Inner h (ξ i) (ξ i)) / 2) := by
    intro i
    have hI : MeasureTheory.Integrable (fun y => |a i| * ((metricExteriorInnerAt h y (η y) (η y) +
        metricExteriorInnerAt h y (ξ i y) (ξ i y)) / 2))
        (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) :=
      ((integrable_metricExteriorInnerAt h η η).add
        (integrable_metricExteriorInnerAt h (ξ i) (ξ i))).div_const 2 |>.const_mul |a i|
    refine (MeasureTheory.integral_mono (hFi i).norm hI (hpt i)).trans_eq ?_
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_div,
      MeasureTheory.integral_add (integrable_metricExteriorInnerAt h η η)
        (integrable_metricExteriorInnerAt h (ξ i) (ξ i))]
    rfl
  have hsum : Summable fun i => ∫ y, ‖F i y‖ ∂(riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) := by
    refine Summable.of_nonneg_of_le (fun i => MeasureTheory.integral_nonneg fun y => norm_nonneg _)
      hint ?_
    have hxx : ∀ i, 0 ≤ metricFormL2Inner h (ξ i) (ξ i) := by
      intro i
      unfold metricFormL2Inner
      exact MeasureTheory.integral_nonneg fun y => metricExteriorInnerAt_self_nonneg h y _
    refine (hb.mul_left ((1 + metricFormL2Inner h η η) / 2)).of_nonneg_of_le
      (fun i => by
        have := hxx i
        positivity) fun i => ?_
    have hx := hxx i
    have ha := abs_nonneg (a i)
    nlinarith [mul_nonneg ha hx, mul_nonneg ha hη, mul_nonneg (mul_nonneg ha hx) hη]
  have hmain := MeasureTheory.hasSum_integral_of_summable_integral_norm hFi hsum
  have hval : ∀ y, ∑' i, F i y = metricExteriorInnerAt h y (η y) (S y) := by
    intro y
    have hlin : ∀ i, F i y = metricExteriorInnerAt h y (a i • ξ i y) (η y) := by
      intro i
      rw [metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm]
    simp_rw [hlin]
    rw [metricExteriorInnerAt_symm]
    let L : (TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v => metricExteriorInnerAt h y v (η y)
        map_add' := fun u v => metricExteriorInnerAt_add_left h y u v (η y)
        map_smul' := fun c v => metricExteriorInnerAt_smul_left h y c v (η y) }
    have hL := (hS y).map L (LinearMap.continuous_of_finiteDimensional L)
    exact hL.tsum_eq
  simp_rw [hval] at hmain
  convert hmain using 1
  · funext i
    show a i * metricFormL2Inner h η (ξ i) =
      ∫ y, F i y ∂(riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h)
    rw [MeasureTheory.integral_const_mul]
    rfl
  · rfl

end SeriesTools

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open DifferentialGeometry.Integral.Measure

namespace Collar

section PointwiseVanishing

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

omit [T2Space Y] in
private theorem pv_slice_zero (t : ℝ) {k : ℕ} :
    slice t (0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) = 0 := by
  have hz := slice_smul t 0 (0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k)
  rwa [zero_smul, zero_smul] at hz

omit [T2Space Y] in
private theorem pv_normal_zero {k : ℕ} :
    normal (0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)) = 0 := by
  apply ContMDiffSection.ext
  intro p
  ext v
  rw [normal_apply]
  rfl

omit [T2Space Y] in
private theorem pv_apply_zero {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1))
    (t : ℝ) (h1 : slice t w = 0) (h2 : slice t (normal w) = 0) (y : Y) : w (y, t) = 0 := by
  have := apply_eq_of_slice_normal w 0 y t (by rw [h1, pv_slice_zero]) (by
    rw [h2, pv_normal_zero, pv_slice_zero])
  exact this

omit [T2Space Y] in
private theorem pv_apply_zero0 (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0)
    (t : ℝ) (h1 : slice t w = 0) (y : Y) : w (y, t) = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![] := funext fun i => Fin.elim0 i
  rw [hv, ← slice_apply_empty, h1]
  rfl

/-- **`Ω⁺` vanishes on a slice if its normal slices do.** -/
theorem plus_apply_eq_zero_of_normal_slices (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3)
    {φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hφ : φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).plus) (t : ℝ)
    (h1 : slice t (normal φ.2.1) = 0) (h2 : slice t (normal φ.2.2.1) = 0)
    (h3 : slice t (normal φ.2.2.2.1) = 0) (h4 : slice t (normal φ.2.2.2.2) = 0) (y : Y) :
    φ.1 (y, t) = 0 ∧ φ.2.1 (y, t) = 0 ∧ φ.2.2.1 (y, t) = 0 ∧ φ.2.2.2.1 (y, t) = 0 ∧
      φ.2.2.2.2 (y, t) = 0 := by
  obtain ⟨a, b, c, e, f⟩ := φ
  obtain ⟨hA, hB, hC, hD, -⟩ := (mem_signatureComplex4_plus _ _ a b c e f).mp hφ
  simp only at h1 h2 h3 h4 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine pv_apply_zero0 a t ?_ y
    rw [← hA, slice_neg, slice_hodgeStarFourForm_product, h4, map_zero, neg_zero]
  · refine pv_apply_zero b t ?_ h1 y
    rw [← hB, slice_hodgeStarThreeForm_product, h3, map_zero]
  · refine pv_apply_zero c t ?_ h2 y
    rw [← hC, slice_hodgeStarTwoForm_product, h2, map_zero]
  · refine pv_apply_zero e t ?_ h3 y
    rw [← hD, slice_neg, slice_hodgeStarOneForm_product, h1, map_zero, neg_zero]
  · exact pv_apply_zero f t (slice_eq_zero_of_four f t) h4 y

/-- **`Ω⁻` vanishes on a slice if its normal slices do.** -/
theorem minus_apply_eq_zero_of_normal_slices (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3)
    {ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hψ : ψ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).minus) (t : ℝ)
    (h1 : slice t (normal ψ.2.1) = 0) (h2 : slice t (normal ψ.2.2.1) = 0)
    (h3 : slice t (normal ψ.2.2.2.1) = 0) (h4 : slice t (normal ψ.2.2.2.2) = 0) (y : Y) :
    ψ.1 (y, t) = 0 ∧ ψ.2.1 (y, t) = 0 ∧ ψ.2.2.1 (y, t) = 0 ∧ ψ.2.2.2.1 (y, t) = 0 ∧
      ψ.2.2.2.2 (y, t) = 0 := by
  obtain ⟨a, b, c, e, f⟩ := ψ
  obtain ⟨hA, hB, hC, hD, -⟩ := (mem_signatureComplex4_minus _ _ a b c e f).mp hψ
  have hA' : a = metricHodgeStarFourForm (productMetric h) (timeFirstOrientation h o) f := by
    rw [← neg_neg a, ← hA, neg_neg]
  have hB' : b = -metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h o) e := by
    rw [hB, neg_neg]
  have hC' : c = -metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) c := by
    rw [hC, neg_neg]
  have hD' : e = metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h o) b := by
    rw [← neg_neg e, ← hD, neg_neg]
  simp only at h1 h2 h3 h4 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine pv_apply_zero0 a t ?_ y
    rw [hA', slice_hodgeStarFourForm_product, h4, map_zero]
  · refine pv_apply_zero b t ?_ h1 y
    rw [hB', slice_neg, slice_hodgeStarThreeForm_product, h3, map_zero, neg_zero]
  · refine pv_apply_zero c t ?_ h2 y
    rw [hC', slice_neg, slice_hodgeStarTwoForm_product, h2, map_zero, neg_zero]
  · refine pv_apply_zero e t ?_ h3 y
    rw [hD', slice_hodgeStarOneForm_product, h1, map_zero]
  · exact pv_apply_zero f t (slice_eq_zero_of_four f t) h4 y

end PointwiseVanishing

section MinusTuple

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (o : ManifoldOrientation (𝓡 3) Y 3)

/-- `w - τ w` for `w = (W₀, W₁, W₂, -W₃, 0)`: the `Ω⁻` analogue of `plusOfTuple`. -/
def minusOfTuple (W : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3) :
    DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4 :=
  (W.1, W.2.1, W.2.2.1, -W.2.2.2, 0) -
    (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).tau
      (W.1, W.2.1, W.2.2.1, -W.2.2.2, 0)

theorem minusOfTuple_mem_minus (W : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3) :
    minusOfTuple h o W ∈
      (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).minus := by
  rw [StarComplex4.Data.mem_minus, minusOfTuple, map_sub, StarComplex4.Data.tau_tau, neg_sub]

/-- **Slices of `w - τ w`** (no normal parts in `W₁, W₂, W₃`). -/
theorem slices_minusOfTuple (W : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3)
    (h₁ : normal W.2.1 = 0) (h₂ : normal W.2.2.1 = 0) (h₃ : normal W.2.2.2 = 0) (s : ℝ) :
    slice s (minusOfTuple h o W).1 = slice s W.1 ∧
      slice s (minusOfTuple h o W).2.1 = slice s W.2.1 ∧
      slice s (minusOfTuple h o W).2.2.1 = slice s W.2.2.1 ∧
      -slice s (minusOfTuple h o W).2.2.2.1 = slice s W.2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show slice s (W.1 -
      -metricHodgeStarFourForm (productMetric h) (timeFirstOrientation h o) 0) = slice s W.1
    rw [map_zero, neg_zero, sub_zero]
  · show slice s (W.2.1 -
      metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h o) (-W.2.2.2)) =
        slice s W.2.1
    rw [sub_eq_add_neg, slice_add, slice_neg, slice_hodgeStarThreeForm_product, normal_neg, h₃,
      neg_zero, pv_slice_zero, map_zero, neg_zero, add_zero]
  · show slice s (W.2.2.1 -
      metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) W.2.2.1) =
        slice s W.2.2.1
    rw [sub_eq_add_neg, slice_add, slice_neg, slice_hodgeStarTwoForm_product, h₂, pv_slice_zero,
      map_zero, neg_zero, add_zero]
  · show -slice s (-W.2.2.2 -
      -metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h o) W.2.1) =
        slice s W.2.2.2
    rw [sub_eq_add_neg, neg_neg, slice_add, slice_neg, slice_hodgeStarOneForm_product, h₁,
      pv_slice_zero, map_zero, add_zero, neg_neg]

end MinusTuple

end Collar

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open DifferentialGeometry.Integral.Measure

namespace Collar

section DiracOfPairs

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

omit [T2Space Y] in
private theorem dp_neg_deriv (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3) (y : Y) (t : ℝ)
    (u : Fin 3 → TangentSpace (𝓡 3) y) :
    HasDerivAt (fun r => (-slice r w) y u)
      ((-slice t (normal (DifferentialForm.exteriorDerivative w) +
        DifferentialForm.exteriorDerivative (normal w))) y u) t := by
  have h4 : HasDerivAt (fun r => slice r w y u)
      (slice t (normal (DifferentialForm.exteriorDerivative w) +
        DifferentialForm.exteriorDerivative (normal w)) y u) t := by
    rw [slice_add, slice_exteriorDerivative]
    exact hasDerivAt_slice_apply w y t u
  have h5 := h4.neg
  convert h5 using 1
  · funext r
    rw [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      Pi.neg_apply]
    ring
  · rw [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring

/-- **`D` of an `Ω⁺` collar form vanishes on a slice where its slice pairs solve
`∂ₜ = +B`.** -/
theorem plus_dirac_apply_eq_zero_of_pairs (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    {φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hmem : φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus) (t : ℝ)
    (hP : (slice t (normal (DifferentialForm.exteriorDerivative φ.1)),
      slice t (normal (DifferentialForm.exteriorDerivative φ.2.2.1) +
        DifferentialForm.exteriorDerivative (normal φ.2.2.1))) =
      evenSignatureOperator3 h oY (slice t φ.1, slice t φ.2.2.1))
    (hQ : (slice t (normal (DifferentialForm.exteriorDerivative φ.2.1) +
        DifferentialForm.exteriorDerivative (normal φ.2.1)),
      -slice t (normal (DifferentialForm.exteriorDerivative φ.2.2.2.1) +
        DifferentialForm.exteriorDerivative (normal φ.2.2.2.1))) =
      oddSignatureOperator3 h oY (slice t φ.2.1, -slice t φ.2.2.2.1)) (y : Y) :
    ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).1 (y, t) = 0 ∧ ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.1 (y, t) = 0 ∧ ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.2.1 (y, t) = 0 ∧ ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.2.2.1 (y, t) = 0 ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.2.2.2 (y, t) = 0 := by
  have hDm : ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ) ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus :=
    (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac_mem_minus hmem
  have n1 : slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.1) = 0 := by
    ext z u
    have hu : u = ![] := funext fun i => Fin.elim0 i
    rw [hu]
    have h1 := collar_dirac_zero h oY hmem z t
    have h2 := (hasDerivAt_slice_zero φ.1 z t).unique h1
    have h3 := congrArg (fun F => F z ![]) (congrArg Prod.fst hP)
    simp only at h3
    show slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.1) z ![] = (0 : DifferentialForm (𝓡 3) Y 0) z ![]
    have h0 : (0 : DifferentialForm (𝓡 3) Y 0) z ![] = 0 := rfl
    rw [h0]
    linarith
  have n3 : slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.2.2.1) = 0 := by
    ext z u
    have h1 := collar_dirac_two h oY hmem z t u
    have h2 : HasDerivAt (fun r => slice r φ.2.2.1 z u)
        (slice t (normal (DifferentialForm.exteriorDerivative φ.2.2.1) +
          DifferentialForm.exteriorDerivative (normal φ.2.2.1)) z u) t := by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply φ.2.2.1 z t u
    have h4 := h2.unique h1
    have h3 := congrArg (fun F => F z u) (congrArg Prod.snd hP)
    simp only at h3
    show slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.2.2.1) z u = (0 : DifferentialForm (𝓡 3) Y 2) z u
    have h0 : (0 : DifferentialForm (𝓡 3) Y 2) z u = 0 := rfl
    rw [h0]
    linarith
  have n2 : slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.2.1) = 0 := by
    ext z u
    have h1 := collar_dirac_one h oY hmem z t u
    have h2 : HasDerivAt (fun r => slice r φ.2.1 z u)
        (slice t (normal (DifferentialForm.exteriorDerivative φ.2.1) +
          DifferentialForm.exteriorDerivative (normal φ.2.1)) z u) t := by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply φ.2.1 z t u
    have h4 := h2.unique h1
    have h3 := congrArg (fun F => F z u) (congrArg Prod.fst hQ)
    simp only at h3
    show slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.2.1) z u = (0 : DifferentialForm (𝓡 3) Y 1) z u
    have h0 : (0 : DifferentialForm (𝓡 3) Y 1) z u = 0 := rfl
    rw [h0]
    linarith
  have n4 : slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.2.2.2) = 0 := by
    have hneg : -slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.2.2.2) = 0 := by
      ext z u
      have h1 := collar_dirac_three h oY hmem z t u
      have h4 := (dp_neg_deriv φ.2.2.2.1 z t u).unique h1
      have h3 := congrArg (fun F => F z u) (congrArg Prod.snd hQ)
      simp only at h3
      show (-slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ).2.2.2.2)) z u = (0 : DifferentialForm (𝓡 3) Y 3) z u
      have h0 : (0 : DifferentialForm (𝓡 3) Y 3) z u = 0 := rfl
      rw [h0]
      linarith
    exact neg_eq_zero.mp hneg
  exact minus_apply_eq_zero_of_normal_slices h oY hDm t n1 n2 n3 n4 y

/-- **`D` of an `Ω⁻` collar form vanishes on a slice where its slice pairs solve
`∂ₜ = -B`.** -/
theorem minus_dirac_apply_eq_zero_of_pairs (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    {ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hmem : ψ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus) (t : ℝ)
    (hP : (slice t (normal (DifferentialForm.exteriorDerivative ψ.1)),
      slice t (normal (DifferentialForm.exteriorDerivative ψ.2.2.1) +
        DifferentialForm.exteriorDerivative (normal ψ.2.2.1))) =
      -evenSignatureOperator3 h oY (slice t ψ.1, slice t ψ.2.2.1))
    (hQ : (slice t (normal (DifferentialForm.exteriorDerivative ψ.2.1) +
        DifferentialForm.exteriorDerivative (normal ψ.2.1)),
      -slice t (normal (DifferentialForm.exteriorDerivative ψ.2.2.2.1) +
        DifferentialForm.exteriorDerivative (normal ψ.2.2.2.1))) =
      -oddSignatureOperator3 h oY (slice t ψ.2.1, -slice t ψ.2.2.2.1)) (y : Y) :
    ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ).1 (y, t) = 0 ∧ ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ).2.1 (y, t) = 0 ∧ ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ).2.2.1 (y, t) = 0 ∧ ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ).2.2.2.1 (y, t) = 0 ∧
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ).2.2.2.2 (y, t) = 0 := by
  have hDp : ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ) ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus :=
    (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac_mem_plus hmem
  have n1 : slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ).2.1) = 0 := by
    ext z u
    have hu : u = ![] := funext fun i => Fin.elim0 i
    rw [hu]
    have h1 := collar_dirac_minus_zero h oY hmem z t
    have h2 := (hasDerivAt_slice_zero ψ.1 z t).unique h1
    have h3 := congrArg (fun F => F z ![]) (congrArg Prod.fst hP)
    simp only [Prod.fst_neg, DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul] at h3
    show slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ).2.1) z ![] = (0 : DifferentialForm (𝓡 3) Y 0) z ![]
    have h0 : (0 : DifferentialForm (𝓡 3) Y 0) z ![] = 0 := rfl
    rw [h0]
    linarith
  have n3 : slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ).2.2.2.1) = 0 := by
    ext z u
    have h1 := collar_dirac_minus_two h oY hmem z t u
    have h2 : HasDerivAt (fun r => slice r ψ.2.2.1 z u)
        (slice t (normal (DifferentialForm.exteriorDerivative ψ.2.2.1) +
          DifferentialForm.exteriorDerivative (normal ψ.2.2.1)) z u) t := by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply ψ.2.2.1 z t u
    have h4 := h2.unique h1
    have h3 := congrArg (fun F => F z u) (congrArg Prod.snd hP)
    simp only [Prod.snd_neg, DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul] at h3
    show slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ).2.2.2.1) z u = (0 : DifferentialForm (𝓡 3) Y 2) z u
    have h0 : (0 : DifferentialForm (𝓡 3) Y 2) z u = 0 := rfl
    rw [h0]
    linarith
  have n2 : slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ).2.2.1) = 0 := by
    ext z u
    have h1 := collar_dirac_minus_one h oY hmem z t u
    have h2 : HasDerivAt (fun r => slice r ψ.2.1 z u)
        (slice t (normal (DifferentialForm.exteriorDerivative ψ.2.1) +
          DifferentialForm.exteriorDerivative (normal ψ.2.1)) z u) t := by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply ψ.2.1 z t u
    have h4 := h2.unique h1
    have h3 := congrArg (fun F => F z u) (congrArg Prod.fst hQ)
    simp only [Prod.fst_neg, DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul] at h3
    show slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ).2.2.1) z u = (0 : DifferentialForm (𝓡 3) Y 1) z u
    have h0 : (0 : DifferentialForm (𝓡 3) Y 1) z u = 0 := rfl
    rw [h0]
    linarith
  have n4 : slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ).2.2.2.2) = 0 := by
    have hneg : -slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ).2.2.2.2) = 0 := by
      ext z u
      have h1 := collar_dirac_minus_three h oY hmem z t u
      have h4 := (dp_neg_deriv ψ.2.2.2.1 z t u).unique h1
      have h3 := congrArg (fun F => F z u) (congrArg Prod.snd hQ)
      show (-slice t (normal ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac ψ).2.2.2.2)) z u = (0 : DifferentialForm (𝓡 3) Y 3) z u
      have h0 : (0 : DifferentialForm (𝓡 3) Y 3) z u = 0 := rfl
      rw [h0]
      simp only [Prod.snd_neg, DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul] at h3 h4 ⊢
      linarith
    exact neg_eq_zero.mp hneg
  exact plus_apply_eq_zero_of_normal_slices h oY hDp t n1 n2 n3 n4 y

end DiracOfPairs

end Collar

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open DifferentialGeometry.Integral.Measure

namespace Collar

section EOSeries

open SpectralEta ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- Derivative of an even coefficient of the slices of any product pair. -/
theorem hasDerivAt_evenPair (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    (w₀ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0)
    (w₂ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2) (i : evenSigIdx h oY) (t : ℝ) :
    HasDerivAt (fun r => inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (slice r w₀, slice r w₂)))
      (inner ℝ (evenSigBasis h oY i) (evenFormToL2 h
        (slice t (normal (DifferentialForm.exteriorDerivative w₀)),
          slice t (normal (DifferentialForm.exteriorDerivative w₂) +
            DifferentialForm.exteriorDerivative (normal w₂))))) t := by
  have hbasis : evenSigBasis h oY i = evenFormToL2 h (evenSigForm h oY i) :=
    ((evenSigEigenvalue_spec h oY).1 i).symm
  have hpair : ∀ x : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2,
      inner ℝ (evenSigBasis h oY i) (evenFormToL2 h x) =
        metricFormL2Inner h (evenSigForm h oY i).1 x.1 +
          metricFormL2Inner h (evenSigForm h oY i).2 x.2 := by
    intro x
    rw [hbasis, inner_evenFormToL2]
  have hd0 : ∀ s ∈ (Set.univ : Set ℝ), ∀ y : Y, HasDerivAt
      (fun r => (slice r w₀ y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ))
      (slice s (normal (DifferentialForm.exteriorDerivative w₀)) y :
        EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] ℝ) s := fun s _ y =>
    hasDerivAt_slice_of_apply _ _ y s fun u => by
      have hu : u = ![] := funext fun i => Fin.elim0 i
      rw [hu]
      exact hasDerivAt_slice_zero w₀ y s
  have hd2 : ∀ s ∈ (Set.univ : Set ℝ), ∀ y : Y, HasDerivAt
      (fun r => (slice r w₂ y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ))
      (slice s (normal (DifferentialForm.exteriorDerivative w₂) +
        DifferentialForm.exteriorDerivative (normal w₂)) y :
          EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) s := fun s _ y =>
    hasDerivAt_slice_of_apply _ _ y s fun u => by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply w₂ y s u
  have e0 := hasDerivAt_metricFormL2Inner_slice h (evenSigForm h oY i).1 w₀ _ isOpen_univ hd0
    (Set.mem_univ t)
  have e2 := hasDerivAt_metricFormL2Inner_slice h (evenSigForm h oY i).2 w₂ _ isOpen_univ hd2
    (Set.mem_univ t)
  have hfun : (fun r => inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (slice r w₀, slice r w₂))) =
      fun r => metricFormL2Inner h (evenSigForm h oY i).1 (slice r w₀) +
        metricFormL2Inner h (evenSigForm h oY i).2 (slice r w₂) := funext fun r => hpair _
  rw [hfun, hpair]
  exact e0.add e2

/-- Derivative of an odd coefficient of the slices of any product pair. -/
theorem hasDerivAt_oddPair (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    (w₁ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1)
    (w₃ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3) (i : evenSigIdx h oY) (t : ℝ) :
    HasDerivAt (fun r => inner ℝ (evenSigBasis h oY i)
      (evenFormToL2 h ((evenOddStar h oY).symm (slice r w₁, -slice r w₃))))
      (inner ℝ (evenSigBasis h oY i) (evenFormToL2 h ((evenOddStar h oY).symm
        (slice t (normal (DifferentialForm.exteriorDerivative w₁) +
            DifferentialForm.exteriorDerivative (normal w₁)),
          -slice t (normal (DifferentialForm.exteriorDerivative w₃) +
            DifferentialForm.exteriorDerivative (normal w₃)))))) t := by
  have hd1 : ∀ s ∈ (Set.univ : Set ℝ), ∀ y : Y, HasDerivAt
      (fun r => (slice r w₁ y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ))
      (slice s (normal (DifferentialForm.exteriorDerivative w₁) +
        DifferentialForm.exteriorDerivative (normal w₁)) y :
          EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ) s := fun s _ y =>
    hasDerivAt_slice_of_apply _ _ y s fun u => by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply w₁ y s u
  have hd3 : ∀ s ∈ (Set.univ : Set ℝ), ∀ y : Y, HasDerivAt
      (fun r => (slice r w₃ y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ))
      (slice s (normal (DifferentialForm.exteriorDerivative w₃) +
        DifferentialForm.exteriorDerivative (normal w₃)) y :
          EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ) s := fun s _ y =>
    hasDerivAt_slice_of_apply _ _ y s fun u => by
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply w₃ y s u
  have e1 := hasDerivAt_metricFormL2Inner_slice h (evenOddStar h oY (evenSigForm h oY i)).1 w₁ _
    isOpen_univ hd1 (Set.mem_univ t)
  have e3 := hasDerivAt_metricFormL2Inner_slice h (evenOddStar h oY (evenSigForm h oY i)).2 w₃ _
    isOpen_univ hd3 (Set.mem_univ t)
  have hfun : (fun r => inner ℝ (evenSigBasis h oY i)
      (evenFormToL2 h ((evenOddStar h oY).symm (slice r w₁, -slice r w₃)))) = fun r =>
        metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY i)).1 (slice r w₁) -
          metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY i)).2 (slice r w₃) := by
    funext r
    rw [lm_odd_coeff]
    show _ + metricFormL2Inner h _ (-slice r w₃) = _
    rw [lm_neg]
    ring
  rw [hfun, lm_odd_coeff]
  refine (e1.sub e3).congr_deriv ?_
  show _ = _ + metricFormL2Inner h _ (-_)
  rw [lm_neg]
  ring

variable (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

/-- The four component mode series `(Σ aᵢ fᵢ, Σ bᵢ (⋆wᵢ), Σ aᵢ wᵢ, Σ bᵢ (⋆fᵢ))` of independent even
coefficients `aᵢ` and odd coefficients `bᵢ`. -/
def eoTuple {a b : evenSigIdx h oY → ℝ → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hra : CoeffRapid a (evenSigEigenvalue h oY) Set.univ) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hrb : CoeffRapid b (evenSigEigenvalue h oY) Set.univ) :
    DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 :=
  (modeSeriesForm h (fun i => (evenSigForm h oY i).1) (evenSigEigenvalue h oY)
      (jetPolyBounded_evenSig_fst h oY) a ha hra,
    modeSeriesForm h (fun i => (evenOddStar h oY (evenSigForm h oY i)).1) (evenSigEigenvalue h oY)
      (jetPolyBounded_oddSig_fst h oY) b hb hrb,
    modeSeriesForm h (fun i => (evenSigForm h oY i).2) (evenSigEigenvalue h oY)
      (jetPolyBounded_evenSig_snd h oY) a ha hra,
    modeSeriesForm h (fun i => (evenOddStar h oY (evenSigForm h oY i)).2) (evenSigEigenvalue h oY)
      (jetPolyBounded_oddSig_snd h oY) b hb hrb)

private theorem eo_summable {a : evenSigIdx h oY → ℝ → ℝ}
    (hra : CoeffRapid a (evenSigEigenvalue h oY) Set.univ) (s : ℝ) :
    Summable fun i => |a i s| := by
  obtain ⟨c, hc, hcb⟩ := hra 0 0 {s} isCompact_singleton (Set.subset_univ _)
  have hc' : Summable c := by simpa using hc
  refine Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => ?_) hc'
  have := hcb i s rfl
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  exact this

private theorem eo_le_one {k l : ℕ} (u : DifferentialForm (𝓡 3) Y k)
    (v : DifferentialForm (𝓡 3) Y l)
    (huv : metricFormL2Inner h u u + metricFormL2Inner h v v = 1) :
    metricFormL2Inner h u u ≤ 1 ∧ metricFormL2Inner h v v ≤ 1 := by
  have hu : 0 ≤ metricFormL2Inner h u u := by
    unfold metricFormL2Inner
    exact MeasureTheory.integral_nonneg fun y => metricExteriorInnerAt_self_nonneg h y _
  have hv : 0 ≤ metricFormL2Inner h v v := by
    unfold metricFormL2Inner
    exact MeasureTheory.integral_nonneg fun y => metricExteriorInnerAt_self_nonneg h y _
  constructor <;> linarith

open Classical in
private theorem eo_basis_inner (i j : evenSigIdx h oY) :
    inner ℝ (evenSigBasis h oY j) (evenSigBasis h oY i) = if i = j then 1 else 0 := by
  rw [orthonormal_iff_ite.mp (evenSigBasis h oY).orthonormal j i]
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

/-- **The even coefficients of the series are the `aᵢ`.** -/
theorem eoTuple_evenCoef {a b : evenSigIdx h oY → ℝ → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hra : CoeffRapid a (evenSigEigenvalue h oY) Set.univ) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hrb : CoeffRapid b (evenSigEigenvalue h oY) Set.univ) (j : evenSigIdx h oY) (s : ℝ) :
    inner ℝ (evenSigBasis h oY j) (evenFormToL2 h
      (slice s (eoTuple h oY ha hra hb hrb).1, slice s (eoTuple h oY ha hra hb hrb).2.2.1)) =
      a j s := by
  classical
  have := countable_evenSigIdx h oY
  have hbasis : ∀ i, evenSigBasis h oY i = evenFormToL2 h (evenSigForm h oY i) :=
    fun i => ((evenSigEigenvalue_spec h oY).1 i).symm
  have hnorm : ∀ i, metricFormL2Inner h (evenSigForm h oY i).1 (evenSigForm h oY i).1 +
      metricFormL2Inner h (evenSigForm h oY i).2 (evenSigForm h oY i).2 = 1 := by
    intro i
    rw [← inner_evenFormToL2, ← hbasis, real_inner_self_eq_norm_sq,
      (evenSigBasis h oY).orthonormal.norm_eq_one, one_pow]
  have hsa := eo_summable h oY hra s
  have hb1 : Summable fun i => |a i s| *
      (1 + metricFormL2Inner h (evenSigForm h oY i).1 (evenSigForm h oY i).1) :=
    (hsa.mul_left 2).of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (by
      linarith [(eo_le_one h _ _ (hnorm i)).1, (eo_le_one h _ _ (hnorm i)).2, hnorm i]))
      fun i => by
        have := (eo_le_one h _ _ (hnorm i)).1
        nlinarith [abs_nonneg (a i s)]
  have hb2 : Summable fun i => |a i s| *
      (1 + metricFormL2Inner h (evenSigForm h oY i).2 (evenSigForm h oY i).2) :=
    (hsa.mul_left 2).of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (by
      linarith [(eo_le_one h _ _ (hnorm i)).1, (eo_le_one h _ _ (hnorm i)).2, hnorm i]))
      fun i => by
        have := (eo_le_one h _ _ (hnorm i)).2
        nlinarith [abs_nonneg (a i s)]
  have h1 := hasSum_metricFormL2Inner_of_hasSum h (evenSigForm h oY j).1
    (fun i => (evenSigForm h oY i).1) (fun i => a i s) _
    (fun y => hasSum_slice_modeSeriesForm h _ _ (jetPolyBounded_evenSig_fst h oY) a ha hra s y) hb1
  have h2 := hasSum_metricFormL2Inner_of_hasSum h (evenSigForm h oY j).2
    (fun i => (evenSigForm h oY i).2) (fun i => a i s) _
    (fun y => hasSum_slice_modeSeriesForm h _ _ (jetPolyBounded_evenSig_snd h oY) a ha hra s y) hb2
  have h3 := h1.add h2
  have hδ : ∀ i, a i s * metricFormL2Inner h (evenSigForm h oY j).1 (evenSigForm h oY i).1 +
      a i s * metricFormL2Inner h (evenSigForm h oY j).2 (evenSigForm h oY i).2 =
        if i = j then a j s else 0 := by
    intro i
    rw [← mul_add, ← inner_evenFormToL2, ← hbasis, ← hbasis, eo_basis_inner]
    split_ifs with hij
    · subst hij
      ring
    · ring
  simp_rw [hδ] at h3
  rw [hbasis, inner_evenFormToL2]
  exact h3.unique (hasSum_ite_eq j (a j s))

/-- **The odd coefficients of the series are the `bᵢ`.** -/
theorem eoTuple_oddCoef {a b : evenSigIdx h oY → ℝ → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hra : CoeffRapid a (evenSigEigenvalue h oY) Set.univ) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hrb : CoeffRapid b (evenSigEigenvalue h oY) Set.univ) (j : evenSigIdx h oY) (s : ℝ) :
    inner ℝ (evenSigBasis h oY j) (evenFormToL2 h ((evenOddStar h oY).symm
      (slice s (eoTuple h oY ha hra hb hrb).2.1, slice s (eoTuple h oY ha hra hb hrb).2.2.2))) =
      b j s := by
  classical
  have := countable_evenSigIdx h oY
  have hbasis : ∀ i, evenSigBasis h oY i = evenFormToL2 h (evenSigForm h oY i) :=
    fun i => ((evenSigEigenvalue_spec h oY).1 i).symm
  have hSS : ∀ i, (evenOddStar h oY).symm (evenOddStar h oY (evenSigForm h oY i)) =
      evenSigForm h oY i := fun i => LinearEquiv.symm_apply_apply _ _
  have hcross : ∀ i j, metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY j)).1
        (evenOddStar h oY (evenSigForm h oY i)).1 +
      metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY j)).2
        (evenOddStar h oY (evenSigForm h oY i)).2 = if i = j then 1 else 0 := by
    intro i j
    rw [← lm_odd_coeff, hSS, ← hbasis, eo_basis_inner]
  have hnorm : ∀ i, metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY i)).1
        (evenOddStar h oY (evenSigForm h oY i)).1 +
      metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY i)).2
        (evenOddStar h oY (evenSigForm h oY i)).2 = 1 := by
    intro i
    rw [hcross]
    simp
  have hsb := eo_summable h oY hrb s
  have hb1 : Summable fun i => |b i s| *
      (1 + metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY i)).1
        (evenOddStar h oY (evenSigForm h oY i)).1) :=
    (hsb.mul_left 2).of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (by
      linarith [(eo_le_one h _ _ (hnorm i)).1, (eo_le_one h _ _ (hnorm i)).2, hnorm i]))
      fun i => by
        have := (eo_le_one h _ _ (hnorm i)).1
        nlinarith [abs_nonneg (b i s)]
  have hb2 : Summable fun i => |b i s| *
      (1 + metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY i)).2
        (evenOddStar h oY (evenSigForm h oY i)).2) :=
    (hsb.mul_left 2).of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (by
      linarith [(eo_le_one h _ _ (hnorm i)).1, (eo_le_one h _ _ (hnorm i)).2, hnorm i]))
      fun i => by
        have := (eo_le_one h _ _ (hnorm i)).2
        nlinarith [abs_nonneg (b i s)]
  have h1 := hasSum_metricFormL2Inner_of_hasSum h (evenOddStar h oY (evenSigForm h oY j)).1
    (fun i => (evenOddStar h oY (evenSigForm h oY i)).1) (fun i => b i s) _
    (fun y => hasSum_slice_modeSeriesForm h _ _ (jetPolyBounded_oddSig_fst h oY) b hb hrb s y) hb1
  have h2 := hasSum_metricFormL2Inner_of_hasSum h (evenOddStar h oY (evenSigForm h oY j)).2
    (fun i => (evenOddStar h oY (evenSigForm h oY i)).2) (fun i => b i s) _
    (fun y => hasSum_slice_modeSeriesForm h _ _ (jetPolyBounded_oddSig_snd h oY) b hb hrb s y) hb2
  have h3 := h1.add h2
  have hδ : ∀ i, b i s * metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY j)).1
        (evenOddStar h oY (evenSigForm h oY i)).1 +
      b i s * metricFormL2Inner h (evenOddStar h oY (evenSigForm h oY j)).2
        (evenOddStar h oY (evenSigForm h oY i)).2 = if i = j then b j s else 0 := by
    intro i
    rw [← mul_add, hcross]
    split_ifs with hij
    · subst hij
      ring
    · ring
  simp_rw [hδ] at h3
  rw [lm_odd_coeff]
  exact h3.unique (hasSum_ite_eq j (b j s))

private theorem eo_inner_smul (j : evenSigIdx h oY) (σ : ℝ)
    (v : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) :
    inner ℝ (evenSigBasis h oY j) (evenFormToL2 h (σ • v)) =
      σ * inner ℝ (evenSigBasis h oY j) (evenFormToL2 h v) :=
  (map_smul ((innerₛₗ ℝ (evenSigBasis h oY j)).comp (evenFormToL2 h)) σ v).trans (smul_eq_mul _ _)

/-- **The slice pairs of a product form with the series' slices solve `∂ₜ = σB`** at every time
where the coefficients solve `a' = σλa`, `b' = σλb`. -/
theorem eo_pairs {a b : evenSigIdx h oY → ℝ → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hra : CoeffRapid a (evenSigEigenvalue h oY) Set.univ) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hrb : CoeffRapid b (evenSigEigenvalue h oY) Set.univ)
    (Φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4)
    (hsl : ∀ r, slice r Φ.1 = slice r (eoTuple h oY ha hra hb hrb).1 ∧
      slice r Φ.2.1 = slice r (eoTuple h oY ha hra hb hrb).2.1 ∧
      slice r Φ.2.2.1 = slice r (eoTuple h oY ha hra hb hrb).2.2.1 ∧
      -slice r Φ.2.2.2.1 = slice r (eoTuple h oY ha hra hb hrb).2.2.2)
    (σ : ℝ) {t : ℝ}
    (hda : ∀ i, HasDerivAt (a i) (σ * evenSigEigenvalue h oY i * a i t) t)
    (hdb : ∀ i, HasDerivAt (b i) (σ * evenSigEigenvalue h oY i * b i t) t) :
    (slice t (normal (DifferentialForm.exteriorDerivative Φ.1)),
      slice t (normal (DifferentialForm.exteriorDerivative Φ.2.2.1) +
        DifferentialForm.exteriorDerivative (normal Φ.2.2.1))) =
      σ • evenSignatureOperator3 h oY (slice t Φ.1, slice t Φ.2.2.1) ∧
    (slice t (normal (DifferentialForm.exteriorDerivative Φ.2.1) +
        DifferentialForm.exteriorDerivative (normal Φ.2.1)),
      -slice t (normal (DifferentialForm.exteriorDerivative Φ.2.2.2.1) +
        DifferentialForm.exteriorDerivative (normal Φ.2.2.2.1))) =
      σ • oddSignatureOperator3 h oY (slice t Φ.2.1, -slice t Φ.2.2.2.1) := by
  have hev : ∀ j r, inner ℝ (evenSigBasis h oY j) (evenFormToL2 h (slice r Φ.1, slice r Φ.2.2.1)) =
      a j r := by
    intro j r
    rw [(hsl r).1, (hsl r).2.2.1]
    exact eoTuple_evenCoef h oY ha hra hb hrb j r
  have hod : ∀ j r, inner ℝ (evenSigBasis h oY j) (evenFormToL2 h
      ((evenOddStar h oY).symm (slice r Φ.2.1, -slice r Φ.2.2.2.1))) = b j r := by
    intro j r
    rw [(hsl r).2.1, (hsl r).2.2.2]
    exact eoTuple_oddCoef h oY ha hra hb hrb j r
  refine ⟨?_, ?_⟩
  · refine sub_eq_zero.mp (eq_zero_of_evenCoef_eq_zero h oY _ fun j => ?_)
    rw [map_sub, inner_sub_right, eo_inner_smul, lm_inner_basis_B, hev j t]
    have d1 := hasDerivAt_evenPair h oY Φ.1 Φ.2.2.1 j t
    have hfun : (fun r => inner ℝ (evenSigBasis h oY j)
        (evenFormToL2 h (slice r Φ.1, slice r Φ.2.2.1))) = a j := funext fun r => hev j r
    rw [hfun] at d1
    rw [d1.unique (hda j)]
    ring
  · apply (evenOddStar h oY).symm.injective
    refine sub_eq_zero.mp (eq_zero_of_evenCoef_eq_zero h oY _ fun j => ?_)
    have e1 : inner ℝ (evenSigBasis h oY j) (evenFormToL2 h ((evenOddStar h oY).symm
        (σ • oddSignatureOperator3 h oY (slice t Φ.2.1, -slice t Φ.2.2.2.1)))) =
        σ * (evenSigEigenvalue h oY j * b j t) := by
      rw [(evenOddStar h oY).symm.map_smul, eo_inner_smul,
        lm_odd_B h oY j (slice t Φ.2.1, -slice t Φ.2.2.2.1), hod j t]
    have d1 : HasDerivAt (b j) _ t := (hasDerivAt_oddPair h oY Φ.2.1 Φ.2.2.2.1 j t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => (hod j r).symm)
    have e2 := d1.unique (hdb j)
    rw [map_sub, inner_sub_right, e1, e2]
    ring

/-- **The `Ω⁺` mode series solves `D = 0`** at times where `a' = λa`, `b' = λb`. -/
theorem eoPlus_dirac_eq_zero {a b : evenSigIdx h oY → ℝ → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hra : CoeffRapid a (evenSigEigenvalue h oY) Set.univ) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hrb : CoeffRapid b (evenSigEigenvalue h oY) Set.univ) {t : ℝ}
    (hda : ∀ i, HasDerivAt (a i) (evenSigEigenvalue h oY i * a i t) t)
    (hdb : ∀ i, HasDerivAt (b i) (evenSigEigenvalue h oY i * b i t) t) (y : Y) :
    let D := (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
      (plusOfTuple h oY (eoTuple h oY ha hra hb hrb))
    D.1 (y, t) = 0 ∧ D.2.1 (y, t) = 0 ∧ D.2.2.1 (y, t) = 0 ∧ D.2.2.2.1 (y, t) = 0 ∧
      D.2.2.2.2 (y, t) = 0 := by
  have hn := normal_modeSeriesForm h _ _ (jetPolyBounded_oddSig_fst h oY) b hb hrb
  have hn2 := normal_modeSeriesForm h _ _ (jetPolyBounded_evenSig_snd h oY) a ha hra
  have hn3 := normal_modeSeriesForm h _ _ (jetPolyBounded_oddSig_snd h oY) b hb hrb
  have hsl := fun r => slices_plusOfTuple h oY (eoTuple h oY ha hra hb hrb) hn hn2 hn3 r
  obtain ⟨hP, hQ⟩ := eo_pairs h oY ha hra hb hrb _ hsl 1 (fun i => by rw [one_mul]; exact hda i)
    (fun i => by rw [one_mul]; exact hdb i)
  rw [one_smul] at hP hQ
  exact plus_dirac_apply_eq_zero_of_pairs h oY (plusOfTuple_mem_plus h oY _) t hP hQ y

/-- **The `Ω⁻` mode series solves `D = 0`** at times where `a' = -λa`, `b' = -λb`. -/
theorem eoMinus_dirac_eq_zero {a b : evenSigIdx h oY → ℝ → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hra : CoeffRapid a (evenSigEigenvalue h oY) Set.univ) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hrb : CoeffRapid b (evenSigEigenvalue h oY) Set.univ) {t : ℝ}
    (hda : ∀ i, HasDerivAt (a i) (-evenSigEigenvalue h oY i * a i t) t)
    (hdb : ∀ i, HasDerivAt (b i) (-evenSigEigenvalue h oY i * b i t) t) (y : Y) :
    let D := (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
      (minusOfTuple h oY (eoTuple h oY ha hra hb hrb))
    D.1 (y, t) = 0 ∧ D.2.1 (y, t) = 0 ∧ D.2.2.1 (y, t) = 0 ∧ D.2.2.2.1 (y, t) = 0 ∧
      D.2.2.2.2 (y, t) = 0 := by
  have hn := normal_modeSeriesForm h _ _ (jetPolyBounded_oddSig_fst h oY) b hb hrb
  have hn2 := normal_modeSeriesForm h _ _ (jetPolyBounded_evenSig_snd h oY) a ha hra
  have hn3 := normal_modeSeriesForm h _ _ (jetPolyBounded_oddSig_snd h oY) b hb hrb
  have hsl := fun r => slices_minusOfTuple h oY (eoTuple h oY ha hra hb hrb) hn hn2 hn3 r
  obtain ⟨hP, hQ⟩ := eo_pairs h oY ha hra hb hrb _ hsl (-1)
    (fun i => by rw [neg_one_mul]; exact hda i) (fun i => by rw [neg_one_mul]; exact hdb i)
  rw [neg_one_smul] at hP hQ
  exact minus_dirac_apply_eq_zero_of_pairs h oY (minusOfTuple_mem_minus h oY _) t hP hQ y

end EOSeries

end Collar

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

section CoefficientDecay

open SpectralEta ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

theorem evenCoef_iterate (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (i : evenSigIdx h oY)
    (x : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) (N : ℕ) :
    inner ℝ (evenSigBasis h oY i) (evenFormToL2 h ((evenSignatureOperator3 h oY)^[N] x)) =
      evenSigEigenvalue h oY i ^ N * inner ℝ (evenSigBasis h oY i) (evenFormToL2 h x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', lm_inner_basis_B, ih, pow_succ]
    ring

/-- **Coefficient bound from smoothness**: `|λᵢ|ᴺ |⟨ξᵢ, x⟩| ≤ ‖Bᴺ x‖`. -/
theorem abs_evenCoef_le (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (i : evenSigIdx h oY)
    (x : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) (N : ℕ) :
    |evenSigEigenvalue h oY i| ^ N * |inner ℝ (evenSigBasis h oY i) (evenFormToL2 h x)| ≤
      ‖evenFormToL2 h ((evenSignatureOperator3 h oY)^[N] x)‖ := by
  rw [← abs_pow, ← abs_mul, ← evenCoef_iterate]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(evenSigBasis h oY).orthonormal.norm_eq_one, one_mul]

private theorem cd_scalar_bound {l c₀ σ' K a : ℝ} {M N : ℕ} (hc₀ : 0 < c₀) (hl : c₀ ≤ l)
    (hN : (M : ℝ) + σ' ≤ N) (hci : l ^ N * a ≤ K) (ha : 0 ≤ a) :
    a * (1 + l) ^ M ≤ K * (1 / c₀ + 1) ^ M * c₀ ^ ((M : ℝ) - N + σ') * l ^ (-σ') := by
  have hlpos : 0 < l := lt_of_lt_of_le hc₀ hl
  have he0 : (M : ℝ) - N + σ' ≤ 0 := by linarith
  have h1 : 1 + l ≤ (1 / c₀ + 1) * l := by
    rw [add_mul, one_div, inv_mul_eq_div, one_mul]
    have : 1 ≤ l / c₀ := (one_le_div hc₀).mpr hl
    linarith
  have h2 : (1 + l) ^ M ≤ (1 / c₀ + 1) ^ M * l ^ M := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 M
  have h3 : (l : ℝ) ^ M = l ^ (-σ') * l ^ ((M : ℝ) - N + σ') * l ^ N := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hlpos, ← Real.rpow_add hlpos]
    congr 1
    ring
  have h4 : l ^ ((M : ℝ) - N + σ') ≤ c₀ ^ ((M : ℝ) - N + σ') :=
    Real.rpow_le_rpow_of_nonpos hc₀ hl he0
  have hlσ : 0 ≤ l ^ (-σ') := Real.rpow_nonneg hlpos.le _
  have hle : 0 ≤ l ^ ((M : ℝ) - N + σ') := Real.rpow_nonneg hlpos.le _
  have hD : 0 ≤ (1 / c₀ + 1) ^ M := by positivity
  have hK : 0 ≤ K := le_trans (by positivity) hci
  calc a * (1 + l) ^ M ≤ a * ((1 / c₀ + 1) ^ M * l ^ M) := mul_le_mul_of_nonneg_left h2 ha
    _ = (1 / c₀ + 1) ^ M * l ^ (-σ') * l ^ ((M : ℝ) - N + σ') * (l ^ N * a) := by rw [h3]; ring
    _ ≤ (1 / c₀ + 1) ^ M * l ^ (-σ') * c₀ ^ ((M : ℝ) - N + σ') * K := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) hci
          (by positivity) (by positivity)
    _ = K * (1 / c₀ + 1) ^ M * c₀ ^ ((M : ℝ) - N + σ') * l ^ (-σ') := by ring

/-- **Rapid decay of the coefficients of a smooth pair**: `Σᵢ |⟨ξᵢ, x⟩| (1 + |λᵢ|)ᴹ < ∞`. -/
theorem summable_evenCoef_mul_pow (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    (x : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) (M : ℕ) :
    Summable fun i => |inner ℝ (evenSigBasis h oY i) (evenFormToL2 h x)| *
      (1 + |evenSigEigenvalue h oY i|) ^ M := by
  classical
  obtain ⟨c₀, hc₀, hgap⟩ := (evenSigEigenvalue_spec h oY).2.2.2.1
  obtain ⟨σ', hσ', hsum⟩ := (evenSigEigenvalue_spec h oY).2.2.2.2
  have hN : (M : ℝ) + σ' ≤ ((M + ⌈σ'⌉₊ : ℕ) : ℝ) := by
    have := Nat.le_ceil σ'
    push_cast
    linarith
  have hZfin : {i | evenSigEigenvalue h oY i = 0}.Finite :=
    ((evenSigEigenvalue_spec h oY).2.2.1 0).subset fun i hi => by
      simp only [Set.mem_ofPred_eq] at hi ⊢
      rw [hi, abs_zero]
  have hg1 := hsum.mul_left (‖evenFormToL2 h ((evenSignatureOperator3 h oY)^[M + ⌈σ'⌉₊] x)‖ *
    (1 / c₀ + 1) ^ M * c₀ ^ ((M : ℝ) - ((M + ⌈σ'⌉₊ : ℕ) : ℝ) + σ'))
  have hg2 : Summable fun i => if evenSigEigenvalue h oY i = 0 then
      |inner ℝ (evenSigBasis h oY i) (evenFormToL2 h x)| *
        (1 + |evenSigEigenvalue h oY i|) ^ M else 0 := by
    refine summable_of_ne_finset_zero (s := hZfin.toFinset) fun i hi => ?_
    have : evenSigEigenvalue h oY i ≠ 0 := by
      intro h0
      exact hi (hZfin.mem_toFinset.mpr h0)
    exact ite_eq_right_of_eq_false _ _ (eq_false this)
  refine (hg1.add hg2).of_nonneg_of_le (fun i => by positivity) fun i => ?_
  by_cases h0 : evenSigEigenvalue h oY i = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
    have hn : 0 ≤ ‖evenFormToL2 h ((evenSignatureOperator3 h oY)^[M + ⌈σ'⌉₊] x)‖ *
        (1 / c₀ + 1) ^ M * c₀ ^ ((M : ℝ) - ((M + ⌈σ'⌉₊ : ℕ) : ℝ) + σ') *
        |evenSigEigenvalue h oY i| ^ (-σ') := by positivity
    linarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h0), add_zero]
    exact cd_scalar_bound hc₀ ((hgap i).resolve_left h0) hN
      (abs_evenCoef_le h oY i x _) (abs_nonneg _)

/-- **Rapid coefficients for cut-off exponentials**: `aᵢ(u) = cᵢ β(u) e^{κᵢ (u - u₀)}` with
`β = 0` on `u < u₀`, `κᵢ ≤ 0` when `cᵢ ≠ 0`, `|κᵢ| ≤ |λᵢ|` and `Σ |cᵢ| (1 + |λᵢ|)ᴺ < ∞` for
every `N`. -/
theorem coeffRapid_cutoff_exp (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (c κ : evenSigIdx h oY → ℝ) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) {u₀ : ℝ} (hβ0 : ∀ u, u < u₀ → β u = 0)
    (hκ : ∀ i, c i ≠ 0 → κ i ≤ 0) (hκl : ∀ i, |κ i| ≤ |evenSigEigenvalue h oY i|)
    (hc : ∀ N : ℕ, Summable fun i => |c i| * (1 + |evenSigEigenvalue h oY i|) ^ N) :
    CoeffRapid (fun i u => c i * (β u * Real.exp (κ i * (u - u₀)))) (evenSigEigenvalue h oY)
      Set.univ := by
  intro m N L hL _
  -- bounds for the derivatives of `β` on `L`
  have hcont : ∀ j : ℕ, Continuous fun u => ‖iteratedFDeriv ℝ j β u‖ := fun j =>
    (hβ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  choose Bj hBj using fun j : ℕ => (hL.exists_bound_of_continuousOn (hcont j).continuousOn)
  set B : ℝ := ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * |Bj j| with hBdef
  refine ⟨fun i => B * |c i| * (1 + |evenSigEigenvalue h oY i|) ^ m, ?_, fun i u hu => ?_⟩
  · have := (hc (m + N)).mul_left B
    refine this.congr fun i => ?_
    rw [pow_add]
    ring
  · have he : ContDiff ℝ ∞ fun u => Real.exp (κ i * (u - u₀)) :=
      Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    have hprod := norm_iteratedFDeriv_mul_le (N := ∞) hβ he u (n := m) (by exact_mod_cast le_top)
    have hconst : ‖iteratedFDeriv ℝ m (fun u => c i * (β u * Real.exp (κ i * (u - u₀)))) u‖ =
        |c i| * ‖iteratedFDeriv ℝ m (fun u => β u * Real.exp (κ i * (u - u₀))) u‖ := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      simp only [iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs]
    rw [hconst]
    have hl1 : 0 ≤ |evenSigEigenvalue h oY i| := abs_nonneg _
    by_cases hci : c i = 0
    · rw [hci, abs_zero, zero_mul]
      positivity
    have hκi := hκ i hci
    have key : ‖iteratedFDeriv ℝ m (fun u => β u * Real.exp (κ i * (u - u₀))) u‖ ≤
        B * (1 + |evenSigEigenvalue h oY i|) ^ m := by
      refine hprod.trans ?_
      rw [hBdef, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      -- the exponential factor
      have hexp : ‖iteratedFDeriv ℝ (m - j) (fun u => Real.exp (κ i * (u - u₀))) u‖ =
          |κ i| ^ (m - j) * Real.exp (κ i * (u - u₀)) := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        have hfun : (fun u => Real.exp (κ i * (u - u₀))) =
            fun u => Real.exp (-(κ i * u₀)) * Real.exp (κ i * u) := by
          funext u
          rw [← Real.exp_add]
          ring_nf
        rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
        simp only [Real.norm_eq_abs, abs_mul, abs_pow, Real.abs_exp]
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
        ring_nf
      rw [hexp]
      by_cases hu0 : u < u₀
      · have hz : iteratedFDeriv ℝ j β u = 0 := by
          have hev : β =ᶠ[nhds u] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (Iio_mem_nhds hu0) fun v hv => hβ0 v hv
          rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev j).eq_of_nhds]
          simp
        rw [hz, norm_zero, mul_zero, zero_mul]
        positivity
      · have hle : Real.exp (κ i * (u - u₀)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg hκi (by linarith [not_lt.mp hu0])
        have hBu : ‖iteratedFDeriv ℝ j β u‖ ≤ |Bj j| := by
          have := hBj j u hu
          rw [norm_norm] at this
          exact this.trans (le_abs_self _)
        have hκp : |κ i| ^ (m - j) ≤ (1 + |evenSigEigenvalue h oY i|) ^ m := by
          calc |κ i| ^ (m - j) ≤ (1 + |evenSigEigenvalue h oY i|) ^ (m - j) :=
                pow_le_pow_left₀ (abs_nonneg _) (by linarith [hκl i]) _
            _ ≤ (1 + |evenSigEigenvalue h oY i|) ^ m :=
                pow_le_pow_right₀ (by linarith) (Nat.sub_le m j)
        have hchoose : (0 : ℝ) ≤ m.choose j := by positivity
        have hE0 : 0 ≤ Real.exp (κ i * (u - u₀)) := (Real.exp_pos _).le
        calc (m.choose j : ℝ) * ‖iteratedFDeriv ℝ j β u‖ *
              (|κ i| ^ (m - j) * Real.exp (κ i * (u - u₀)))
            ≤ (m.choose j : ℝ) * |Bj j| * ((1 + |evenSigEigenvalue h oY i|) ^ m * 1) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hBu hchoose)
                (mul_le_mul hκp hle hE0 (by positivity)) (by positivity) (by positivity)
          _ = (m.choose j : ℝ) * |Bj j| * (1 + |evenSigEigenvalue h oY i|) ^ m := by ring
    calc |c i| * ‖iteratedFDeriv ℝ m (fun u => β u * Real.exp (κ i * (u - u₀))) u‖
        ≤ |c i| * (B * (1 + |evenSigEigenvalue h oY i|) ^ m) :=
          mul_le_mul_of_nonneg_left key (abs_nonneg _)
      _ = B * |c i| * (1 + |evenSigEigenvalue h oY i|) ^ m := by ring

end CoefficientDecay

end IndexTheory

end

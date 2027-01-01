import IndexTheory.Geometry.CollarDeltaLimitCore
import IndexTheory.Geometry.CollarPlusPairing
import IndexTheory.Geometry.CollarAPSCore

/-! # Reconstruction of collar coefficient pairings
The boundary spectral basis may use either orientation independently of the
orientation defining the chirality of the two collar forms.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar
open SpectralEta
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY oZ : ManifoldOrientation (𝓡 3) Y 3)
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "FormsC" => DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 4

private theorem coefficient_even
    {G : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hG : G ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oZ)).plus)
    (i : evenSigIdx h oY) (s : ℝ) :
    collarCoef h oZ G (evenModeTuple (evenSigForm h oY i)) s =
      2 * inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (slice s G.1, slice s G.2.2.1)) := by
  rw [collarCoef_eq_of_plus h oZ _ hG, ← (evenSigEigenvalue_spec h oY).1 i,
    inner_evenFormToL2]
  simp only [evenModeTuple, metricFormL2Inner_zero_left, add_zero, sub_zero]

/-- **Odd mode coefficients for the reversed orientation**: for `G ∈ Ω⁺` of the time-first
orientation of `−o_Y`, `collarCoef_{−o_Y} G (S ξᵢ odd) s = 2 ⟨ξᵢ, (oddPart_{o_Y} G)|_s⟩_{L²}`
(`S` the star identification of `o_Y`). -/
private theorem coefficient_odd
    {G : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hG : G ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oZ)).plus)
    (i : evenSigIdx h oY) (s : ℝ) :
    collarCoef h oZ G (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))) s =
      2 * inner ℝ (evenSigBasis h oY i)
        (evenFormToL2 h (slice s (oddPart h oY G).1, slice s (oddPart h oY G).2)) := by
  rw [collarCoef_eq_of_plus h oZ _ hG, ← evenOddStar_symm_slices_eq_oddPart,
    ← (evenSigEigenvalue_spec h oY).1 i, inner_evenFormToL2]
  generalize evenSigForm h oY i = ξ
  obtain ⟨a, c⟩ := ξ
  rw [evenOddStar_symm_apply, evenOddStar_apply]
  simp only [oddModeTuple, metricFormL2Inner_zero_left, zero_add, add_zero]
  have key : ∀ γ : DifferentialForm (𝓡 3) Y 3,
      metricFormL2Inner h a (metricHodgeStar3Three h oY γ) =
        metricFormL2Inner h (metricHodgeStar3Zero h oY a) γ := fun γ => by
    conv_rhs => rw [← metricHodgeStar3Zero_three h oY γ]
    simp only [metricFormL2Inner, metricExteriorInnerAt_metricHodgeStar3Zero]
  have h1 : metricFormL2Inner h a (metricHodgeStar3Three h oY (-slice s G.2.2.2.1)) =
      -metricFormL2Inner h (metricHodgeStar3Zero h oY a) (slice s G.2.2.2.1) := by
    rw [key, show -slice s G.2.2.2.1 = (-1 : ℝ) • slice s G.2.2.2.1 from (neg_one_smul ℝ _).symm,
      metricFormL2Inner_smul_right]
    ring
  have h2 : metricFormL2Inner h c (metricHodgeStar3One h oY (slice s G.2.1)) =
      metricFormL2Inner h (metricHodgeStar3Two h oY c) (slice s G.2.1) := by
    conv_rhs => rw [← metricHodgeStar3Two_one h oY (slice s G.2.1)]
    rw [metricFormL2Inner_metricHodgeStar3Two]
  rw [h1, h2]
  ring


omit [T2Space Y] [CompactSpace Y] in
private theorem form_neg_apply {k : ℕ} (α : DifferentialForm (𝓡 3) Y k) (y : Y) :
    (-α) y = -(α y) := by
  apply ContinuousAlternatingMap.ext
  intro v
  change (-1 : ℝ) * α y v = -(α y v)
  ring

/-- The spectral collar coefficient expansion recovers the actual pointwise pairing.
The spectrum orientation `oY` and product chirality orientation `oZ` are independent. -/
theorem hasSum_collarCoef_pairing {G H : FormsC}
    (hG : G ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oZ)).plus)
    (hH : H ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oZ)).plus)
    (y : Y) (s : ℝ) :
    HasSum (fun i =>
      (metricExteriorInnerAt h y ((evenSigForm h oY i).1 y) (slice s H.1 y) +
        metricExteriorInnerAt h y ((evenSigForm h oY i).2 y) (slice s H.2.2.1 y)) *
        collarCoef h oZ G (evenModeTuple (evenSigForm h oY i)) s +
      (metricExteriorInnerAt h y ((evenOddStar h oY (evenSigForm h oY i)).1 y) (slice s H.2.1 y) +
        metricExteriorInnerAt h y ((evenOddStar h oY (evenSigForm h oY i)).2 y)
          ((-slice s H.2.2.2.1) y)) *
        collarCoef h oZ G (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))) s)
      (tupleInnerAt (productMetric h) (y, s) G H) := by
  have he := (hasSum_evenCoef_pairing (h := h) (oY := oY) (slice s G.1, slice s G.2.2.1) y
    (slice s H.1 y) (slice s H.2.2.1 y)).mul_left 2
  have ho := (hasSum_oddCoef_pairing (h := h) (oY := oY) (slice s G.2.1, -slice s G.2.2.2.1) y
    (slice s H.2.1 y) ((-slice s H.2.2.2.1) y)).mul_left 2
  convert he.add ho using 1
  · funext i
    rw [coefficient_even h oY oZ hG i s, coefficient_odd h oY oZ hG i s,
      ← evenOddStar_symm_slices_eq_oddPart h oY G s]
    ring
  · rw [tupleInnerAt_plus_eq_slices h oZ hG hH]
    simp only [form_neg_apply, metricExteriorInnerAt_neg_neg]
    ring

section GeometricPairing
variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}
local notation "FormsM" => DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
  DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 × DifferentialForm 𝓘(ℝ, EM) M 4

omit [T2Space M] in
/-- A collar spectral sum evaluated on an actual Whitney form value equals its geometric pairing.
This applies to either chirality by using the corresponding orientation of the isometric neck. -/
theorem hasSum_collarCoef_formVec4 (hc : IsometricNeckOn c h oZ g o V)
    (hχV : tsupport χ ⊆ V) {Φ B : FormsM}
    (hΦ : Φ ∈ (signatureComplex4 g o).plus) (hB : B ∈ (signatureComplex4 g o).plus)
    {y : Y} {s : ℝ} (hpS : ((y,s) : Y × ℝ) ∈ c.source) (hpV : ((y,s) : Y × ℝ) ∈ V)
    (hχ1 : χ (y,s) = 1) :
    HasSum (fun i =>
      WY.pairCovec h (evenSigForm h oY i) y (extrEven WY WM c (y,s) (formVec4 WM B (c (y,s)))) *
        collarCoef h oZ (collarPullT c χ hχ Φ) (evenModeTuple (evenSigForm h oY i)) s +
      WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y
        (extrOdd WY WM c (y,s) (formVec4 WM B (c (y,s)))) *
        collarCoef h oZ (collarPullT c χ hχ Φ)
          (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))) s)
      (fibrePair4 WM g Φ (c (y,s)) (formVec4 WM B (c (y,s)))) := by
  have hG := collarPullT_mem_plus (hχ := hχ) hc hχV hΦ
  have hH := collarPullT_mem_plus (hχ := hχ) hc hχV hB
  have hs := hasSum_collarCoef_pairing h oY oZ hG hH y s
  convert hs using 1
  · funext i
    rw [pairCovec_extrEven_formVec4 WY WM (hχ := hχ) _ B hpS hχ1,
      oddPairCovec_extrOdd_formVec4 WY WM (hχ := hχ) _ B hpS hχ1]
    simp only [collarPullT, form_neg_apply]
  · rw [fibrePair4_formVec4 WM g,
      tupleInnerAt_collarPullT_collarPullT (hχ := hχ) hc Φ B hpS hpV hχ1]
    unfold tupleInnerAt
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (metricExteriorInnerAt_symm _ _ _ _) (metricExteriorInnerAt_symm _ _ _ _))
      (metricExteriorInnerAt_symm _ _ _ _)) (metricExteriorInnerAt_symm _ _ _ _))
      (metricExteriorInnerAt_symm _ _ _ _)

omit [T2Space M] in
/-- The actual squared APS value condition annihilates the corresponding collar coefficients.
The chirality orientation of the product neck need not be the spectral orientation. -/
theorem collarCoef_eq_zero_of_mem_apsSquaredDomain (hc : IsometricNeckOn c h oZ g o V)
    (hχV : tsupport χ ⊆ V) {Φ : FormsM} (hΦ : Φ ∈ (signatureComplex4 g o).plus)
    {Λ : Set ℝ} (hAPS : Φ ∈ apsSquaredDomain h oY c χ hχ Λ)
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
      DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3)
    (lam : ℝ) (hξ : IsBEigen h oY ξ lam) (hlam : lam ∈ Λ) :
    collarCoef h oZ (collarPullT c χ hχ Φ) ξ 0 = 0 := by
  have hG := collarPullT_mem_plus (hχ := hχ) hc hχV hΦ
  have hz := ((mem_apsSquaredDomain h oY c χ hχ Λ Φ).mp hAPS ξ lam hξ).1 hlam
  rw [pair4_comm] at hz
  rw [collarCoef_eq_of_plus h oZ ξ hG]
  have hz' : metricFormL2Inner h ξ.1 (slice 0 (collarPullT c χ hχ Φ).1) +
      metricFormL2Inner h ξ.2.1 (slice 0 (collarPullT c χ hχ Φ).2.1) +
      metricFormL2Inner h ξ.2.2.1 (slice 0 (collarPullT c χ hχ Φ).2.2.1) -
      metricFormL2Inner h ξ.2.2.2 (slice 0 (collarPullT c χ hχ Φ).2.2.2.1) = 0 := by
    simpa only [pair4, slices4, metricFormL2Inner_neg_right', sub_eq_add_neg] using hz
  rw [hz', mul_zero]

end GeometricPairing
end IndexTheory.Collar

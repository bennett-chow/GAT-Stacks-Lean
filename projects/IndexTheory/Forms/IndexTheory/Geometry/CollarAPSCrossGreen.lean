import IndexTheory.Geometry.CompactAPSEnergy

/-!
# Green pairings for complementary APS domains

The same tangential spectral cut and its complement make the boundary pairings vanish.
The normal condition on the squared domain gives the complementary first-order condition
on the Dirac image. In particular the plus cutoff includes zero, while the minus cutoff
does not.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace IndexTheory.Collar
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

local notation "FormsY" => DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
  DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3
local notation "FormsC" => DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 4

/-- The degree-reversing boundary Hodge star is self-adjoint in the full boundary pairing. -/
theorem pair4_starSwap_left (A B : FormsY) :
    pair4 h (starSwap h oY A) B = pair4 h A (starSwap h oY B) := by
  simp only [pair4, starSwap, metricFormL2Inner_star3Zero, metricFormL2Inner_star3One,
    metricFormL2Inner_star3Two, metricFormL2Inner_star3Three]
  ring

omit [CompactSpace Y] in
/-- On positive chirality, tangential and normal boundary values differ by the boundary star. -/
theorem slices4_eq_starSwap_normals4_of_plus {Φ : FormsC}
    (hΦ : Φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus) (t : ℝ) :
    slices4 t Φ = starSwap h oY (normals4 t Φ) := by
  obtain ⟨a, b, c, e, f⟩ := Φ
  obtain ⟨hA, hB, hC, hD, -⟩ := (mem_signatureComplex4_plus _ _ a b c e f).mp hΦ
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change slice t a = metricHodgeStar3Three h oY (-slice t (normal f))
    rw [← hA, slice_neg, slice_hodgeStarFourForm_product, map_neg]
  · change slice t b = metricHodgeStar3Two h oY (slice t (normal e))
    rw [← hB, slice_hodgeStarThreeForm_product]
  · change slice t c = metricHodgeStar3One h oY (slice t (normal c))
    conv_lhs => rw [← hC]
    rw [slice_hodgeStarTwoForm_product]
  · change -slice t e = metricHodgeStar3Zero h oY (slice t (normal b))
    rw [← hD, slice_neg, neg_neg, slice_hodgeStarOneForm_product]

omit [CompactSpace Y] in
/-- On negative chirality, the boundary star relation has the opposite sign. -/
theorem slices4_eq_neg_starSwap_normals4_of_minus {Φ : FormsC}
    (hΦ : Φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus) (t : ℝ) :
    slices4 t Φ = -starSwap h oY (normals4 t Φ) := by
  obtain ⟨a, b, c, e, f⟩ := Φ
  obtain ⟨hA, hB, hC, hD, -⟩ := (mem_signatureComplex4_minus _ _ a b c e f).mp hΦ
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change slice t a = -metricHodgeStar3Three h oY (-slice t (normal f))
    have ha : a = metricHodgeStarFourForm (productMetric h) (timeFirstOrientation h oY) f :=
      (neg_inj.mp hA).symm
    rw [ha, slice_hodgeStarFourForm_product, map_neg, neg_neg]
  · change slice t b = -metricHodgeStar3Two h oY (slice t (normal e))
    have hb : b = -metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h oY) e := by
      rw [hB, neg_neg]
    rw [hb, slice_neg, slice_hodgeStarThreeForm_product]
  · change slice t c = -metricHodgeStar3One h oY (slice t (normal c))
    have hc : c = -metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h oY) c := by
      rw [hC, neg_neg]
    conv_lhs => rw [hc]
    rw [slice_neg, slice_hodgeStarTwoForm_product]
  · change -slice t e = -metricHodgeStar3Zero h oY (slice t (normal b))
    have he : e = metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h oY) b :=
      (neg_inj.mp hD).symm
    rw [he, slice_hodgeStarOneForm_product]

private theorem pair4_neg_left (A B : FormsY) : pair4 h (-A) B = -pair4 h A B := by
  rw [← neg_one_smul ℝ A, pair4_smul_left, neg_one_mul]

private theorem normal_modes_of_slice_modes (Λ : Set ℝ) {Φ : FormsC} (t : ℝ)
    (hΦ : Φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus ∨
      Φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus)
    (hA : ∀ ξ lam, IsBEigen h oY ξ lam → lam ∈ Λ → pair4 h (slices4 t Φ) ξ = 0) :
    ∀ ξ lam, IsBEigen h oY ξ lam → lam ∈ Λ → pair4 h ξ (normals4 t Φ) = 0 := by
  intro ξ lam hξ hΛ
  have hz := hA (starSwap h oY ξ) lam (isBEigen_starSwap hξ) hΛ
  rcases hΦ with hp | hm
  · rw [slices4_eq_starSwap_normals4_of_plus h oY hp, pair4_starSwap_left,
      starSwap_starSwap, pair4_comm] at hz
    exact hz
  · rw [slices4_eq_neg_starSwap_normals4_of_minus h oY hm, pair4_neg_left,
      pair4_starSwap_left, starSwap_starSwap, neg_eq_zero, pair4_comm] at hz
    exact hz

private theorem slice_modes_of_normal_modes (Λ : Set ℝ) {Φ : FormsC} (t : ℝ)
    (hΦ : Φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus ∨
      Φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus)
    (hA : ∀ ξ lam, IsBEigen h oY ξ lam → lam ∈ Λ → pair4 h ξ (normals4 t Φ) = 0) :
    ∀ ξ lam, IsBEigen h oY ξ lam → lam ∈ Λ → pair4 h (slices4 t Φ) ξ = 0 := by
  intro ξ lam hξ hΛ
  have hz := hA (starSwap h oY ξ) lam (isBEigen_starSwap hξ) hΛ
  rcases hΦ with hp | hm
  · rw [slices4_eq_starSwap_normals4_of_plus h oY hp, pair4_starSwap_left, pair4_comm]
    exact hz
  · rw [slices4_eq_neg_starSwap_normals4_of_minus h oY hm, pair4_neg_left,
      pair4_starSwap_left, pair4_comm, hz, neg_zero]

private theorem boundary_integral_zero_of_complementary_slice_modes
    (Λ : Set ℝ) {Φ Ψ : FormsC} (t : ℝ)
    (hΦ : Φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus ∨
      Φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus)
    (hΨ : Ψ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus ∨
      Ψ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus)
    (hA : ∀ ξ lam, IsBEigen h oY ξ lam → lam ∈ Λ → pair4 h (slices4 t Φ) ξ = 0)
    (hB : ∀ ξ lam, IsBEigen h oY ξ lam → lam ∉ Λ → pair4 h (slices4 t Ψ) ξ = 0) :
    integralTopForm h oY (slice t (diracBoundaryForm (productMetric h)
      (timeFirstOrientation h oY) Φ Ψ)) = 0 := by
  have hB' := normal_modes_of_slice_modes h oY Λᶜ t hΨ hB
  have hA' := normal_modes_of_slice_modes h oY Λ t hΦ hA
  have hz₁ := pair4_eq_zero_of_complementary_modes h oY Λ _ _ hA hB'
  have hz₂ := pair4_eq_zero_of_complementary_modes h oY Λᶜ _ _ hB
    (fun ξ lam hξ hlam => hA' ξ lam hξ (by simpa using hlam))
  rw [integralTopForm_slice_diracBoundaryForm]
  change slicePairing h Φ Ψ t - slicePairing h Ψ Φ t = 0
  rw [slicePairing_eq_pair4, slicePairing_eq_pair4, hz₁, hz₂, sub_self]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
  (c : PartialDiffeomorph (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  (χ : C^∞⟮ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯)
  (hχ : tsupport χ ⊆ c.source)

local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem green_of_complementary_modes
    {K : Set M} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    (hχ1 : ∀ y, χ (y, 0) = 1)
    {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    (Λ : Set ℝ) (Φ Ψ : FormsM)
    (hΦ : Φ ∈ (signatureComplex4 g o).plus ∨ Φ ∈ (signatureComplex4 g o).minus)
    (hΨ : Ψ ∈ (signatureComplex4 g o).plus ∨ Ψ ∈ (signatureComplex4 g o).minus)
    (hA : ∀ ξ lam, IsBEigen h oY ξ lam → lam ∈ Λ →
      pair4 h (slices4 0 (collarPullT c χ hχ Φ)) ξ = 0)
    (hB : ∀ ξ lam, IsBEigen h oY ξ lam → lam ∉ Λ →
      pair4 h (slices4 0 (collarPullT c χ hχ Ψ)) ξ = 0) :
    ∫ x in K, tupleInnerAt g x ((signatureComplex4 g o).dirac Φ) Ψ
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g =
      ∫ x in K, tupleInnerAt g x Φ ((signatureComplex4 g o).dirac Ψ)
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g := by
  have hp (α : FormsM)
      (hα : α ∈ (signatureComplex4 g o).plus ∨ α ∈ (signatureComplex4 g o).minus) :
      collarPullT c χ hχ α ∈
          (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus ∨
        collarPullT c χ hχ α ∈
          (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus := by
    rcases hα with hα | hα
    · exact Or.inl (collarPullT_mem_plus hc hχV hα)
    · exact Or.inr (collarPullT_mem_minus hc hχV hα)
  have hz := boundary_integral_zero_of_complementary_slice_modes h oY Λ 0
    (hp Φ hΦ) (hp Ψ hΨ) hA hB
  have hg := setIntegral_dirac_green_collar hK g o h oY c hε hsrc hside hfr
    χ hχ hχ1 hc hχV Φ Ψ
  rw [hz] at hg
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hint (α β : FormsM) : IntegrableOn (fun x => tupleInnerAt g x α β) K
      (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) :=
    (continuous_tupleInnerAt_of_smooth α β).continuousOn.integrableOn_compact hK
  rwa [integral_sub (hint _ _) (hint _ _), sub_eq_zero] at hg

/-- The first-order Green pairing between opposite chiralities in complementary squared APS
 domains. For the positive cutoff `Ici 0`, the negative cutoff is `Iio 0`. -/
theorem setIntegral_dirac_symmetric_of_complementary_apsSquaredDomains
    {K : Set M} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    (hχ1 : ∀ y, χ (y, 0) = 1)
    {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    (Λ : Set ℝ) (Φ Ψ : FormsM)
    (hΦ : Φ ∈ (signatureComplex4 g o).plus) (hΨ : Ψ ∈ (signatureComplex4 g o).minus)
    (hA : Φ ∈ apsSquaredDomain h oY c χ hχ Λ)
    (hB : Ψ ∈ apsSquaredDomain h oY c χ hχ Λᶜ) :
    ∫ x in K, tupleInnerAt g x ((signatureComplex4 g o).dirac Φ) Ψ
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g =
      ∫ x in K, tupleInnerAt g x Φ ((signatureComplex4 g o).dirac Ψ)
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g := by
  apply green_of_complementary_modes h oY g o c χ hχ hK hε hsrc hside hfr
    hχ1 hc hχV Λ Φ Ψ (Or.inl hΦ) (Or.inr hΨ)
  · intro ξ lam hξ hΛ
    exact ((mem_apsSquaredDomain h oY c χ hχ Λ Φ).mp hA ξ lam hξ).1 hΛ
  · intro ξ lam hξ hΛ
    exact ((mem_apsSquaredDomain h oY c χ hχ Λᶜ Ψ).mp hB ξ lam hξ).1 hΛ

omit [CompactSpace Y] [T2Space M] [SigmaCompactSpace M] in
private theorem normals4_dirac_pull_eq
    {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {U : Set (Y × ℝ)} (hU : IsOpen U)
    (hboundary : ∀ y, (y, 0) ∈ U) (hχU : ∀ p ∈ U, χ p = 1) (Φ : FormsM) :
    normals4 0 ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
      (collarPullT c χ hχ Φ)) = normals4 0 (collarPullT c χ hχ ((signatureComplex4 g o).dirac Φ)) := by
  have hUS : U ⊆ c.source := by
    intro p hp
    apply hχ
    apply subset_tsupport χ
    change χ p ≠ 0
    rw [hχU p hp]
    exact one_ne_zero
  have hz : TupleVanishesOn
      (((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
        (collarPullT c χ hχ Φ)) - collarPullT c χ hχ ((signatureComplex4 g o).dirac Φ))
      {p | p.2 = 0} := by
    intro p hp
    change p.2 = 0 at hp
    have hpU : p ∈ U := by simpa only [← hp, Prod.mk.eta] using hboundary p.1
    exact dirac_collarPullT_apply hc hχV hU hUS hχU Φ hpU p rfl
  have he := (slices4_normals4_eq_zero_of_vanishes hz).2
  have hn (α β : FormsC) : normals4 0 (α - β) = normals4 0 α - normals4 0 β := by
    simp [normals4, sub_eq_add_neg, normal_add, normal_neg, slice_add, slice_neg]
    exact add_comm _ _
  rwa [hn, sub_eq_zero] at he

/-- The cross Green identity on the Dirac images of opposite squared APS domains. The
 cutoff is one near the boundary, so the normal boundary condition uses the actual Dirac
 operator. This is the identity needed to pair nonzero squared-operator eigenspaces. -/
theorem setIntegral_dirac_sq_cross_of_complementary_apsSquaredDomains
    {K : Set M} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {U : Set (Y × ℝ)} (hU : IsOpen U)
    (hboundary : ∀ y, (y, 0) ∈ U) (hχU : ∀ p ∈ U, χ p = 1)
    (Λ : Set ℝ) (Φ Ψ : FormsM)
    (hΦ : Φ ∈ (signatureComplex4 g o).plus) (hΨ : Ψ ∈ (signatureComplex4 g o).minus)
    (hA : Φ ∈ apsSquaredDomain h oY c χ hχ Λ)
    (hB : Ψ ∈ apsSquaredDomain h oY c χ hχ Λᶜ) :
    ∫ x in K, tupleInnerAt g x ((signatureComplex4 g o).dirac
        ((signatureComplex4 g o).dirac Φ)) ((signatureComplex4 g o).dirac Ψ)
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g =
      ∫ x in K, tupleInnerAt g x ((signatureComplex4 g o).dirac Φ)
        ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Ψ))
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g := by
  have hχ1 (y : Y) : χ (y, 0) = 1 := hχU _ (hboundary y)
  have hDΦ := (signatureComplex4 g o).dirac_mem_minus hΦ
  have hDΨ := (signatureComplex4 g o).dirac_mem_plus hΨ
  apply green_of_complementary_modes h oY g o c χ hχ hK hε hsrc hside hfr
    hχ1 hc hχV Λᶜ _ _ (Or.inr hDΦ) (Or.inl hDΨ)
  · apply slice_modes_of_normal_modes h oY Λᶜ 0
      (Or.inr (collarPullT_mem_minus hc hχV hDΦ))
    intro ξ lam hξ hΛ
    rw [← normals4_dirac_pull_eq h oY g o c χ hχ hc hχV hU hboundary hχU Φ]
    exact ((mem_apsSquaredDomain h oY c χ hχ Λ Φ).mp hA ξ lam hξ).2 hΛ
  · simp only [mem_compl_iff, not_not]
    apply slice_modes_of_normal_modes h oY Λ 0
      (Or.inl (collarPullT_mem_plus hc hχV hDΨ))
    intro ξ lam hξ hΛ
    rw [← normals4_dirac_pull_eq h oY g o c χ hχ hc hχV hU hboundary hχU Ψ]
    exact ((mem_apsSquaredDomain h oY c χ hχ Λᶜ Ψ).mp hB ξ lam hξ).2 (by simpa using hΛ)

end IndexTheory.Collar

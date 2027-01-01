import IndexTheory.Geometry.CollarAPSCore
import IndexTheory.Geometry.CollarAPSGreen
import IndexTheory.Geometry.CompactCollarGreen

/-!
# The energy identity on the smooth squared APS domain

Complementary spectral boundary conditions, a cutoff equal to one near the boundary, and
an actual orientation-preserving product neck give the Green energy identity on the same
compact domain used by the Whitney graph core.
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

local notation "FormsC" => DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 4

private theorem boundaryForm_integral_congr_right (α β β' : FormsC) {t : ℝ}
    (hβ : TupleVanishesOn (β - β') {p | p.2 = t}) :
    integralTopForm h oY (slice t (diracBoundaryForm (productMetric h) (timeFirstOrientation h oY) α β)) =
      integralTopForm h oY (slice t (diracBoundaryForm (productMetric h)
        (timeFirstOrientation h oY) α β')) := by
  have hs : slices4 t (β - β') = slices4 t β - slices4 t β' := by
    simp [slices4, sub_eq_add_neg, slice_add, slice_neg]
    exact add_comm _ _
  have hn : normals4 t (β - β') = normals4 t β - normals4 t β' := by
    simp [normals4, sub_eq_add_neg, normal_add, normal_neg, slice_add, slice_neg]
    exact add_comm _ _
  have hz := slices4_normals4_eq_zero_of_vanishes hβ
  rw [hs, sub_eq_zero] at hz
  rw [hn, sub_eq_zero] at hz
  rw [integralTopForm_slice_diracBoundaryForm, integralTopForm_slice_diracBoundaryForm]
  change slicePairing h α β t - slicePairing h β α t =
    slicePairing h α β' t - slicePairing h β' α t
  simp only [slicePairing_eq_pair4, hz.1, hz.2]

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

omit [CompactSpace Y] [T2Space M] [SigmaCompactSpace M] in
private theorem pull_mem_minus {V : Set (Y × ℝ)}
    (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {Φ : FormsM} (hΦ : Φ ∈ (signatureComplex4 g o).minus) :
    collarPullT c χ hχ Φ ∈
      (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus := by
  have hn {k : ℕ} (a : DifferentialForm (𝓡 4) M k) :
      collarPull c χ hχ (-a) = -collarPull c χ hχ a :=
    (collarPullLinear c χ hχ k).map_neg a
  obtain ⟨a, b, e, f, k⟩ := Φ
  rw [mem_signatureComplex4_minus] at hΦ ⊢
  obtain ⟨h0, h1, h2, h3, h4⟩ := hΦ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show -metricHodgeStarFourForm _ _ (collarPull c χ hχ k) = -collarPull c χ hχ a
    rw [← collarPull_hodgeStarFourForm hc hχV, ← hn, h0, hn]
  · show metricHodgeStarThreeForm _ _ (collarPull c χ hχ f) = -collarPull c χ hχ b
    rw [← collarPull_hodgeStarThreeForm hc hχV, h1, hn]
  · show metricHodgeStarTwoForm _ _ (collarPull c χ hχ e) = -collarPull c χ hχ e
    rw [← collarPull_hodgeStarTwoForm hc hχV, h2, hn]
  · show -metricHodgeStarOneForm _ _ (collarPull c χ hχ b) = -collarPull c χ hχ f
    rw [← collarPull_hodgeStarOneForm hc hχV, ← hn, h3, hn]
  · show -metricHodgeStarZeroForm4 _ _ (collarPull c χ hχ a) = -collarPull c χ hχ k
    rw [← collarPull_hodgeStarZeroForm4 hc hχV, ← hn, h4, hn]

/-- Green energy for either chirality on the actual smooth squared APS domain.
The boundary cutoff is one on an open neighborhood, so the normal derivative condition is
that of the actual operator rather than an artificial cutoff derivative. -/
theorem setIntegral_dirac_energy_of_apsSquaredDomain
    {K : Set M} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {U : Set (Y × ℝ)} (hU : IsOpen U)
    (hboundary : ∀ y, (y, 0) ∈ U) (hχU : ∀ p ∈ U, χ p = 1)
    (Λ : Set ℝ) (Φ : FormsM)
    (hΦ : Φ ∈ (signatureComplex4 g o).plus ∨ Φ ∈ (signatureComplex4 g o).minus)
    (hAPS : Φ ∈ apsSquaredDomain h oY c χ hχ Λ) :
    ∫ x in K, tupleInnerAt g x ((signatureComplex4 g o).dirac Φ)
        ((signatureComplex4 g o).dirac Φ) ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g =
      ∫ x in K, tupleInnerAt g x Φ ((signatureComplex4 g o).dirac
        ((signatureComplex4 g o).dirac Φ)) ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g := by
  have hUS : U ⊆ c.source := by
    intro p hp
    apply hχ
    apply subset_tsupport χ
    change χ p ≠ 0
    rw [hχU p hp]
    exact one_ne_zero
  have hχ1 (y : Y) : χ (y, 0) = 1 := hχU _ (hboundary y)
  have hp : collarPullT c χ hχ Φ ∈
        (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus ∨
      collarPullT c χ hχ Φ ∈
        (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus := by
    rcases hΦ with hp | hm
    · exact Or.inl (collarPullT_mem_plus hc hχV hp)
    · exact Or.inr (pull_mem_minus h oY g o c χ hχ hc hχV hm)
  have ha := (mem_apsSquaredDomain h oY c χ hχ Λ Φ).mp hAPS
  have hz := integralTopForm_slice_diracBoundaryForm_eq_zero h oY Λ (collarPullT c χ hχ Φ) 0 hp
    (fun ξ lam hξ => (ha ξ lam hξ).1) (fun ξ lam hξ => (ha ξ lam hξ).2)
  have hdiff : TupleVanishesOn
      (((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
        (collarPullT c χ hχ Φ)) - collarPullT c χ hχ ((signatureComplex4 g o).dirac Φ))
      {p | p.2 = 0} := by
    intro p hp
    change p.2 = 0 at hp
    have hpU : p ∈ U := by simpa only [← hp, Prod.mk.eta] using hboundary p.1
    exact dirac_collarPullT_apply hc hχV hU hUS hχU Φ hpU p rfl
  have hgreen := setIntegral_dirac_green_collar hK g o h oY c hε hsrc hside hfr
    χ hχ hχ1 hc hχV Φ ((signatureComplex4 g o).dirac Φ)
  rw [← boundaryForm_integral_congr_right h oY _ _ _ hdiff, hz] at hgreen
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hint (α β : FormsM) : IntegrableOn (fun x => tupleInnerAt g x α β) K
      (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) :=
    (continuous_tupleInnerAt_of_smooth α β).continuousOn.integrableOn_compact hK
  rw [integral_sub (hint _ _) (hint _ _), sub_eq_zero] at hgreen
  exact hgreen

end IndexTheory.Collar

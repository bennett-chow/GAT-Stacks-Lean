import IndexTheory.Geometry.APSGraphDiracCross
import IndexTheory.Geometry.APSCoreSeparation
import IndexTheory.Geometry.ClosedSignatureGraphWeak

/-! # Nonzero squared APS eigenvectors are detected by the complementary Dirac core -/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction InnerProductSpace
namespace IndexTheory.Collar

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M)
  (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)

local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4
local notation "Sections" => K →ᵇ Whitney.FormFibre4 W.n
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "μM" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g
local notation "μK" => Measure.comap (Subtype.val : K → M) μM
private local instance : IsFiniteMeasure μK := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let := IsFiniteMeasureOnCompacts.comap' μM
    (continuous_subtype_val : Continuous (Subtype.val : K → M))
    (MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet)
  infer_instance
private local instance annDiracFinDimAlt (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite
private local instance annDiracFinDimFibre (n : ℕ) : FiniteDimensional ℝ (Whitney.FormFibre4 n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))
local notation "hP" => posPairing_augPair W g (continuous_subtype_val : Continuous (Subtype.val : K → M))
local notation "J" => LeviL2.toLpB hP μK
local notation "H" => Lp (FibreTransport.Fib (Whitney.FormFibre4 W.n)) 2 μK

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
  (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
  (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
  (χ : C^∞⟮ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯)
  (hχ : tsupport χ ⊆ c.source)
  {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
  {U : Set (Y × ℝ)} (hU : IsOpen U)
  (hboundary : ∀ y, (y, 0) ∈ U) (hχU : ∀ p ∈ U, χ p = 1)


include hε hsrc hside hfr hc hχV hU hboundary hχU in
/-- A nonzero squared-Dirac eigenvector in the plus APS graph is detected by applying
Dirac and testing against the complementary smooth APS core. -/
theorem eq_zero_of_dirac_orthogonal_apsMinusCore
    (Dplus : ((((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)).map (squaredSignatureGraph W K g o))).topologicalClosure →L[ℝ] H)
  (Dminus : ((((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)).map (squaredSignatureGraph W K g o))).topologicalClosure →L[ℝ] H)
  (hDplus : ∀ Φ : ↥((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)),
    Dplus ⟨squaredSignatureGraph W K g o Φ,
      ((((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)).map (squaredSignatureGraph W K g o))).le_topologicalClosure ⟨Φ, Φ.property, rfl⟩⟩ =
      J (W.formRestriction4 K ((signatureComplex4 g o).dirac Φ)))
  (hDminus : ∀ Φ : ↥((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)),
    Dminus ⟨squaredSignatureGraph W K g o Φ,
      ((((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)).map (squaredSignatureGraph W K g o))).le_topologicalClosure ⟨Φ, Φ.property, rfl⟩⟩ =
      J (W.formRestriction4 K ((signatureComplex4 g o).dirac Φ)))

    (p : ((((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)).map (squaredSignatureGraph W K g o))).topologicalClosure) {ell : ℝ} (hell : ell ≠ 0)
    (hpell : p.val.2 = ell • p.val.1)
    (horth : ∀ q ∈ (((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)).map (squaredSignatureGraph W K g o)), ⟪Dplus p, J q.1⟫_ℝ = 0) : p.val.1 = 0 := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hd := closure_interior_productNeckDomain c hε hsrc hK.isClosed hside hfr
  apply eq_zero_of_plus_interior_tests W K g o p.val.1 (by rw [hd])
  · intro x
    obtain ⟨Φ, hΦ, hx⟩ := exists_form_value_of_mem_squaredGraphClosure W K g o
      ((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)) p.property x
    exact ⟨Φ, hΦ.1, hx⟩
  · intro Ψ hΨ F hF hFK hΨF
    have hs (y : Y) : (y, (0 : ℝ)) ∈ c.source := hsrc ⟨mem_univ _, by constructor <;> linarith⟩
    have hb (y : Y) : c (y, 0) ∉ F := by
      have hy : c (y, 0) ∈ frontier K := by
        rw [frontier_productNeckDomain c hε hsrc hK.isClosed hside hfr]
        exact ⟨y, rfl⟩
      exact fun hyF => hy.2 (hFK hyF)
    let D := (signatureComplex4 g o).dirac
    have hDΨ : D Ψ ∈ (signatureComplex4 g o).minus :=
      (signatureComplex4 g o).dirac_mem_minus hΨ
    have hDΨF : TupleVanishesOn (D Ψ) Fᶜ := hΨF.dirac g o hF.isClosed.isOpen_compl
    have hAPS := mem_apsSquaredDomain_of_support h oY c χ hχ (Iio 0)
      (D Ψ) hF.isClosed hDΨF hs hb
    let q : ((((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)).map (squaredSignatureGraph W K g o))).topologicalClosure := ⟨squaredSignatureGraph W K g o (D Ψ),
      ((((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)).map (squaredSignatureGraph W K g o))).le_topologicalClosure ⟨D Ψ, ⟨hDΨ, hAPS⟩, rfl⟩⟩
    have hqD : Dminus q = J (W.formRestriction4 K (D (D Ψ))) :=
      hDminus ⟨D Ψ, hDΨ, hAPS⟩
    have hqorth : ⟪Dplus p, J q.val.1⟫_ℝ = 0 :=
      horth q.val ⟨D Ψ, ⟨hDΨ, hAPS⟩, rfl⟩
    have hg := (diracExtensions_green W K g o h oY c hε hsrc hside hfr χ hχ
      hc hχV hU hboundary hχU Dplus Dminus hDplus hDminus p q).1
    rw [hqD, hqorth] at hg
    have hz : ⟪J p.val.1, J (W.formRestriction4 K (D (D Ψ)))⟫_ℝ = 0 := hg.symm
    have hpfull : p.val ∈ (LinearMap.range (squaredSignatureGraph W K g o)).topologicalClosure := by
      apply Submodule.topologicalClosure_mono (show (((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)).map (squaredSignatureGraph W K g o)) ≤ LinearMap.range (squaredSignatureGraph W K g o) from ?_) p.property
      rintro _ ⟨Φ, _, rfl⟩
      exact ⟨Φ, rfl⟩
    have hw := integral_fibrePair_dirac_sq_of_mem_graphClosure W K g o h oY c
      hε hsrc hside hfr χ hχ (fun y => hχU _ (hboundary y)) hc hχV hpfull Ψ hF.isClosed hΨF hb
    have hz' : (∫ x : K, fibrePair4 W g (D (D Ψ)) x (p.val.1 x) ∂μK) = 0 := by
      rw [LeviL2.inner_toLpB] at hz
      convert hz using 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => (augPair_formVec4 W g x (p.val.1 x) (D (D Ψ))).symm
    have hscale : (∫ x : K, fibrePair4 W g Ψ x (p.val.2 x) ∂μK) =
        ell * ∫ x : K, fibrePair4 W g Ψ x (p.val.1 x) ∂μK := by
      rw [hpell]
      simp only [BoundedContinuousFunction.coe_smul, map_smul, smul_eq_mul]
      exact integral_const_mul _ _
    rw [hscale] at hw
    exact (mul_eq_zero.mp (hw.symm.trans hz')).resolve_left hell

include hε hsrc hside hfr hc hχV hU hboundary hχU in
/-- A nonzero squared-Dirac eigenvector in the minus APS graph is detected by applying
Dirac and testing against the complementary smooth APS core. -/
theorem eq_zero_of_dirac_orthogonal_apsPlusCore
    (Dplus : ((((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)).map (squaredSignatureGraph W K g o))).topologicalClosure →L[ℝ] H)
  (Dminus : ((((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)).map (squaredSignatureGraph W K g o))).topologicalClosure →L[ℝ] H)
  (hDplus : ∀ Φ : ↥((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)),
    Dplus ⟨squaredSignatureGraph W K g o Φ,
      ((((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)).map (squaredSignatureGraph W K g o))).le_topologicalClosure ⟨Φ, Φ.property, rfl⟩⟩ =
      J (W.formRestriction4 K ((signatureComplex4 g o).dirac Φ)))
  (hDminus : ∀ Φ : ↥((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)),
    Dminus ⟨squaredSignatureGraph W K g o Φ,
      ((((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)).map (squaredSignatureGraph W K g o))).le_topologicalClosure ⟨Φ, Φ.property, rfl⟩⟩ =
      J (W.formRestriction4 K ((signatureComplex4 g o).dirac Φ)))

    (p : ((((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)).map (squaredSignatureGraph W K g o))).topologicalClosure) {ell : ℝ} (hell : ell ≠ 0)
    (hpell : p.val.2 = ell • p.val.1)
    (horth : ∀ q ∈ (((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)).map (squaredSignatureGraph W K g o)), ⟪Dminus p, J q.1⟫_ℝ = 0) : p.val.1 = 0 := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hd := closure_interior_productNeckDomain c hε hsrc hK.isClosed hside hfr
  apply eq_zero_of_minus_interior_tests W K g o p.val.1 (by rw [hd])
  · intro x
    obtain ⟨Φ, hΦ, hx⟩ := exists_form_value_of_mem_squaredGraphClosure W K g o
      ((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)) p.property x
    exact ⟨Φ, hΦ.1, hx⟩
  · intro Ψ hΨ F hF hFK hΨF
    have hs (y : Y) : (y, (0 : ℝ)) ∈ c.source := hsrc ⟨mem_univ _, by constructor <;> linarith⟩
    have hb (y : Y) : c (y, 0) ∉ F := by
      have hy : c (y, 0) ∈ frontier K := by
        rw [frontier_productNeckDomain c hε hsrc hK.isClosed hside hfr]
        exact ⟨y, rfl⟩
      exact fun hyF => hy.2 (hFK hyF)
    let D := (signatureComplex4 g o).dirac
    have hDΨ : D Ψ ∈ (signatureComplex4 g o).plus :=
      (signatureComplex4 g o).dirac_mem_plus hΨ
    have hDΨF : TupleVanishesOn (D Ψ) Fᶜ := hΨF.dirac g o hF.isClosed.isOpen_compl
    have hAPS := mem_apsSquaredDomain_of_support h oY c χ hχ (Ici 0)
      (D Ψ) hF.isClosed hDΨF hs hb
    let q : ((((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)).map (squaredSignatureGraph W K g o))).topologicalClosure := ⟨squaredSignatureGraph W K g o (D Ψ),
      ((((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)).map (squaredSignatureGraph W K g o))).le_topologicalClosure ⟨D Ψ, ⟨hDΨ, hAPS⟩, rfl⟩⟩
    have hqD : Dplus q = J (W.formRestriction4 K (D (D Ψ))) :=
      hDplus ⟨D Ψ, hDΨ, hAPS⟩
    have hqorth : ⟪Dminus p, J q.val.1⟫_ℝ = 0 :=
      horth q.val ⟨D Ψ, ⟨hDΨ, hAPS⟩, rfl⟩
    have hg := (diracExtensions_green W K g o h oY c hε hsrc hside hfr χ hχ
      hc hχV hU hboundary hχU Dplus Dminus hDplus hDminus q p).1
    rw [hqD] at hg
    have hz : ⟪J p.val.1, J (W.formRestriction4 K (D (D Ψ)))⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (hg.trans ((real_inner_comm _ _).trans hqorth))
    have hpfull : p.val ∈ (LinearMap.range (squaredSignatureGraph W K g o)).topologicalClosure := by
      apply Submodule.topologicalClosure_mono (show (((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)).map (squaredSignatureGraph W K g o)) ≤ LinearMap.range (squaredSignatureGraph W K g o) from ?_) p.property
      rintro _ ⟨Φ, _, rfl⟩
      exact ⟨Φ, rfl⟩
    have hw := integral_fibrePair_dirac_sq_of_mem_graphClosure W K g o h oY c
      hε hsrc hside hfr χ hχ (fun y => hχU _ (hboundary y)) hc hχV hpfull Ψ hF.isClosed hΨF hb
    have hz' : (∫ x : K, fibrePair4 W g (D (D Ψ)) x (p.val.1 x) ∂μK) = 0 := by
      rw [LeviL2.inner_toLpB] at hz
      convert hz using 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => (augPair_formVec4 W g x (p.val.1 x) (D (D Ψ))).symm
    have hscale : (∫ x : K, fibrePair4 W g Ψ x (p.val.2 x) ∂μK) =
        ell * ∫ x : K, fibrePair4 W g Ψ x (p.val.1 x) ∂μK := by
      rw [hpell]
      simp only [BoundedContinuousFunction.coe_smul, map_smul, smul_eq_mul]
      exact integral_const_mul _ _
    rw [hscale] at hw
    exact (mul_eq_zero.mp (hw.symm.trans hz')).resolve_left hell

end IndexTheory.Collar

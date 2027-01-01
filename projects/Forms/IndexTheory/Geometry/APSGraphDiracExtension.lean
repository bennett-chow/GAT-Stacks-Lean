import IndexTheory.Geometry.CompactAPSEnergy
import IndexTheory.Geometry.WhitneyAugmentedPairing
import IndexTheory.Analysis.LeviSectionL2
import IndexTheory.Analysis.EnergyGraphExtension

/-! # The first-order operator on the closed squared APS graph -/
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
private local instance finDimAlt (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite
private local instance finDimFibre (n : ℕ) : FiniteDimensional ℝ (Whitney.FormFibre4 n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))
local notation "hP" => posPairing_augPair W g (continuous_subtype_val : Continuous (Subtype.val : K → M))
local notation "J" => LeviL2.toLpB hP μK
local notation "H" => Lp (FibreTransport.Fib (Whitney.FormFibre4 W.n)) 2 μK

private theorem inner_restrictionL2 (Φ Ψ : FormsM) :
    ⟪J (W.formRestriction4 K Φ), J (W.formRestriction4 K Ψ)⟫_ℝ =
      ∫ x in K, tupleInnerAt g x Φ Ψ ∂μM := by
  rw [LeviL2.inner_toLpB]
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  rw [← integral_subtype_comap hK.isClosed.measurableSet]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    change augPair W g x (formVec4 W Φ x) (formVec4 W Ψ x) = tupleInnerAt g x Φ Ψ
    rw [augPair_formVec4, fibrePair4_formVec4])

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
private theorem exists_diracExtension_of_core (A : Submodule ℝ FormsM) (Λ : Set ℝ)
    (hchir : ∀ Φ ∈ A, Φ ∈ (signatureComplex4 g o).plus ∨ Φ ∈ (signatureComplex4 g o).minus)
    (hAPS : A ≤ apsSquaredDomain h oY c χ hχ Λ) :
    ∃ D : (A.map (squaredSignatureGraph W K g o)).topologicalClosure →L[ℝ] H,
      (∀ Φ : A,
        D ⟨squaredSignatureGraph W K g o Φ,
          (A.map (squaredSignatureGraph W K g o)).le_topologicalClosure ⟨Φ, Φ.property, rfl⟩⟩ =
          J (W.formRestriction4 K ((signatureComplex4 g o).dirac Φ))) ∧
      ∀ p, ‖D p‖ ^ 2 = ⟪J p.val.1, J p.val.2⟫_ℝ := by
  let a := squaredSignatureGraph W K g o
  let d := ((J).toLinearMap.comp (W.formRestriction4 K)).comp
    (signatureComplex4 g o).dirac
  let b := (J).comp (ContinuousLinearMap.fst ℝ Sections Sections)
  let c' := (J).comp (ContinuousLinearMap.snd ℝ Sections Sections)
  have he (Φ : FormsM) (hΦ : Φ ∈ A) : ‖d Φ‖ ^ 2 = ⟪b (a Φ), c' (a Φ)⟫_ℝ := by
    change ‖J (W.formRestriction4 K ((signatureComplex4 g o).dirac Φ))‖ ^ 2 =
      ⟪J (W.formRestriction4 K Φ), J (W.formRestriction4 K
        ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Φ)))⟫_ℝ
    rw [← real_inner_self_eq_norm_sq, inner_restrictionL2, inner_restrictionL2]
    exact setIntegral_dirac_energy_of_apsSquaredDomain h oY g o c χ hχ
      (isCompact_iff_compactSpace.mpr inferInstance) hε hsrc hside hfr hc hχV hU hboundary hχU
      Λ Φ (hchir Φ hΦ) (hAPS hΦ)
  exact LinearMap.exists_graphClosure_extension_of_energy A d a b c' he

include hε hsrc hside hfr hc hχV hU hboundary hχU in
/-- The actual positive squared APS graph carries a continuous first-order Dirac operator
with its original smooth-core values and the exact energy identity. -/
theorem exists_diracExtension_apsPlusCore :
    ∃ D : (((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)).map (squaredSignatureGraph W K g o)).topologicalClosure →L[ℝ] H,
      (∀ Φ : ↥((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)),
        D ⟨squaredSignatureGraph W K g o Φ,
          (((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)).map (squaredSignatureGraph W K g o)).le_topologicalClosure ⟨Φ, Φ.property, rfl⟩⟩ =
          J (W.formRestriction4 K ((signatureComplex4 g o).dirac Φ))) ∧
      ∀ p, ‖D p‖ ^ 2 = ⟪J p.val.1, J p.val.2⟫_ℝ := by
  obtain ⟨D, hD, henergy⟩ := exists_diracExtension_of_core W K g o h oY c hε hsrc hside hfr
    χ hχ hc hχV hU hboundary hχU
    ((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)) (Ici 0)
    (fun _ hΦ => Or.inl hΦ.1) inf_le_right
  refine ⟨D, ?_, ?_⟩
  · intro Φ
    exact hD Φ
  · intro p
    exact henergy p

include hε hsrc hside hfr hc hχV hU hboundary hχU in
/-- The adjoint negative squared APS graph has the same first-order extension and energy law,
with the complementary zero-mode convention. -/
theorem exists_diracExtension_apsMinusCore :
    ∃ D : (((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)).map (squaredSignatureGraph W K g o)).topologicalClosure →L[ℝ] H,
      (∀ Φ : ↥((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)),
        D ⟨squaredSignatureGraph W K g o Φ,
          (((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)).map (squaredSignatureGraph W K g o)).le_topologicalClosure ⟨Φ, Φ.property, rfl⟩⟩ =
          J (W.formRestriction4 K ((signatureComplex4 g o).dirac Φ))) ∧
      ∀ p, ‖D p‖ ^ 2 = ⟪J p.val.1, J p.val.2⟫_ℝ := by
  obtain ⟨D, hD, henergy⟩ := exists_diracExtension_of_core W K g o h oY c hε hsrc hside hfr
    χ hχ hc hχV hU hboundary hχU
    ((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)) (Iio 0)
    (fun _ hΦ => Or.inr hΦ.1) inf_le_right
  refine ⟨D, ?_, ?_⟩
  · intro Φ
    exact hD Φ
  · intro p
    exact henergy p

end IndexTheory.Collar

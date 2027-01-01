import IndexTheory.Geometry.CompactCollarInteriorTests
import IndexTheory.Geometry.SignatureOperatorGraph
import IndexTheory.Geometry.WhitneyAugmentedPairing
import IndexTheory.Analysis.KernelWeakInitial

/-! # Interior weak equations for the closed squared-signature graph -/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction

namespace IndexTheory.Collar
variable {M : Type} {Y : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M)
  (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
  (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
  (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
  (χ : C^∞⟮ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯)
  (hχ : tsupport χ ⊆ c.source) (hχ1 : ∀ y, χ (y, 0) = 1)
  {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)

local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4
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

private def restrictionPair (Ψ : FormsM) : (K →ᵇ Whitney.FormFibre4 W.n) →L[ℝ] ℝ :=
  KernelBCF.pairCLM μK ((continuous_augPair W g).comp continuous_subtype_val)
    (W.formRestriction4 K Ψ).continuous

private theorem restrictionPair_apply (Ψ : FormsM) (u : K →ᵇ Whitney.FormFibre4 W.n) :
    restrictionPair W K g Ψ u = ∫ x : K, fibrePair4 W g Ψ x (u x) ∂μK := by
  rw [restrictionPair, KernelBCF.pairCLM_apply]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => augPair_formVec4 W g x (u x) Ψ

private theorem restrictionPair_restriction (Φ Ψ : FormsM) :
    restrictionPair W K g Ψ (W.formRestriction4 K Φ) =
      ∫ x in K, tupleInnerAt g x Φ Ψ ∂μM := by
  rw [restrictionPair_apply]
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  rw [← integral_subtype_comap hK.isClosed.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => fibrePair4_formVec4 W g Φ Ψ x

include hε hsrc hside hfr hχ hχ1 hc hχV in
/-- A limit in the actual squared-Dirac graph satisfies the unprojected interior weak equation.
This applies in particular to either APS core, without imposing chirality on the test form. -/
theorem integral_fibrePair_dirac_sq_of_mem_graphClosure
    {u v : K →ᵇ Whitney.FormFibre4 W.n}
    (huv : (u, v) ∈ (LinearMap.range (squaredSignatureGraph W K g o)).topologicalClosure)
    (Ψ : FormsM) {F : Set M} (hF : IsClosed F) (hΨ : TupleVanishesOn Ψ Fᶜ)
    (hboundary : ∀ y, c (y, 0) ∉ F) :
    (∫ x : K, fibrePair4 W g
      ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Ψ)) x (u x) ∂μK) =
      ∫ x : K, fibrePair4 W g Ψ x (v x) ∂μK := by
  let D := (signatureComplex4 g o).dirac
  let L : ((K →ᵇ Whitney.FormFibre4 W.n) × (K →ᵇ Whitney.FormFibre4 W.n)) →L[ℝ] ℝ :=
    (restrictionPair W K g (D (D Ψ))).comp (ContinuousLinearMap.fst ℝ _ _) -
      (restrictionPair W K g Ψ).comp (ContinuousLinearMap.snd ℝ _ _)
  have hker : LinearMap.range (squaredSignatureGraph W K g o) ≤ L.ker := by
    rintro _ ⟨Φ, rfl⟩
    change restrictionPair W K g (D (D Ψ)) (W.formRestriction4 K Φ) -
      restrictionPair W K g Ψ (W.formRestriction4 K (D (D Φ))) = 0
    rw [restrictionPair_restriction, restrictionPair_restriction, sub_eq_zero]
    exact setIntegral_dirac_sq_symmetric_of_support
      (isCompact_iff_compactSpace.mpr inferInstance) g o h oY c hε hsrc hside hfr
      χ hχ hχ1 hc hχV Φ Ψ hF hΨ hboundary
  have hz := (LinearMap.range (squaredSignatureGraph W K g o)).topologicalClosure_minimal
    hker L.isClosed_ker huv
  change restrictionPair W K g (D (D Ψ)) u - restrictionPair W K g Ψ v = 0 at hz
  simpa only [sub_eq_zero, restrictionPair_apply] using hz

include hε hsrc hside hfr hχ hχ1 hc hχV in
/-- A zero second component in the closed squared-signature graph gives the actual weak
interior equation for the Whitney section, extended by zero outside the compact domain. -/
theorem integral_fibrePair_dirac_sq_eq_zero_of_mem_graphClosure
    (u : K →ᵇ Whitney.FormFibre4 W.n)
    (hu : (u, 0) ∈ (LinearMap.range (squaredSignatureGraph W K g o)).topologicalClosure)
    (Ψ : FormsM) {F : Set M} (hF : IsClosed F) (hΨ : TupleVanishesOn Ψ Fᶜ)
    (hboundary : ∀ y, c (y, 0) ∉ F) :
    (∫ x, fibrePair4 W g
      ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Ψ)) x
        (if hx : x ∈ K then u ⟨x, hx⟩ else 0) ∂μM) = 0 := by
  classical
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hw := integral_fibrePair_dirac_sq_of_mem_graphClosure W K g o h oY c
    hε hsrc hside hfr χ hχ hχ1 hc hχV hu Ψ hF hΨ hboundary
  simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, map_zero, integral_zero] at hw
  let D := (signatureComplex4 g o).dirac
  let f : M → ℝ := fun x => fibrePair4 W g (D (D Ψ)) x
    (if hx : x ∈ K then u ⟨x, hx⟩ else 0)
  change (∫ x, f x ∂μM) = 0
  calc
    (∫ x, f x ∂μM) = ∫ x in K, f x ∂μM :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp only [f, dite_eq_right hx, map_zero])).symm
    _ = ∫ x : K, f x ∂μK := (integral_subtype_comap hK.isClosed.measurableSet f).symm
    _ = ∫ x : K, fibrePair4 W g (D (D Ψ)) x (u x) ∂μK := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp only [f, dite_eq_left x.property]
    _ = 0 := hw

end IndexTheory.Collar

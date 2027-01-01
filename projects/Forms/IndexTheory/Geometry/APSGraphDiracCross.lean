import IndexTheory.Geometry.APSGraphDiracExtension
import IndexTheory.Geometry.CollarAPSCrossGreen

/-! # Green identities on the closed squared APS graphs -/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction InnerProductSpace
namespace IndexTheory.Collar

private theorem denseRange_graphClosure {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E →ₗ[ℝ] F) (A : Submodule ℝ E) :
    DenseRange (fun x : A => (⟨a x, (A.map a).le_topologicalClosure ⟨x, x.property, rfl⟩⟩ :
      (A.map a).topologicalClosure)) := by
  let e : A → A.map a := fun x => ⟨a x, ⟨x, x.property, rfl⟩⟩
  have he : Function.Surjective e := by
    rintro ⟨p, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  exact ((denseRange_inclusion_iff (A.map a).le_topologicalClosure).mpr subset_rfl).comp
    he.denseRange (continuous_inclusion _)

private theorem closedGraph_cross {E F Z : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (a : E →ₗ[ℝ] F × F) (A B : Submodule ℝ E) (J : F →L[ℝ] Z) (d : E → Z)
    (DA : (A.map a).topologicalClosure →L[ℝ] Z) (DB : (B.map a).topologicalClosure →L[ℝ] Z)
    (hDA : ∀ x : A, DA ⟨a x, (A.map a).le_topologicalClosure ⟨x, x.property, rfl⟩⟩ = d x)
    (hDB : ∀ y : B, DB ⟨a y, (B.map a).le_topologicalClosure ⟨y, y.property, rfl⟩⟩ = d y)
    (hcross : ∀ x : A, ∀ y : B,
      ⟪d x, J (a y).1⟫_ℝ = ⟪J (a x).1, d y⟫_ℝ ∧
      ⟪J (a x).2, d y⟫_ℝ = ⟪d x, J (a y).2⟫_ℝ)
    (p : (A.map a).topologicalClosure) (q : (B.map a).topologicalClosure) :
    ⟪DA p, J q.val.1⟫_ℝ = ⟪J p.val.1, DB q⟫_ℝ ∧
      ⟪J p.val.2, DB q⟫_ℝ = ⟪DA p, J q.val.2⟫_ℝ := by
  refine (denseRange_graphClosure a A).induction_on p ?_ ?_
  · exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (by fun_prop) (by fun_prop))
  · intro x
    refine (denseRange_graphClosure a B).induction_on q ?_ ?_
    · exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (by fun_prop))
    · intro y
      dsimp only
      rw [hDA x, hDB y]
      exact hcross x y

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
private local instance crossFinDimAlt (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite
private local instance crossFinDimFibre (n : ℕ) : FiniteDimensional ℝ (Whitney.FormFibre4 n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))
local notation "hP" => posPairing_augPair W g (continuous_subtype_val : Continuous (Subtype.val : K → M))
local notation "J" => LeviL2.toLpB hP μK
local notation "H" => Lp (FibreTransport.Fib (Whitney.FormFibre4 W.n)) 2 μK

private theorem cross_inner_restrictionL2 (Φ Ψ : FormsM) :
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
/-- The two Green identities persist on the actual closed complementary APS graphs for the
first-order extensions that agree with the original smooth Dirac operator. -/
theorem diracExtensions_green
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
    (p : ((((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)).map (squaredSignatureGraph W K g o))).topologicalClosure) (q : ((((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)).map (squaredSignatureGraph W K g o))).topologicalClosure) :
    ⟪Dplus p, J q.val.1⟫_ℝ = ⟪J p.val.1, Dminus q⟫_ℝ ∧
      ⟪J p.val.2, Dminus q⟫_ℝ = ⟪Dplus p, J q.val.2⟫_ℝ := by
  refine closedGraph_cross (E := FormsM) (F := Sections) (Z := H)
    (squaredSignatureGraph W K g o)
    ((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0))
    ((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)) J
    (fun Φ => J (W.formRestriction4 K ((signatureComplex4 g o).dirac Φ)))
    Dplus Dminus (fun Φ => hDplus Φ) (fun Ψ => hDminus Ψ) ?_ p q
  intro Φ Ψ
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hχ1 (y : Y) : χ (y, 0) = 1 := hχU _ (hboundary y)
  have hB : (Ψ : FormsM) ∈ apsSquaredDomain h oY c χ hχ (Ici 0)ᶜ := by
    rw [compl_Ici]
    exact Ψ.property.2
  constructor
  · change ⟪J (W.formRestriction4 K ((signatureComplex4 g o).dirac Φ)),
      J (W.formRestriction4 K Ψ)⟫_ℝ =
        ⟪J (W.formRestriction4 K Φ), J (W.formRestriction4 K ((signatureComplex4 g o).dirac Ψ))⟫_ℝ
    rw [cross_inner_restrictionL2, cross_inner_restrictionL2]
    exact setIntegral_dirac_symmetric_of_complementary_apsSquaredDomains h oY g o c χ hχ
      hK hε hsrc hside hfr hχ1 hc hχV (Ici 0) Φ Ψ Φ.property.1 Ψ.property.1 Φ.property.2 hB
  · change ⟪J (W.formRestriction4 K ((signatureComplex4 g o).dirac
      ((signatureComplex4 g o).dirac Φ))), J (W.formRestriction4 K ((signatureComplex4 g o).dirac Ψ))⟫_ℝ =
        ⟪J (W.formRestriction4 K ((signatureComplex4 g o).dirac Φ)),
          J (W.formRestriction4 K ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Ψ)))⟫_ℝ
    rw [cross_inner_restrictionL2, cross_inner_restrictionL2]
    exact setIntegral_dirac_sq_cross_of_complementary_apsSquaredDomains h oY g o c χ hχ
      hK hε hsrc hside hfr hc hχV hU hboundary hχU (Ici 0) Φ Ψ
      Φ.property.1 Ψ.property.1 Φ.property.2 hB

end IndexTheory.Collar

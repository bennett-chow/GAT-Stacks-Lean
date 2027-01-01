import IndexTheory.Geometry.APSClosedGraphKernelEquiv
import IndexTheory.Geometry.SignatureHeatFixedGraphEquiv
import IndexTheory.Analysis.LeviMcKeanSingerKernel

/-! # Dimensions of the corrected heat fixed spaces and the geometric APS kernels -/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace IndexTheory
open Collar
open DifferentialGeometry.Integral.Measure
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M)
  (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
  (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
  (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
  (χ : C^∞⟮((𝓡 3).prod 𝓘(ℝ)), Y × ℝ; 𝓘(ℝ), ℝ⟯)
  (hχ : tsupport χ ⊆ c.source)
  {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
  {B : Set (Y × ℝ)} (hB : IsOpen B) (hboundary : ∀ y, (y,0) ∈ B)
  (hχB : ∀ p ∈ B, χ p = 1)
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
  [IsManifold (𝓡 4) ∞ N]
local notation "FormsN" => DifferentialForm (𝓡 4) N 0 × DifferentialForm (𝓡 4) N 1 ×
  DifferentialForm (𝓡 4) N 2 × DifferentialForm (𝓡 4) N 3 × DifferentialForm (𝓡 4) N 4
variable (gN : SmoothRiemannianMetric (𝓡 4) N) (oN : ManifoldOrientation (𝓡 4) N 4)
  (F : N ≃ₘ⟮𝓡 4,𝓡 4⟯ (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M))
  (hFi : ∀ x v w, (g.restrictOpen (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M)).inner (F x)
    (mfderiv (𝓡 4) (𝓡 4) F x v) (mfderiv (𝓡 4) (𝓡 4) F x w) = gN.inner x v w)
  (hFo : ∀ x, Orientation.map (Fin 4)
    ((F.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    (oN.orientation x) = (o.restrictOpen (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M)).orientation (F x))
  {ĝ : SmoothRiemannianMetric (𝓡 4) N}
  {E : CylindricalEnd N Y ĝ oN h oY} (S : IdElongation E gN)
  (hSε : S.ε = ε) (hSc : ∀ q ∈ univ ×ˢ Ioo (-ε) 0, (F (S.c q) : M) = c q)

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
private local instance fixedKernelFinDimAlt (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite
private local instance fixedKernelFinDimFibre (n : ℕ) : FiniteDimensional ℝ (Whitney.FormFibre4 n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))
local notation "hP" => posPairing_augPair W g (continuous_subtype_val : Continuous (Subtype.val : K → M))
local notation "J" => LeviL2.toLpB hP μK
local notation "H" => Lp (FibreTransport.Fib (Whitney.FormFibre4 W.n)) 2 μK


private local instance : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 4) M
private local instance : SecondCountableTopology M :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) M

variable {Q R QL R' RL : ℝ → K → K → (Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n)}
  {T a b β a' : ℝ}


include WY hε hsrc hside hfr hc hχV hB hboundary hχB hFi hFo hSε hSc in
/-- The corrected minus heat fixed space has the dimension of the actual geometric APS
kernel for the same metric and the tied collar. -/
theorem IdElongation.finrank_heatFixed_eq_kerAPSMinus
    (Hq : Volterra.ParametrixHyp μK Q R T a b β)
    (C : LeviHeat.CoreHyp μK Hq (fun x : K => augPair W g x) QL R' RL
      (apsMinusCore W K g o h oY c χ hχ) a')
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (T/2)) (hτT : τ ∈ Ioo 0 T) :
    Module.finrank ℝ (Module.End.eigenspace (LeviL2.heatOp μK hP Hq hτT).toLinearMap 1) =
      Module.finrank ℝ S.kerAPSMinus := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hdense : K ⊆ closure (_root_.interior K) := by
    rw [closure_interior_productNeckDomain c hε hsrc hK.isClosed hside hfr]
  obtain ⟨e₀,_⟩ := exists_heatFixedSpaceEquiv_zeroSignatureGraph W K g o
    ((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0))
    hdense Hq C hτ hτT
  obtain ⟨e₁,_⟩ := S.exists_closedAPSMinusGraphEquiv
    WY W K g o h oY c hε hsrc hside hfr χ hχ hc hχV hB hboundary hχB
    gN oN F hFi hFo hSε hSc
  exact (e₀.trans e₁).finrank_eq

include WY hε hsrc hside hfr hc hχV hB hboundary hχB hFi hFo hSε hSc in
/-- The corrected plus heat fixed space has the dimension of the actual geometric APS
kernel for the same metric and the tied collar. -/
theorem IdElongation.finrank_heatFixed_eq_kerAPSPlus
    (Hq : Volterra.ParametrixHyp μK Q R T a b β)
    (C : LeviHeat.CoreHyp μK Hq (fun x : K => augPair W g x) QL R' RL
      (apsPlusCore W K g o h oY c χ hχ) a')
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (T/2)) (hτT : τ ∈ Ioo 0 T) :
    Module.finrank ℝ (Module.End.eigenspace (LeviL2.heatOp μK hP Hq hτT).toLinearMap 1) =
      Module.finrank ℝ S.kerAPSPlus := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hdense : K ⊆ closure (_root_.interior K) := by
    rw [closure_interior_productNeckDomain c hε hsrc hK.isClosed hside hfr]
  obtain ⟨e₀,_⟩ := exists_heatFixedSpaceEquiv_zeroSignatureGraph W K g o
    ((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0))
    hdense Hq C hτ hτT
  obtain ⟨e₁,_⟩ := S.exists_closedAPSPlusGraphEquiv
    WY W K g o h oY c hε hsrc hside hfr χ hχ hc hχV hB hboundary hχB
    gN oN F hFi hFo hSε hSc
  exact (e₀.trans e₁).finrank_eq

variable {Q₂ R₂ QL₂ R₂' RL₂ : ℝ → K → K → (Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n)}
  {a₂ b₂ β₂ a₂' : ℝ}

include WY hε hsrc hside hfr hc hχV hB hboundary hχB hFi hFo hSε hSc in
/-- The index of the actual corrected signature heat pair equals the geometric APS index
on the elongated interior. The two sides use the same compact domain and original metric. -/
theorem IdElongation.indHeat_eq_apsIndexEnd
    (H₁ : Volterra.ParametrixHyp μK Q R T a b β)
    (C₁ : LeviHeat.CoreHyp μK H₁ (fun x : K => augPair W g x) QL R' RL
      (apsPlusCore W K g o h oY c χ hχ) a')
    (H₂ : Volterra.ParametrixHyp μK Q₂ R₂ T a₂ b₂ β₂)
    (C₂ : LeviHeat.CoreHyp μK H₂ (fun x : K => augPair W g x) QL₂ R₂' RL₂
      (apsMinusCore W K g o h oY c χ hχ) a₂')
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (T/2)) (hτT : τ ∈ Ioo 0 T) :
    let _ : T2Space N := F.toHomeomorph.symm.t2Space
    let _ : SigmaCompactSpace N := by
      let Ω : TopologicalSpace.Opens M := ⟨_root_.interior K,isOpen_interior⟩
      let := DeRham.sigmaCompactSpace_opens (𝓡 4) Ω
      exact F.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
    LeviMcKeanSinger.indHeat (LeviL2.heatOp μK hP H₁ hτT)
      (LeviL2.heatOp μK hP H₂ hτT) = E.apsIndexEnd := by
  intro _ _
  unfold LeviMcKeanSinger.indHeat
  rw [S.finrank_heatFixed_eq_kerAPSPlus WY W K g o h oY c hε hsrc hside hfr χ hχ
      hc hχV hB hboundary hχB gN oN F hFi hFo hSε hSc H₁ C₁ hτ hτT,
    S.finrank_heatFixed_eq_kerAPSMinus WY W K g o h oY c hε hsrc hside hfr χ hχ
      hc hχV hB hboundary hχB gN oN F hFi hFo hSε hSc H₂ C₂ hτ hτT]
  exact S.apsIndexEnd_eq_finrank.symm

end IndexTheory
end

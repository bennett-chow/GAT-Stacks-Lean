import IndexTheory.Analysis.HeatPieceSum
import IndexTheory.Geometry.CompactProductCollarAssembly

/-! # Two compatible parametrix pieces for each signature chirality -/
noncomputable section
open Set MeasureTheory
open scoped BoundedContinuousFunction
namespace IndexTheory.B08
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]
  {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {P₁ : X → V₁ →L[ℝ] V₁ →L[ℝ] ℝ} {P₂ : X → V₂ →L[ℝ] V₂ →L[ℝ] ℝ}
  {S₁ : Set ((X →ᵇ V₁) × (X →ᵇ V₁))} {S₂ : Set ((X →ᵇ V₂) × (X →ᵇ V₂))}
  {T AC₁ AI₁ a₁ β₁ AC₂ AI₂ a₂ β₂ : ℝ}
  {N₁ : X → V₁ →L[ℝ] V₁} {N₂ : X → V₂ →L[ℝ] V₂} {Zt : Set X}
  {QC₁ QI₁ : ℝ → X → X → V₁ →L[ℝ] V₁}
  {QC₂ QI₂ : ℝ → X → X → V₂ →L[ℝ] V₂} {wC wI : X → ℝ}

/-- Assemble the two signature heat sides from actual collar/interior pieces.
The fields retain their exact summed kernels, smooth cores and fibre pairings. -/
def HeatSide.ofPieces
    (C₁ : LeviHeat.InteriorPiece μ P₁ S₁ T AC₁ a₁ β₁ QC₁ wC N₁ Zt)
    (I₁ : LeviHeat.InteriorPiece μ P₁ S₁ T AI₁ a₁ β₁ QI₁ wI N₁ Zt)
    (C₂ : LeviHeat.InteriorPiece μ P₂ S₂ T AC₂ a₂ β₂ QC₂ wC N₂ Zt)
    (I₂ : LeviHeat.InteriorPiece μ P₂ S₂ T AI₂ a₂ β₂ QI₂ wI N₂ Zt)
    (hP₁ : FibreTransport.PosPairing P₁) (hP₂ : FibreTransport.PosPairing P₂)
    (hT : 0 < T) (hAC₁ : 0 ≤ AC₁) (hAI₁ : 0 ≤ AI₁) (ha₁ : 0 < a₁)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hAC₂ : 0 ≤ AC₂) (hAI₂ : 0 ≤ AI₂) (ha₂ : 0 < a₂)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hw : ∀ y, wC y + wI y = 1)
    (hS₁ : ∀ p ∈ S₁, ∀ q ∈ S₁, p + q ∈ S₁)
    (hS₂ : ∀ p ∈ S₂, ∀ q ∈ S₂, p + q ∈ S₂)
    (hsep₁ : ∀ v : X →ᵇ V₁, (∀ x, N₁ x (v x) = 0) →
      (∀ p ∈ S₁, ∫ x, P₁ x (v x) (p.1 x) ∂μ = 0) → v = 0)
    (hsep₂ : ∀ v : X →ᵇ V₂, (∀ x, N₂ x (v x) = 0) →
      (∀ p ∈ S₂, ∫ x, P₂ x (v x) (p.1 x) ∂μ = 0) → v = 0) : HeatSide X μ where
  V₁ := V₁
  V₂ := V₂
  P₁ := P₁
  P₂ := P₂
  Q₁ := QC₁ + QI₁
  R₁ := C₁.R + I₁.R
  QL₁ := C₁.GiL + I₁.GiL
  R'₁ := FibreTransport.transposeKernel hP₁ (C₁.RT + I₁.RT)
  RL₁ := C₁.RL + I₁.RL
  Q₂ := QC₂ + QI₂
  R₂ := C₂.R + I₂.R
  QL₂ := C₂.GiL + I₂.GiL
  R'₂ := FibreTransport.transposeKernel hP₂ (C₂.RT + I₂.RT)
  RL₂ := C₂.RL + I₂.RL
  S₁ := S₁
  S₂ := S₂
  T := T
  A₁ := AC₁ + AI₁
  a₁ := a₁
  β₁ := β₁
  A'₁ := 0
  A₂ := AC₂ + AI₂
  a₂ := a₂
  β₂ := β₂
  A'₂ := 0
  hP₁ := hP₁
  hP₂ := hP₂
  H₁ := C₁.parametrixHyp_add I₁ hT hAC₁ hAI₁ ha₁ hβ₁0 hβ₁1
  H₂ := C₂.parametrixHyp_add I₂ hT hAC₂ hAI₂ ha₂ hβ₂0 hβ₂1
  D₁ := C₁.coreHyp_add I₁ hP₁ hT hAC₁ hAI₁ ha₁ hβ₁0 hβ₁1 hw hS₁ hsep₁
  D₂ := C₂.coreHyp_add I₂ hP₂ hT hAC₂ hAI₂ ha₂ hβ₂0 hβ₂1 hw hS₂ hsep₂

end IndexTheory.B08

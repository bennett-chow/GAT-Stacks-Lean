import IndexTheory.Geometry.CollarDeltaLimitCore
import IndexTheory.Geometry.CollarPlusPairing

/-! # Pointwise pairings of pushed collar modes with chiral forms -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}
local notation "FormsM" => DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
  DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 × DifferentialForm 𝓘(ℝ, EM) M 4

include hχ

/-- A pushed even mode pairs with a chiral form by twice its even extraction coefficient. -/
theorem tupleInnerAt_neckPushT_evenMode (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) {H : FormsM} (hH : H ∈ (signatureComplex4 g o).plus)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2)
    (hsupp : TupleNeckSupportedIn c V (modeForm h oY f hf (evenModeTuple ξ)))
    {y : Y} {s : ℝ} (hpS : ((y,s) : Y × ℝ) ∈ c.source) (hpV : ((y,s) : Y × ℝ) ∈ V)
    (hχ1 : χ (y,s) = 1) :
    tupleInnerAt g (c (y,s)) (neckPushT c (modeForm h oY f hf (evenModeTuple ξ))) H =
      2 * f s * WY.pairCovec h ξ y (extrEven WY WM c (y,s) (formVec4 WM H (c (y,s)))) := by
  have hG := collarPullT_mem_plus (hχ := hχ) hc hχV hH
  rw [← tupleInnerAt_collarPullT (hχ := hχ) hc hsupp H hpS hpV hχ1,
    tupleInnerAt_modeForm, tupleInnerAt_modeForm_one_plus h oY _ hG,
    pairCovec_extrEven_formVec4 WY WM (hχ := hχ) ξ H hpS hχ1]
  simp only [evenModeTuple, DifferentialForm.zero_apply, metricExteriorInnerAt_zero_left,
    add_zero, sub_zero, collarPullT]
  ring

/-- A pushed odd mode pairs with a chiral form by twice its signed odd extraction coefficient. -/
theorem tupleInnerAt_neckPushT_oddMode (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) {H : FormsM} (hH : H ∈ (signatureComplex4 g o).plus)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (ξ : DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3)
    (hsupp : TupleNeckSupportedIn c V (modeForm h oY f hf (oddModeTuple ξ)))
    {y : Y} {s : ℝ} (hpS : ((y,s) : Y × ℝ) ∈ c.source) (hpV : ((y,s) : Y × ℝ) ∈ V)
    (hχ1 : χ (y,s) = 1) :
    tupleInnerAt g (c (y,s)) (neckPushT c (modeForm h oY f hf (oddModeTuple ξ))) H =
      2 * f s * WY.oddPairCovec h ξ y (extrOdd WY WM c (y,s) (formVec4 WM H (c (y,s)))) := by
  have hG := collarPullT_mem_plus (hχ := hχ) hc hχV hH
  rw [← tupleInnerAt_collarPullT (hχ := hχ) hc hsupp H hpS hpV hχ1,
    tupleInnerAt_modeForm, tupleInnerAt_modeForm_one_plus h oY _ hG,
    oddPairCovec_extrOdd_formVec4 WY WM (hχ := hχ) ξ H hpS hχ1]
  simp only [oddModeTuple, DifferentialForm.zero_apply, metricExteriorInnerAt_zero_left,
    zero_add, add_zero, collarPullT]
  have hn : ∀ (α β : TangentSpace (𝓡 3) y [⋀^Fin 3]→L[ℝ] ℝ),
      metricExteriorInnerAt h y α (-β) = -metricExteriorInnerAt h y α β := by
    intro α β
    rw [metricExteriorInnerAt_symm, ← neg_one_smul ℝ β, metricExteriorInnerAt_smul_left,
      metricExteriorInnerAt_symm]
    ring
  rw [hn]
  ring
end IndexTheory.Collar

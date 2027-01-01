import IndexTheory.Geometry.CollarColumnTimeDerivMinus
import IndexTheory.Geometry.CollarOrientationFlip

/-! # Global smooth chiral realizations of collar columns -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar
open SpectralEta ModeSeries
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {V : Set (Y × ℝ)}
local notation "FormsM" => DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
  DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 × DifferentialForm 𝓘(ℝ, EM) M 4

/-- Each weighted positive collar column is the restriction of one global smooth chiral tuple. -/
theorem exists_formVec4_cylColumn (hc : IsometricNeckOn c h oY g o V)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {y' : Y} {u' : ℝ} (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y',-u'))
    (b : Whitney.FormFibre4 WM.n) :
    ∃ F : FormsM, F ∈ (signatureComplex4 g o).plus ∧ ∀ x ∈ K,
      formVec4 WM F x = neckWeight c ψ x • cylKernel4 WY WM h oY c c.symm t x x' b := by
  let dE := modeData_cylEven WY h oY hψ ht u' y' (extrEven WY WM c (y',-u') b)
  let dO := modeData_cylOdd WY h oY hψ ht u' y' (extrOdd WY WM c (y',-u') b)
  have hWs := TupleNeckSupportedIn.add c
    (tupleNeckSupportedIn_modeSeriesPlus h oY c hwS hwV dE fun i s hs => by
      simp only [modeProfile_eq_zero_off hψ0 hψε _ u' t hs, mul_zero])
    (tupleNeckSupportedIn_modeSeriesPlus h oY c hwS hwV dO fun i s hs => by
      simp only [modeProfile_eq_zero_off hψ0 hψε _ u' t hs, mul_zero])
  have hp := neckPushT_mem_plus hc hWs
    (add_mem (modeSeriesPlus_mem_plus h oY dE) (modeSeriesPlus_mem_plus h oY dO))
  refine ⟨neckPushT c (modeSeriesPlus h oY dE + modeSeriesPlus h oY dO), hp, ?_⟩
  intro x hx
  exact formVec4_cylColumn WY WM h oY g o c hc hwS hwV hKs
    hψ hψ0 hψε ht ht1 hu' hx' b hx

/-- Each weighted negative collar column is the restriction of one global smooth chiral tuple. -/
theorem exists_formVec4_cylColumnMinus (hc : IsometricNeckOn c h oY g o V)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {y' : Y} {u' : ℝ} (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y',-u'))
    (b : Whitney.FormFibre4 WM.n) :
    ∃ F : FormsM, F ∈ (signatureComplex4 g o).minus ∧ ∀ x ∈ K,
      formVec4 WM F x = neckWeight c ψ x • cylKernel4Minus WY WM h oY c c.symm t x x' b := by
  let dE := modeData_cylEvenAdj WY h oY hψ ht u' y' (extrEven WY WM c (y',-u') b)
  let dO := modeData_cylOddAdj WY h oY hψ ht u' y' (extrOdd WY WM c (y',-u') b)
  have hWs := TupleNeckSupportedIn.add c
    (tupleNeckSupportedIn_modeSeriesPlus h oY.opposite c hwS hwV dE fun i s hs => by
      simp only [adjProfile_eq_zero_off hψ0 hψε _ u' t hs, mul_zero])
    (tupleNeckSupportedIn_modeSeriesPlus h oY.opposite c hwS hwV dO fun i s hs => by
      simp only [adjProfile_eq_zero_off hψ0 hψε _ u' t hs, mul_zero])
  have hp := neckPushT_mem_plus hc.opposite hWs
    (add_mem (modeSeriesPlus_mem_plus h oY.opposite dE) (modeSeriesPlus_mem_plus h oY.opposite dO))
  rw [signatureComplex4_plus_opposite] at hp
  refine ⟨neckPushT c (modeSeriesPlus h oY.opposite dE + modeSeriesPlus h oY.opposite dO), hp, ?_⟩
  intro x hx
  exact formVec4_cylColumnMinus WY WM h oY g o.opposite c hc.opposite hwS hwV hKs
    hψ hψ0 hψε ht ht1 hu' hx' b hx
end IndexTheory.Collar

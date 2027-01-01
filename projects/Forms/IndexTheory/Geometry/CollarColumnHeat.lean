import IndexTheory.Geometry.CollarColumnTimeDeriv
import IndexTheory.Geometry.CollarColumnStrong

/-!
# The strong heat equation for the collar columns

The smooth collar columns solve the heat equation pointwise in time at every point of the domain.
-/
noncomputable section
open Set MeasureTheory Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

namespace Collar

section ColumnStrongHeat

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

/-- An even + odd mode column whose profiles vanish off the window `[-R/2, ε]` vanishes there. -/
theorem tupleVanishesOn_modeColumn {R ε : ℝ} {c' d' : evenSigIdx h oY → ℝ}
    {P : evenSigIdx h oY → ℝ → ℝ} (hP0 : ∀ i s, s < -R / 2 ∨ ε < s → P i s = 0)
    (hdA : ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
      (fun i s => c' i * P i s))
    (hdB : ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY) (fun i s => d' i * P i s)) :
    TupleVanishesOn (modeSeriesPlus h oY hdA + modeSeriesPlus h oY hdB)
      {p | p.2 < -R / 2 ∨ ε < p.2} := fun p hp =>
  tupleVanishesOn_add
    (modeSeriesPlus_vanishes_at h oY hdA fun i => by
      show c' i * P i p.2 = 0
      rw [hP0 i _ hp, mul_zero])
    (modeSeriesPlus_vanishes_at h oY hdB fun i => by
      show d' i * P i p.2 = 0
      rw [hP0 i _ hp, mul_zero]) p rfl

variable (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include hχ in
/-- **(C4) The strong heat equation for the cylinder column** (`0 < t < 1`, `x ∈ K`): with
`W_τ` the mode column of `Ψ K̃_τ(·, x′) b`,
`d/dτ ι(push W_τ)(x) = −ι(D² push W_t)(x) − (ψ″ K̃_t + 2ψ′ ∂_u K̃_t)(x, x′) b`. -/
theorem hasDerivAt_formVec4_cylColumn_strong (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {U : Set (Y × ℝ)} (hU : IsOpen U)
    (hUS : U ⊆ c.source) (hχU : ∀ p ∈ U, χ p = 1) {R ε : ℝ} (hR : 0 < R)
    (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U) (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {K : Set M} (hK : IsCompact K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1)
    {y' : Y} {u' : ℝ} (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y', -u'))
    (b : Whitney.FormFibre4 WM.n) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) {x : M} (hx : x ∈ K) :
    HasDerivAt (fun τ => if hτ : 0 < τ then formVec4 WM (neckPushT c
        (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ hτ u' y' (extrEven WY WM c (y', -u') b)) +
          modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ hτ u' y'
            (extrOdd WY WM c (y', -u') b)))) x else 0)
      (-formVec4 WM ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac (neckPushT c
          (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ ht u' y' (extrEven WY WM c (y', -u') b)) +
            modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ ht u' y'
              (extrOdd WY WM c (y', -u') b)))))) x -
        (neckWeight c (deriv (deriv ψ)) x • cylKernel4 WY WM h oY c c.symm t x x' b +
          neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4Du WY WM h oY c c.symm t x x' b)) t := by
  set e := extrEven WY WM c (y', -u') b
  set e' := extrOdd WY WM c (y', -u') b
  have hD := hasDerivAt_formVec4_cylColumn WY WM h oY g o c hc hwS hwV hψ hψ0 hψε u' y' e e' ht ht1 x
  have hΦt0 := tupleVanishesOn_modeColumn
    (fun i s hs => modeProfile_eq_zero_off hψ0 hψε (evenSigEigenvalue h oY i) u' t hs)
    (modeData_cylEven WY h oY hψ ht u' y' e) (modeData_cylOdd WY h oY hψ ht u' y' e')
  have hΦT0 := tupleVanishesOn_modeColumn
    (fun i s hs => modeProfileTimeDeriv_eq_zero_off hψ0 hψε (evenSigEigenvalue h oY i) u' t hs)
    (modeData_timeEven WY h oY hψ ht u' y' e) (modeData_timeOdd WY h oY hψ ht u' y' e')
  have hΦC0 := tupleVanishesOn_modeColumn
    (fun i s hs => modeCommutator_eq_zero_off hψ0 hψε (evenSigEigenvalue h oY i) u' t hs)
    (modeData_commEven WY h oY hψ ht u' y' e) (modeData_commOdd WY h oY hψ ht u' y' e')
  have hweak : ∀ φ ∈ (signatureComplex4 g o).plus, ∀ δ : ℝ, 0 < δ →
      TupleVanishesOn (collarPullT c χ hχ φ) {p | -δ < p.2} → _ := fun φ hφ δ hδ hφ0 =>
    setIntegral_column_strong WY WM hc hχV W hWV hWs hU hUS hχU hR hAU hAW hwS hwV hK hAK hKs hψ
      hψ0 hψε hψ1 hφ hδ hφ0 hu' hx' b ht ht1
      (fun τ x => if hτ : 0 < τ then formVec4 WM (neckPushT c
        (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ hτ u' y' e) +
          modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ hτ u' y' e'))) x else 0)
      (fun τ hτ x hx => by
        simp only [hτ.1, ↓reduceDIte]
        exact formVec4_cylColumn WY WM h oY g o c hc hwS hwV hKs hψ hψ0 hψε hτ.1 hτ.2.le hu' hx' b hx)
      _ _ _ hΦt0
      (fun x hx => formVec4_cylColumn WY WM h oY g o c hc hwS hwV hKs hψ hψ0 hψε ht ht1.le hu' hx' b hx)
      (fun x hx => formVec4_cylCommColumn WY WM h oY g o c hc hwS hwV hKs hψ hψ0 hψε ht ht1.le hu'
        hx' b hx)
      (hasDerivAt_setIntegral_cylColumn_time WY WM h oY g o c hc hwS hwV hψ hψ0 hψε u' y' e e' ht ht1
        hK φ)
  have hstrong := formVec4_strong_of_weak WM hc W hWV hWs hR hAW hwS hwV hK hAK hKs _ _ _ hΦt0 hΦT0
    hΦC0
    (Submodule.add_mem _ (modeSeriesPlus_mem_plus h oY _) (modeSeriesPlus_mem_plus h oY _))
    (Submodule.add_mem _ (modeSeriesPlus_mem_plus h oY _) (modeSeriesPlus_mem_plus h oY _))
    (Submodule.add_mem _ (modeSeriesPlus_mem_plus h oY _) (modeSeriesPlus_mem_plus h oY _)) hweak hx
  rw [hstrong, formVec4_cylCommColumn WY WM h oY g o c hc hwS hwV hKs hψ hψ0 hψε ht ht1.le hu' hx'
    b hx] at hD
  exact hD

end ColumnStrongHeat

end Collar

end IndexTheory

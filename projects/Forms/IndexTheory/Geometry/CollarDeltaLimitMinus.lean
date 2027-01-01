import IndexTheory.Geometry.CollarDeltaLimitCore
import IndexTheory.Geometry.CollarCylinderH4Minus
import IndexTheory.Analysis.APSModeDeltaLimitAdj

/-!
# The delta limit of the `Ω⁻` collar columns

The `Ω⁻` (`DD*`) copy of `CollarDeltaLimitCore`. One cut-off adjoint mode on `K` is a half-line
integral of `k^adj_λ` against the collar coefficient of the test form, and converges to the value
of that coefficient as time goes to zero; the adjoint kernel is Dirichlet only for `λ < 0`, so the
boundary condition on the coefficient is needed only for `λ < 0` (at `u′ = 0`). The `Ω⁻` cylinder
column (neck of `−o_Y`, mode basis of `B_{o_Y}`, kernel `K̃⁻`) converges to the mode sum of the
coefficients, for `Ω⁺(o)` tests whose coefficients satisfy that adjoint condition.
-/
noncomputable section
open Set MeasureTheory Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

namespace Collar

section AdjModeDeltaLimit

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

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

/-- **One cut-off adjoint mode on `K` as a half-line integral**:
`∫_K ⟪push modeForm(ψ(-s) k^adj_λ(r, -s, u')) ξ, φ⟫ = ∫₀^∞ k^adj_λ(r, u, u') ψ(u) m_ξ(-u) du`, with
`m_ξ = collarCoef (χ c^*φ) ξ`. -/
theorem setIntegral_neckPushT_adjProfile_eq (hc : IsometricNeckOn c h oY g o V)
    (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {R ε : ℝ} (hR : 0 < R)
    (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W) (hχA : ∀ p ∈ (univ : Set Y) ×ˢ Ioc (-R) 0, χ p = 1)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {K : Set M} (hK : MeasurableSet K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3) (lam : ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0)
    (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) (u' r : ℝ) :
    ∫ x in K, tupleInnerAt g x (neckPushT c
        (modeForm h oY (adjProfile ψ lam u' r) (contDiff_adjProfile hψ lam u' r) ξ)) φ
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g =
      ∫ u in Ioi (0 : ℝ), apsHeatKernelAdj lam r u u' *
        (ψ u * collarCoef h oY (collarPullT c χ hχ φ) ξ (-u)) := by
  set G := collarPullT c χ hχ φ
  set H : Y × ℝ → ℝ := fun p => tupleInnerAt (productMetric h) p
    (modeForm h oY (fun _ => 1) contDiff_const ξ) G
  have hHc : Continuous H := continuous_tupleInnerAt h _ _
  set m : ℝ → ℝ := collarCoef h oY G ξ
  set A := (univ : Set Y) ×ˢ Ioc (-R) 0
  have hAm : MeasurableSet A := by
    have : A = Prod.snd ⁻¹' Ioc (-R) 0 := by ext p; simp [A]
    rw [this]
    exact continuous_snd.measurable measurableSet_Ioc
  have hoff : ∀ p : Y × ℝ, p ∈ c.source → c p ∈ K → p ∉ A → p.2 < -R / 2 ∨ ε < p.2 := by
    intro p hpS hpK hpA
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    have h0 := hKs p hpS hpK hcon.1 hcon.2
    exact hpA ⟨mem_univ _, by linarith, h0⟩
  set P := adjProfile ψ lam u' r
  have hP := contDiff_adjProfile hψ lam u' r
  have hP0 : ∀ s, s < -R / 2 ∨ ε < s → P s = 0 := fun s hs =>
    adjProfile_eq_zero_off hψ0 hψε lam u' r hs
  -- K → slab
  have e1 := setIntegral_tupleInnerAt_neckPushT (hχ := hχ) hc W hWV hWs hAm hAW hχA
    (tupleNeckSupportedIn_modeForm h oY hwS hwV hP hP0 ξ) hK hAK
    (fun p hp => modeForm_vanishesOn h oY P hP ξ (O := {p | p.2 < -R / 2 ∨ ε < p.2})
      (fun q hq => hP0 q.2 hq) p (hoff p hp.1 hp.2.1 hp.2.2)) φ
  rw [e1]
  -- slab → `∫ P(s) m(s) ds`
  have e2 : ∫ p in A, tupleInnerAt (productMetric h) p (modeForm h oY P hP ξ) G
      ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) =
      ∫ p in A, P p.2 * H p
      ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) :=
    setIntegral_congr_fun hAm fun p _ => tupleInnerAt_modeForm h oY P hP ξ G p
  have hcs : HasCompactSupport fun p : Y × ℝ => P p.2 * H p := by
    refine HasCompactSupport.intro (isCompact_univ.prod (isCompact_Icc (a := -R / 2) (b := ε)))
      fun p hp => ?_
    have hs : p.2 < -R / 2 ∨ ε < p.2 := by
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      exact hp ⟨mem_univ _, hcon.1, hcon.2⟩
    simp only [hP0 p.2 hs, zero_mul]
  have e3 := setIntegral_product_slab h (fun p : Y × ℝ => P p.2 * H p)
    ((hP.continuous.comp continuous_snd).mul hHc) hcs (Ioc (-R) 0)
  rw [e2, e3]
  have e4 : ∫ s in Ioc (-R) 0, ∫ y, P s * H (y, s) ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h =
      ∫ s in Ioc (-R) 0, P s * m s :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ => integral_const_mul _ _
  rw [e4]
  -- `s = -u`
  rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ 0)]
  have e5 := intervalIntegral.integral_comp_neg (a := 0) (b := R) (fun s => P s * m s)
  rw [neg_zero] at e5
  rw [← e5, intervalIntegral.integral_of_le hR.le]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    (fun u hu => by
      have hu1 : R < u := by
        by_contra hle
        exact hu.2 ⟨hu.1, not_lt.mp hle⟩
      change apsHeatKernelAdj lam r u u' * (ψ u * m (-u)) = 0
      rw [hψ0 u (by linarith), zero_mul, mul_zero])]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
  change adjProfile ψ lam u' r (-u) * m (-u) = apsHeatKernelAdj lam r u u' * (ψ u * m (-u))
  unfold adjProfile
  rw [neg_neg]
  ring

/-- **The δ-limit of one cut-off adjoint mode on `K`.** For the mode form `φ_r = modeForm(ψ(-s)
k^adj_λ(r, -s, u')) ξ` pushed to `M` and a test `φ`, with `m_ξ = collarCoef (χ c^*φ) ξ`:
`∫_K ⟪push φ_r, φ⟫ → ψ(u') m_ξ(-u')` as `r → 0⁺` (`u' ≥ 0`; only for `λ < 0` and `u' = 0`, the
Dirichlet branch of `k^adj_λ`, this needs `m_ξ(0) = 0`). -/
theorem tendsto_setInt_neckPushT_adjProfile (hc : IsometricNeckOn c h oY g o V)
    (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {R ε : ℝ} (hR : 0 < R)
    (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W) (hχA : ∀ p ∈ (univ : Set Y) ×ˢ Ioc (-R) 0, χ p = 1)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {K : Set M} (hK : MeasurableSet K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3) (lam : ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0)
    (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) {u' : ℝ} (hu' : 0 ≤ u')
    (hbd : lam < 0 → u' = 0 → collarCoef h oY (collarPullT c χ hχ φ) ξ 0 = 0) :
    Tendsto (fun r => ∫ x in K, tupleInnerAt g x (neckPushT c
        (modeForm h oY (adjProfile ψ lam u' r) (contDiff_adjProfile hψ lam u' r) ξ)) φ
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) (𝓝[>] 0)
      (𝓝 (ψ u' * collarCoef h oY (collarPullT c χ hχ φ) ξ (-u'))) := by
  have hm := continuous_collarCoef (h := h) (oY := oY) (collarPullT c χ hχ φ) ξ
  have hlim := tendsto_integral_apsKernelAdj_mul lam
    (f := fun u => ψ u * collarCoef h oY (collarPullT c χ hχ φ) ξ (-u))
    (hψ.continuous.mul (hm.comp continuous_neg)) (A := max (R / 2) ε)
    (fun u hu => by
      rcases le_or_gt 0 u with h0 | h0
      · rw [abs_of_nonneg h0] at hu
        rw [hψ0 u (lt_of_le_of_lt (le_max_left _ _) hu), zero_mul]
      · rw [abs_of_neg h0] at hu
        rw [hψε u (by linarith [le_max_right (R / 2) ε]), zero_mul])
    hu' (fun hl hu0 => by
      rw [neg_zero, hbd hl hu0, mul_zero])
  refine hlim.congr' (Eventually.of_forall fun r => ?_)
  exact (setIntegral_neckPushT_adjProfile_eq hc W hWV hWs hR hAW hχA hwS hwV hK hAK hKs ξ lam hψ
    hψ0 hψε φ u' r).symm

end AdjModeDeltaLimit

end Collar

namespace Collar

section CylColumnDeltaLimitMinus

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The δ-limit of the cut-off `Ω⁻` cylinder column (mode-sum form).** Neck of `−o_Y`, mode basis
of `B_{o_Y}`. For `x′ = c(y′, -u′)`, `u′ ≥ 0`, and a test `φ` whose collar coefficients
`m_i = collarCoef (χ c^*φ)` vanish at `s = 0` for the modes with `λ_i < 0` (needed only when
`u′ = 0`) and are dominated after multiplication by the column covectors,
`∫_K ⟪φ, Ψ K̃⁻_r(·, x′) b⟫ → Σᵢ ψ(u′) (cᵢ m_i^ev(-u′) + dᵢ m_i^odd(-u′))` as `r → 0⁺`. -/
theorem tendsto_setIntegral_cylColumnMinus (hc : IsometricNeckOn c h oY.opposite g o V)
    (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {R ε : ℝ} (hR : 0 < R)
    (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W) (hχA : ∀ p ∈ (univ : Set Y) ×ˢ Ioc (-R) 0, χ p = 1)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {K : Set M} (hK : IsCompact K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0)
    (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4)
    {y' : Y} {u' : ℝ} (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y', -u'))
    (b : Whitney.FormFibre4 WM.n)
    (hAPSc : ∀ i, evenSigEigenvalue h oY i < 0 → u' = 0 →
      collarCoef h oY.opposite (collarPullT c χ hχ φ) (evenModeTuple (evenSigForm h oY i)) 0 = 0 ∧
      collarCoef h oY.opposite (collarPullT c χ hχ φ)
        (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))) 0 = 0)
    {bE bO : evenSigIdx h oY → ℝ} (hbE : Summable bE) (hbO : Summable bO)
    (hdE : ∀ i u, |WY.pairCovec h (evenSigForm h oY i) y' (extrEven WY WM c (y', -u') b) *
      (ψ u * collarCoef h oY.opposite (collarPullT c χ hχ φ) (evenModeTuple (evenSigForm h oY i)) (-u))| ≤
        bE i)
    (hdO : ∀ i u, |WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y'
      (extrOdd WY WM c (y', -u') b) * (ψ u * collarCoef h oY.opposite (collarPullT c χ hχ φ)
        (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))) (-u))| ≤ bO i) :
    Tendsto (fun r => ∫ x in K, fibrePair4 WM g φ x
        (neckWeight c ψ x • cylKernel4Minus WY WM h oY c c.symm r x x' b)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) (𝓝[>] 0)
      (𝓝 (∑' i, (WY.pairCovec h (evenSigForm h oY i) y' (extrEven WY WM c (y', -u') b) *
          (ψ u' * collarCoef h oY.opposite (collarPullT c χ hχ φ) (evenModeTuple (evenSigForm h oY i))
            (-u')) +
        WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' (extrOdd WY WM c (y', -u') b) *
          (ψ u' * collarCoef h oY.opposite (collarPullT c χ hχ φ)
            (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))) (-u'))))) := by
  classical
  set lam := evenSigEigenvalue h oY
  set e := extrEven WY WM c (y', -u') b
  set e' := extrOdd WY WM c (y', -u') b
  set G := collarPullT c χ hχ φ
  set μ := (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g).restrict K
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have : Countable (evenSigIdx h oY) := countable_evenSigIdx h oY
  set cE : evenSigIdx h oY → ℝ := fun i => WY.pairCovec h (evenSigForm h oY i) y' e
  set cO : evenSigIdx h oY → ℝ := fun i =>
    WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e'
  set ξE : evenSigIdx h oY → _ := fun i => evenModeTuple (evenSigForm h oY i)
  set ξO : evenSigIdx h oY → _ := fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i))
  -- the terms, pointwise and integrated
  set T : ℝ → evenSigIdx h oY → M → ℝ := fun r i x =>
    cE i * tupleInnerAt g x (neckPushT c (modeForm h oY.opposite (adjProfile ψ (lam i) u' r)
        (contDiff_adjProfile hψ _ u' r) (ξE i))) φ +
      cO i * tupleInnerAt g x (neckPushT c (modeForm h oY.opposite (adjProfile ψ (lam i) u' r)
        (contDiff_adjProfile hψ _ u' r) (ξO i))) φ
  have hTc : ∀ r i, Continuous (T r i) := fun r i =>
    (continuous_const.mul (continuous_tupleInnerAt_of_smooth _ _)).add
      (continuous_const.mul (continuous_tupleInnerAt_of_smooth _ _))
  have hint : ∀ (Φ H : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4), IntegrableOn (fun x => tupleInnerAt g x Φ H) K
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) := fun Φ H =>
    (continuous_tupleInnerAt_of_smooth Φ H).continuousOn.integrableOn_compact hK
  have hred := fun (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
      DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3) (l r : ℝ) =>
    setIntegral_neckPushT_adjProfile_eq (hχ := hχ) hc W hWV hWs hR hAW hχA hwS hwV hKm hAK hKs
      ξ l hψ hψ0 hψε φ u' r
  set f : ℝ → evenSigIdx h oY → ℝ := fun r i =>
    cE i * (∫ u in Ioi (0 : ℝ), apsHeatKernelAdj (lam i) r u u' *
        (ψ u * collarCoef h oY.opposite G (ξE i) (-u))) +
      cO i * ∫ u in Ioi (0 : ℝ), apsHeatKernelAdj (lam i) r u u' * (ψ u * collarCoef h oY.opposite G (ξO i) (-u))
  have hTf : ∀ r i, ∫ x, T r i x ∂μ = f r i := fun r i => by
    change ∫ x in K, T r i x ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g = _
    simp only [T]
    rw [integral_add ((hint _ _).const_mul _) ((hint _ _).const_mul _), integral_const_mul,
      integral_const_mul, hred, hred]
  -- each mode converges
  have hlimi : ∀ i, Tendsto (fun r => f r i) (𝓝[>] 0)
      (𝓝 (cE i * (ψ u' * collarCoef h oY.opposite G (ξE i) (-u')) +
        cO i * (ψ u' * collarCoef h oY.opposite G (ξO i) (-u')))) := fun i => by
    have tE := tendsto_setInt_neckPushT_adjProfile (hχ := hχ) hc W hWV hWs hR hAW hχA hwS hwV
      hKm hAK hKs (ξE i) (lam i) hψ hψ0 hψε φ hu' fun hl hu0 => (hAPSc i hl hu0).1
    have tO := tendsto_setInt_neckPushT_adjProfile (hχ := hχ) hc W hWV hWs hR hAW hχA hwS hwV
      hKm hAK hKs (ξO i) (lam i) hψ hψ0 hψε φ hu' fun hl hu0 => (hAPSc i hl hu0).2
    refine ((tE.const_mul (cE i)).add (tO.const_mul (cO i))).congr' ?_
    filter_upwards with r
    simp only [f]
    rw [hred, hred]
  -- the uniform bound
  have hbnd : ∀ r, 0 < r → ∀ i, ‖f r i‖ ≤ 3 * bE i + 3 * bO i := fun r hr i => by
    have bE' := abs_integral_apsKernelAdj_mul_le (lam i)
      (f := fun u => cE i * (ψ u * collarCoef h oY.opposite G (ξE i) (-u))) (hdE i) hu' hr
    have bO' := abs_integral_apsKernelAdj_mul_le (lam i)
      (f := fun u => cO i * (ψ u * collarCoef h oY.opposite G (ξO i) (-u))) (hdO i) hu' hr
    have eE : cE i * (∫ u in Ioi (0 : ℝ), apsHeatKernelAdj (lam i) r u u' *
        (ψ u * collarCoef h oY.opposite G (ξE i) (-u))) = ∫ u in Ioi (0 : ℝ), apsHeatKernelAdj (lam i) r u u' *
        (cE i * (ψ u * collarCoef h oY.opposite G (ξE i) (-u))) := by
      rw [← integral_const_mul]
      congr 1
      funext u
      ring
    have eO : cO i * (∫ u in Ioi (0 : ℝ), apsHeatKernelAdj (lam i) r u u' *
        (ψ u * collarCoef h oY.opposite G (ξO i) (-u))) = ∫ u in Ioi (0 : ℝ), apsHeatKernelAdj (lam i) r u u' *
        (cO i * (ψ u * collarCoef h oY.opposite G (ξO i) (-u))) := by
      rw [← integral_const_mul]
      congr 1
      funext u
      ring
    rw [Real.norm_eq_abs]
    simp only [f]
    rw [eE, eO]
    exact (abs_add_le _ _).trans (add_le_add bE' bO')
  -- interchange for each `0 < r < 1`
  have hswap : ∀ r ∈ Ioo (0 : ℝ) 1, ∫ x in K, fibrePair4 WM g φ x
      (neckWeight c ψ x • cylKernel4Minus WY WM h oY c c.symm r x x' b)
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g = ∑' i, f r i := fun r hr => by
    obtain ⟨m, hm, hm0, hdom⟩ := exists_apsMode_uniform_le h oY hr.1 hr.2.le
    set O : Set ℝ := Ioi (R / 2) ∪ Iio (-ε)
    have z0 : ∀ u ∈ O, ψ u = 0 := fun u hu => hu.elim (hψ0 u) (hψε u)
    have hoff : ∀ u, u ∉ Icc (-ε) (R / 2) → u ∈ O := fun u hu => by
      simp only [mem_Icc, not_and_or, not_le] at hu
      rcases hu with hu | hu
      · exact Or.inr hu
      · exact Or.inl hu
    obtain ⟨B0, hB00, hB0⟩ := exists_abs_le_of_eq_zero_off hψ.continuous
      fun u hu => z0 u (hoff u hu)
    obtain ⟨BH, hBH⟩ := hK.exists_bound_of_continuousOn (continuous_fibrePair4 WM g φ).continuousOn
    have hEc : ContinuousOn (fun p => embPlus WY WM h oY.opposite c.symm (c p))
        ((univ : Set Y) ×ˢ Icc (-R / 2) ε) :=
      (continuousOn_embPlus WY WM h oY.opposite c.symm c.open_target c.symm.contMDiffOn).comp
        (c.toOpenPartialHomeomorph.continuousOn.mono hwS)
        fun p hp => c.toPartialEquiv.map_source (hwS hp)
    obtain ⟨BE, hBE⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn hEc
    obtain ⟨C1, hC10, hC1⟩ := exists_abs_collarColumnOpp_term_le WY WM h oY oY.opposite g o c hc hwS hwV hKs φ
      hBH hBE (y' := y') e e'
    have hPdom : ∀ i s y, s ≤ 0 → |adjProfile ψ (lam i) u' r s| *
        Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') ≤ B0 * m i := by
      intro i s y hs
      have hk := (hdom i r le_rfl hr.2.le (-s) u' y y' (neg_nonneg.mpr hs) hu').2.1
      change |ψ (-s) * apsHeatKernelAdj (lam i) r (-s) u'| * _ ≤ _
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hB0 _) hk (by positivity) hB00
    have hTb : ∀ i, ∀ x ∈ K, |T r i x| ≤ C1 * (B0 * m i) := fun i x hx =>
      hC1 (fun i => contDiff_adjProfile hψ (lam i) u' r)
        (fun i s hs => adjProfile_eq_zero_off hψ0 hψε (lam i) u' r hs) hPdom i x hx
    have hsum : Summable fun i => ∫ x, ‖T r i x‖ ∂μ := by
      refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => norm_nonneg _)
        (fun i => ?_) ((hm.mul_left (C1 * B0)).mul_right (μ.real univ))
      calc ∫ x, ‖T r i x‖ ∂μ ≤ ∫ _x, C1 * (B0 * m i) ∂μ :=
            integral_mono_ae ((hTc r i).norm.continuousOn.integrableOn_compact hK)
              (integrable_const _) ((ae_restrict_iff' hKm).mpr
                (Eventually.of_forall fun x hx => by
                  simp only [Real.norm_eq_abs]; exact hTb i x hx))
        _ = C1 * B0 * m i * μ.real univ := by
            rw [integral_const, smul_eq_mul]
            ring
    have hTi : ∀ i, Integrable (T r i) μ := fun i =>
      (hTc r i).continuousOn.integrableOn_compact hK
    rw [show (∑' i, f r i) = ∑' i, ∫ x, T r i x ∂μ from tsum_congr fun i => (hTf r i).symm,
      integral_tsum_of_summable_integral_norm hTi hsum]
    refine setIntegral_congr_fun hKm fun x hx => ?_
    exact ((hasSum_cylColumnMinus WY WM h oY g o c hc hwS hwV hKs φ hψ hψ0 hψε hr.1 hr.2.le hu' hx' b
      hx).tsum_eq).symm
  have hlim := tendsto_tsum_of_dominated_convergence ((hbE.mul_left 3).add (hbO.mul_left 3))
    hlimi (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hbnd r hr)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
  exact (hswap r hr).symm

end CylColumnDeltaLimitMinus

end Collar

namespace Collar

section CollarCoefFormulaOpp

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

/-- **Even mode coefficients for the reversed orientation**: for `G ∈ Ω⁺` of the time-first
orientation of `−o_Y`, `collarCoef_{−o_Y} G (ξᵢ ev) s = 2 ⟨ξᵢ, (G₀, G₂)|_s⟩_{L²}` (`ξᵢ` the
`B_{o_Y}` eigenbasis). -/
theorem collarCoef_evenModeTupleOpp
    {G : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hG : G ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY.opposite)).plus)
    (i : evenSigIdx h oY) (s : ℝ) :
    collarCoef h oY.opposite G (evenModeTuple (evenSigForm h oY i)) s =
      2 * inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (slice s G.1, slice s G.2.2.1)) := by
  rw [collarCoef_eq_of_plus h oY.opposite _ hG, ← (evenSigEigenvalue_spec h oY).1 i,
    inner_evenFormToL2]
  simp only [evenModeTuple, metricFormL2Inner_zero_left, add_zero, sub_zero]

/-- **Odd mode coefficients for the reversed orientation**: for `G ∈ Ω⁺` of the time-first
orientation of `−o_Y`, `collarCoef_{−o_Y} G (S ξᵢ odd) s = 2 ⟨ξᵢ, (oddPart_{o_Y} G)|_s⟩_{L²}`
(`S` the star identification of `o_Y`). -/
theorem collarCoef_oddModeTupleOpp
    {G : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hG : G ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY.opposite)).plus)
    (i : evenSigIdx h oY) (s : ℝ) :
    collarCoef h oY.opposite G (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))) s =
      2 * inner ℝ (evenSigBasis h oY i)
        (evenFormToL2 h (slice s (oddPart h oY G).1, slice s (oddPart h oY G).2)) := by
  rw [collarCoef_eq_of_plus h oY.opposite _ hG, ← evenOddStar_symm_slices_eq_oddPart,
    ← (evenSigEigenvalue_spec h oY).1 i, inner_evenFormToL2]
  generalize evenSigForm h oY i = ξ
  obtain ⟨a, c⟩ := ξ
  rw [evenOddStar_symm_apply, evenOddStar_apply]
  simp only [oddModeTuple, metricFormL2Inner_zero_left, zero_add, add_zero]
  have key : ∀ γ : DifferentialForm (𝓡 3) Y 3,
      metricFormL2Inner h a (metricHodgeStar3Three h oY γ) =
        metricFormL2Inner h (metricHodgeStar3Zero h oY a) γ := fun γ => by
    conv_rhs => rw [← metricHodgeStar3Zero_three h oY γ]
    simp only [metricFormL2Inner, metricExteriorInnerAt_metricHodgeStar3Zero]
  have h1 : metricFormL2Inner h a (metricHodgeStar3Three h oY (-slice s G.2.2.2.1)) =
      -metricFormL2Inner h (metricHodgeStar3Zero h oY a) (slice s G.2.2.2.1) := by
    rw [key, show -slice s G.2.2.2.1 = (-1 : ℝ) • slice s G.2.2.2.1 from (neg_one_smul ℝ _).symm,
      metricFormL2Inner_smul_right]
    ring
  have h2 : metricFormL2Inner h c (metricHodgeStar3One h oY (slice s G.2.1)) =
      metricFormL2Inner h (metricHodgeStar3Two h oY c) (slice s G.2.1) := by
    conv_rhs => rw [← metricHodgeStar3Two_one h oY (slice s G.2.1)]
    rw [metricFormL2Inner_metricHodgeStar3Two]
  rw [h1, h2]
  ring

end CollarCoefFormulaOpp

end Collar

namespace Collar

section CylColumnDeltaLimitMinusPlus

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The δ-limit of the cut-off `Ω⁻` cylinder column against `Ω⁺(o)` tests** (mode-sum form;
neck of `−o_Y`, so `o` is the reversal of the original orientation and `Ω⁺(o)` the original `Ω⁻`):
`∫_K ⟪φ, Ψ K̃⁻_r(·, x′) b⟫ → Σᵢ (cᵢ ψ(u′) m_i^ev(-u′) + dᵢ ψ(u′) m_i^odd(-u′))` as `r → 0⁺`, for every
`φ ∈ Ω⁺(M)` whose collar coefficients vanish at `s = 0` for the modes with `λ_i < 0` (the adjoint
condition, needed only when `u′ = 0`).
The modes are dominated by the uniform rapid decay of the slice coefficients of `χ c^*φ`. -/
theorem tendsto_setInt_cylColumnMinus_of_plus (hc : IsometricNeckOn c h oY.opposite g o V)
    (hχV : tsupport χ ⊆ V) (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {R ε : ℝ} (hR : 0 < R)
    (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W) (hχA : ∀ p ∈ (univ : Set Y) ×ˢ Ioc (-R) 0, χ p = 1)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {K : Set M} (hK : IsCompact K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0)
    {φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4} (hφ : φ ∈ (signatureComplex4 g o).plus)
    {y' : Y} {u' : ℝ} (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y', -u'))
    (b : Whitney.FormFibre4 WM.n)
    (hAPSc : ∀ i, evenSigEigenvalue h oY i < 0 → u' = 0 →
      collarCoef h oY.opposite (collarPullT c χ hχ φ) (evenModeTuple (evenSigForm h oY i)) 0 = 0 ∧
      collarCoef h oY.opposite (collarPullT c χ hχ φ)
        (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))) 0 = 0) :
    Tendsto (fun r => ∫ x in K, fibrePair4 WM g φ x
        (neckWeight c ψ x • cylKernel4Minus WY WM h oY c c.symm r x x' b)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) (𝓝[>] 0)
      (𝓝 (∑' i, (WY.pairCovec h (evenSigForm h oY i) y' (extrEven WY WM c (y', -u') b) *
          (ψ u' * collarCoef h oY.opposite (collarPullT c χ hχ φ) (evenModeTuple (evenSigForm h oY i))
            (-u')) +
        WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' (extrOdd WY WM c (y', -u') b) *
          (ψ u' * collarCoef h oY.opposite (collarPullT c χ hχ φ)
            (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))) (-u'))))) := by
  set G := collarPullT c χ hχ φ
  have hG := collarPullT_mem_plus (hχ := hχ) hc hχV hφ
  have hL : IsCompact (Icc (-R / 2) ε) := isCompact_Icc
  obtain ⟨Cc, qc, hCc0, hCc⟩ := exists_abs_pairCovec_le_poly WY h oY (extrEven WY WM c (y', -u') b)
  obtain ⟨Cd, qd, hCd0, hCd⟩ := exists_abs_oddPairCovec_le_poly WY h oY
    (extrOdd WY WM c (y', -u') b)
  have hψoff : ∀ u, u ∉ Icc (-ε) (R / 2) → ψ u = 0 := fun u hu => by
    simp only [mem_Icc, not_and_or, not_le] at hu
    rcases hu with hu | hu
    · exact hψε u hu
    · exact hψ0 u hu
  obtain ⟨Bψ, hBψ0, hBψ⟩ := exists_abs_le_of_eq_zero_off hψ.continuous hψoff
  obtain ⟨bE0, hbE0s, hbE0n, hbE0⟩ := exists_summable_evenCoef_slice h oY (G.1, G.2.2.1) hL (2 * qc)
  obtain ⟨bO0, hbO0s, hbO0n, hbO0⟩ := exists_summable_evenCoef_slice h oY (oddPart h oY G) hL
    (2 * qd)
  have hdom : ∀ {C₁ : ℝ} {q : ℕ} {B₀ : ℝ} (cv coef : ℝ) (i : evenSigIdx h oY) (u : ℝ),
      0 ≤ C₁ → 0 ≤ B₀ → |cv| ≤ C₁ * (evenSigEigenvalue h oY i ^ 2 + 2) ^ q →
      (u ∈ Icc (-ε) (R / 2) → |coef| * (1 + |evenSigEigenvalue h oY i|) ^ (2 * q) ≤ B₀) →
      |cv * (ψ u * (2 * coef))| ≤ C₁ * 2 ^ q * Bψ * 2 * B₀ := by
    intro C₁ q B₀ cv coef i u hC₁ hB₀ hcv hcoef
    by_cases hu : u ∈ Icc (-ε) (R / 2)
    · have hp := sq_add_two_pow_le (evenSigEigenvalue h oY i) q
      have h1 : |cv| ≤ C₁ * 2 ^ q * (1 + |evenSigEigenvalue h oY i|) ^ (2 * q) := by
        refine hcv.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hp hC₁
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      have h2 := hcoef hu
      calc |cv| * (|ψ u| * (2 * |coef|))
          ≤ (C₁ * 2 ^ q * (1 + |evenSigEigenvalue h oY i|) ^ (2 * q)) * (Bψ * (2 * |coef|)) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right (hBψ u) (by positivity)) (by positivity)
              (by positivity)
        _ = C₁ * 2 ^ q * Bψ * 2 *
              (|coef| * (1 + |evenSigEigenvalue h oY i|) ^ (2 * q)) := by ring
        _ ≤ C₁ * 2 ^ q * Bψ * 2 * B₀ := mul_le_mul_of_nonneg_left h2 (by positivity)
    · rw [hψoff u hu, zero_mul, mul_zero, abs_zero]
      positivity
  refine tendsto_setIntegral_cylColumnMinus WY WM hc W hWV hWs hR hAW hχA hwS hwV hK hAK hKs hψ hψ0
    hψε φ hu' hx' b hAPSc (bE := fun i => Cc * 2 ^ qc * Bψ * 2 * bE0 i)
    (bO := fun i => Cd * 2 ^ qd * Bψ * 2 * bO0 i) (hbE0s.mul_left _) (hbO0s.mul_left _)
    (fun i u => ?_) (fun i u => ?_)
  · rw [collarCoef_evenModeTupleOpp h oY hG i (-u)]
    exact hdom _ _ i u hCc0 (hbE0n i) (hCc i y') fun hu =>
      hbE0 i (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · rw [collarCoef_oddModeTupleOpp h oY hG i (-u)]
    exact hdom _ _ i u hCd0 (hbO0n i) (hCd i y') fun hu =>
      hbO0 i (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩

end CylColumnDeltaLimitMinusPlus

end Collar

end IndexTheory

import IndexTheory.Geometry.CollarColumnStrong
import IndexTheory.Geometry.CollarColumnTimeDeriv

/-!
# The squared signature operator on collar mode columns

The squared signature operator applied to a pushed collar mode column is the pushed column of the
profile `-f'' + λ² f`, and series of such columns can be integrated termwise.
-/
noncomputable section
open Set MeasureTheory Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

namespace Collar

section ModeD2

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

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [IsManifold (𝓡 3) ∞ Y] [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
/-- The `D²`-profile `-f″ + λ² f` of a profile vanishing off the window vanishes off it. -/
theorem modeD2Profile_eq_zero_off {f : ℝ → ℝ} {R ε : ℝ}
    (hf0 : ∀ s, s < -R / 2 ∨ ε < s → f s = 0) (lam : ℝ) {s : ℝ} (hs : s < -R / 2 ∨ ε < s) :
    -deriv (deriv f) s + lam ^ 2 * f s = 0 := by
  set O : Set ℝ := {s | s < -R / 2 ∨ ε < s}
  have hO : IsOpen O := (isOpen_lt continuous_id continuous_const).union
    (isOpen_lt continuous_const continuous_id)
  have h1 : ∀ u ∈ O, deriv f u = 0 := fun u hu => deriv_eq_zero_of_eqOn_zero hO hf0 hu
  have h2 := deriv_eq_zero_of_eqOn_zero hO h1 (u := s) hs
  rw [h2, hf0 s hs]
  ring

omit [SigmaCompactSpace M] in
/-- **`D²` of a pushed mode form**: `D²(push modeForm(f) ξ) = push modeForm(-f″ + λ² f) ξ` for a
`B`-eigenform `ξ` and a profile vanishing off the window. -/
theorem dirac_dirac_neckPushT_modeForm (hc : IsometricNeckOn c h oY g o V) {R ε : ℝ}
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ s, s < -R / 2 ∨ ε < s → f s = 0)
    {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} {lam : ℝ} (hξ : IsBEigen h oY ξ lam) :
    (signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
        (neckPushT c (modeForm h oY f hf ξ))) =
      neckPushT c (modeForm h oY (fun s => -deriv (deriv f) s + lam ^ 2 * f s)
        (((hf.iterate_deriv 2 : ContDiff ℝ ∞ (deriv (deriv f))).neg).add
          (contDiff_const.mul hf)) ξ) := by
  set C := signatureComplex4 (productMetric h) (timeFirstOrientation h oY)
  have hO : IsOpen {p : Y × ℝ | p.2 < -R / 2 ∨ ε < p.2} :=
    (isOpen_lt continuous_snd continuous_const).union (isOpen_lt continuous_const continuous_snd)
  have hv := modeForm_vanishesOn h oY f hf ξ (O := {p | p.2 < -R / 2 ∨ ε < p.2})
    fun p hp => hf0 p.2 hp
  have hs0 := tupleNeckSupportedIn_of_vanishes (c := c) (V := V) hwS hwV hv
  have hs1 := tupleNeckSupportedIn_of_vanishes (c := c) (V := V) hwS hwV
    (hv.dirac (productMetric h) (timeFirstOrientation h oY) hO)
  rw [← neckPushT_dirac hc hs0, ← neckPushT_dirac hc hs1, dirac_dirac_modeForm h oY hξ f hf]

/-- **Per-mode Green identity for the `D²`-profile**: for tests vanishing near `∂K`,
`∫_K ⟪push modeForm(-f″ + λ² f) ξ, φ⟫ = ∫_K ⟪push modeForm(f) ξ, D²φ⟫`. -/
theorem setIntegral_neckPushT_modeD2 (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {U : Set (Y × ℝ)} (hU : IsOpen U)
    (hUS : U ⊆ c.source) (hχU : ∀ p ∈ U, χ p = 1) {R ε : ℝ} (hR : 0 < R)
    (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U) (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {K : Set M} (hK : MeasurableSet K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ s, s < -R / 2 ∨ ε < s → f s = 0)
    {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} {lam : ℝ} (hξ : IsBEigen h oY ξ lam)
    (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) {δ : ℝ} (hδ : 0 < δ)
    (hφ0 : TupleVanishesOn (collarPullT c χ hχ φ) {p | -δ < p.2}) :
    ∫ x in K, tupleInnerAt g x (neckPushT c (modeForm h oY
        (fun s => -deriv (deriv f) s + lam ^ 2 * f s)
        (((hf.iterate_deriv 2 : ContDiff ℝ ∞ (deriv (deriv f))).neg).add
          (contDiff_const.mul hf)) ξ)) φ
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g =
      ∫ x in K, tupleInnerAt g x (neckPushT c (modeForm h oY f hf ξ))
        ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ))
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g := by
  have hv := modeForm_vanishesOn h oY f hf ξ (O := {p | p.2 < -R / 2 ∨ ε < p.2})
    fun p hp => hf0 p.2 hp
  rw [setIntegral_green_neckPushT (hχ := hχ) hc hχV W hWV hWs hU hUS hχU hR hAU hAW hwS hwV hK hAK
    hKs hv φ hδ hφ0, dirac_dirac_neckPushT_modeForm hc hwS hwV hf hf0 hξ]

end ModeD2

end Collar

namespace Collar

section ModeColumnIntegral

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include WM in
/-- **A pushed two-sided mode column tested against `H` on `K`, as a series of mode integrals.**
For profiles `f_i` vanishing off the window and dominated by a summable `m_i` (against the mode
densities), with coefficients `⟨φ_i(y′), e⟩`, `⟨⋆φ_i(y′), e′⟩`:
`∫_K ⟪push W, H⟫ = Σ_i (cᵢ ∫_K ⟪push modeForm(f_i) ξᵢ, H⟫ + dᵢ ∫_K ⟪push modeForm(f_i) ηᵢ, H⟫)`. -/
theorem hasSum_setIntegral_modeColumn {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V)
    {R ε : ℝ} (hR : 0 < R) (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V) {K : Set M} (hK : IsCompact K)
    (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    (H : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4)
    {f : evenSigIdx h oY → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hf0 : ∀ i s, s < -R / 2 ∨ ε < s → f i s = 0) {m : evenSigIdx h oY → ℝ} (hm : Summable m)
    {y' : Y} (hdom : ∀ i s y, s ≤ 0 → |f i s| *
      Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') ≤ m i)
    (e : Whitney.Data.EvenFibre WY.n) (e' : Whitney.Data.OddFibre WY.n)
    (hdA : ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
      (fun i s => WY.pairCovec h (evenSigForm h oY i) y' e * f i s))
    (hdB : ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY) (fun i s =>
        WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' * f i s)) :
    HasSum (fun i => WY.pairCovec h (evenSigForm h oY i) y' e *
        (∫ x in K, tupleInnerAt g x (neckPushT c (modeForm h oY (f i) (hf i)
          (evenModeTuple (evenSigForm h oY i)))) H
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) +
      WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
        ∫ x in K, tupleInnerAt g x (neckPushT c (modeForm h oY (f i) (hf i)
          (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))))) H
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g)
      (∫ x in K, tupleInnerAt g x
        (neckPushT c (modeSeriesPlus h oY hdA + modeSeriesPlus h oY hdB)) H
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) := by
  classical
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  set μ := (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g).restrict K
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have : Countable (evenSigIdx h oY) := countable_evenSigIdx h oY
  set W := modeSeriesPlus h oY hdA + modeSeriesPlus h oY hdB with hWdef
  have hP0' : ∀ (a : ℝ) i s, s < -R / 2 ∨ ε < s → a * f i s = 0 := fun a i s hs => by
    rw [hf0 i s hs, mul_zero]
  have hsA := tupleNeckSupportedIn_modeSeriesPlus h oY c hwS hwV hdA fun i s hs => hP0' _ i s hs
  have hsB := tupleNeckSupportedIn_modeSeriesPlus h oY c hwS hwV hdB fun i s hs => hP0' _ i s hs
  -- summability of the Whitney kernel coefficients
  obtain ⟨Cc, hCc0, hCc⟩ := WY.exists_norm_pairKernel_le h
  have hsE : ∀ s y, s ≤ 0 → Summable fun i =>
      WY.modeKernelTerm h (f i s) (evenSigForm h oY i) y y' := fun s y hs =>
    summable_evenModeKernelTerm WY h oY hm fun i => hdom i s y hs
  have hsO : ∀ s y, s ≤ 0 → Summable fun i =>
      WY.oddModeKernelTerm h (f i s) (evenOddStar h oY (evenSigForm h oY i)) y y' :=
    fun s y hs => summable_oddModeKernelTerm WY h oY hm fun i => hdom i s y hs
  -- the Whitney value of the column
  let Val' : M → Whitney.FormFibre4 WM.n := fun x =>
    if x ∈ c.target ∧ -R / 2 ≤ (c.symm x).2 ∧ (c.symm x).2 ≤ ε then
      embPlus WY WM h oY c.symm x ((1 : ℝ) •
        ((∑' i, WY.modeKernelTerm h (f i (c.symm x).2) (evenSigForm h oY i) (c.symm x).1 y') e,
          (∑' i, WY.oddModeKernelTerm h (f i (c.symm x).2)
            (evenOddStar h oY (evenSigForm h oY i)) (c.symm x).1 y') e'))
    else 0
  have hgen : ∀ x ∈ K, formVec4 WM (neckPushT c W) x = Val' x := fun x hx =>
    formVec4_modeColumn_gen WY WM h oY g o c hc hwS hwV hKs e e' hf0 (fun _ => 1) f
      (fun i s _ _ _ => (one_mul _).symm) hsE hsO Val'
      (fun y s hp hs1 hs2 _ => by
        have hσ : c.symm (c (y, s)) = (y, s) := c.toPartialEquiv.left_inv hp
        have hct : c (y, s) ∈ c.target := c.toPartialEquiv.map_source hp
        simp only [Val', hσ, hct, hs1, hs2, and_self, ↓reduceIte])
      (fun x hx => by
        simp only [Val']
        split_ifs with hcond
        · exfalso
          obtain ⟨h1, h2, h3⟩ := hcond
          rcases hx with hx | hx | hx
          · exact hx h1
          · linarith
          · linarith
        · rfl) hdA hdB hx
  -- pointwise series
  have hpt : ∀ x ∈ K, HasSum (fun i => WY.pairCovec h (evenSigForm h oY i) y' e *
        tupleInnerAt g x (neckPushT c (modeForm h oY (f i) (hf i)
          (evenModeTuple (evenSigForm h oY i)))) H +
      WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
        tupleInnerAt g x (neckPushT c (modeForm h oY (f i) (hf i)
          (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))))) H)
      (tupleInnerAt g x (neckPushT c W) H) := by
    intro x hx
    refine hasSum_collarColumn WY WM h oY g o c hc hwS hwV hKs H hf hf0 (fun _ => 1) f
      (fun i s _ _ _ => (one_mul _).symm) e e' hsE hsO
      (fun x => tupleInnerAt g x (neckPushT c W) H) (fun y s hp hs1 hs2 hs0 => ?_)
      (fun x hx' => ?_) hx
    · have hyK : c (y, s) ∈ K := hAK ⟨(y, s), ⟨mem_univ _, by linarith, hs0⟩, rfl⟩
      have hσ : c.symm (c (y, s)) = (y, s) := c.toPartialEquiv.left_inv hp
      have hct : c (y, s) ∈ c.target := c.toPartialEquiv.map_source hp
      show tupleInnerAt g (c (y, s)) (neckPushT c W) H = _
      rw [← fibrePair4_formVec4 WM g, hgen _ hyK]
      simp only [Val', hσ, hct, hs1, hs2, and_self, ↓reduceIte, one_smul]
    · show tupleInnerAt g x (neckPushT c W) H = 0
      rw [← fibrePair4_formVec4 WM g]
      have hz : formVec4 WM (neckPushT c W) x = 0 := by
        refine formVec4_neckPushT_eq_zero WM c (hsA.add c hsB) fun hxt => ?_
        have hs' := hx'.resolve_left (not_not.mpr hxt)
        exact tupleVanishesOn_add
          (modeSeriesPlus_vanishes_at h oY hdA fun i => hP0' _ i _ hs')
          (modeSeriesPlus_vanishes_at h oY hdB fun i => hP0' _ i _ hs')
      rw [hz, map_zero]
  -- uniform bounds and the exchange of sum and integral
  obtain ⟨BH, hBH⟩ := hK.exists_bound_of_continuousOn (continuous_fibrePair4 WM g H).continuousOn
  have hEc : ContinuousOn (fun p => embPlus WY WM h oY c.symm (c p))
      ((univ : Set Y) ×ˢ Icc (-R / 2) ε) :=
    (continuousOn_embPlus WY WM h oY c.symm c.open_target c.symm.contMDiffOn).comp
      (c.toOpenPartialHomeomorph.continuousOn.mono hwS)
      fun p hp => c.toPartialEquiv.map_source (hwS hp)
  obtain ⟨BE, hBE⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn hEc
  obtain ⟨C1, hC10, hC1⟩ := exists_abs_collarColumn_term_le WY WM h oY g o c hc hwS hwV hKs H
    hBH hBE (y' := y') e e'
  set T : evenSigIdx h oY → M → ℝ := fun i x =>
    WY.pairCovec h (evenSigForm h oY i) y' e *
        tupleInnerAt g x (neckPushT c (modeForm h oY (f i) (hf i)
          (evenModeTuple (evenSigForm h oY i)))) H +
      WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
        tupleInnerAt g x (neckPushT c (modeForm h oY (f i) (hf i)
          (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))))) H
  have hTc : ∀ i, Continuous (T i) := fun i =>
    (continuous_const.mul (continuous_tupleInnerAt_of_smooth _ _)).add
      (continuous_const.mul (continuous_tupleInnerAt_of_smooth _ _))
  have hTb : ∀ i, ∀ x ∈ K, |T i x| ≤ C1 * m i := fun i x hx => hC1 hf hf0 hdom i x hx
  have hsum : Summable fun i => ∫ x, ‖T i x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => norm_nonneg _)
      (fun i => ?_) ((hm.mul_left C1).mul_right (μ.real univ))
    calc ∫ x, ‖T i x‖ ∂μ ≤ ∫ _x, C1 * m i ∂μ :=
          integral_mono_ae ((hTc i).norm.continuousOn.integrableOn_compact hK)
            (integrable_const _) ((ae_restrict_iff' hKm).mpr
              (Eventually.of_forall fun x hx => by
                simp only [Real.norm_eq_abs]; exact hTb i x hx))
      _ = C1 * m i * μ.real univ := by rw [integral_const, smul_eq_mul]; ring
  have hTi : ∀ i, Integrable (T i) μ := fun i => (hTc i).continuousOn.integrableOn_compact hK
  have hint : ∀ (Φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4), Integrable (fun x => tupleInnerAt g x Φ H) μ := fun Φ =>
    (continuous_tupleInnerAt_of_smooth _ _).continuousOn.integrableOn_compact hK
  have hTf : ∀ i, ∫ x, T i x ∂μ = WY.pairCovec h (evenSigForm h oY i) y' e *
        (∫ x in K, tupleInnerAt g x (neckPushT c (modeForm h oY (f i) (hf i)
          (evenModeTuple (evenSigForm h oY i)))) H
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) +
      WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
        ∫ x in K, tupleInnerAt g x (neckPushT c (modeForm h oY (f i) (hf i)
          (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))))) H
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g := fun i => by
    simp only [T]
    rw [integral_add ((hint _).const_mul _) ((hint _).const_mul _), integral_const_mul,
      integral_const_mul]
  have hS := hasSum_integral_of_summable_integral_norm hTi hsum
  rw [show (fun i => ∫ x, T i x ∂μ) = _ from funext hTf] at hS
  convert hS using 1
  refine setIntegral_congr_fun hKm fun x hx => ?_
  exact ((hpt x hx).tsum_eq).symm

end ModeColumnIntegral

end Collar

namespace Collar

section ModeColumnD2

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ EM] [T2Space M] [SigmaCompactSpace M] in
private theorem d2_formVec4_smul (r : ℝ)
    (Φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) (x : M) :
    formVec4 WM (r • Φ) x = r • formVec4 WM Φ x := by
  unfold formVec4
  simp only [Prod.smul_fst, Prod.smul_snd, DifferentialForm.smul_apply]
  rfl

omit [T2Space M] [SigmaCompactSpace M] in
private theorem d2_tupleInnerAt_smul (x : M) (r : ℝ)
    (Φ Ψ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) :
    tupleInnerAt g x (r • Φ) Ψ = r * tupleInnerAt g x Φ Ψ := by
  unfold tupleInnerAt
  simp only [Prod.smul_fst, Prod.smul_snd, DifferentialForm.smul_apply,
    metricExteriorInnerAt_smul_left]
  ring

omit [T2Space Y] [CompactSpace Y] [FiniteDimensional ℝ EM] [SigmaCompactSpace M] in
private theorem d2_neckPushT_smul {V : Set (Y × ℝ)}
    {Φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hΦ : TupleNeckSupportedIn c V Φ) (r : ℝ) : neckPushT c (r • Φ) = r • neckPushT c Φ := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hΦ
  simp only [neckPushT, Prod.smul_fst, Prod.smul_snd, neckPush_smul h0, neckPush_smul h1,
    neckPush_smul h2, neckPush_smul h3, neckPush_smul h4, Prod.smul_mk]

omit [T2Space Y] [CompactSpace Y] in
private theorem d2_vanishes_smul
    {Φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4} {O : Set (Y × ℝ)}
    (hΦ : TupleVanishesOn Φ O) (r : ℝ) : TupleVanishesOn (r • Φ) O := by
  intro p hp
  obtain ⟨a0, a1, a2, a3, a4⟩ := hΦ p hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Prod.smul_fst, Prod.smul_snd, DifferentialForm.smul_apply, a0, a1, a2, a3, a4,
      smul_zero]

include hχ in
/-- **`D²` of a pushed two-sided mode column is the column of the `D²`-profiles**: on `K`,
`ι D²(push W_f) = ι push W_{-f″ + λ² f}`, for profiles vanishing off the window, both families
dominated against the mode densities. -/
theorem formVec4_dirac_dirac_modeColumn {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {U : Set (Y × ℝ)} (hU : IsOpen U)
    (hUS : U ⊆ c.source) (hχU : ∀ p ∈ U, χ p = 1) {R ε : ℝ} (hR : 0 < R)
    (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U) (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {K : Set M} (hK : IsCompact K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {f : evenSigIdx h oY → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hf0 : ∀ i s, s < -R / 2 ∨ ε < s → f i s = 0) {mf mG : evenSigIdx h oY → ℝ}
    (hmf : Summable mf) (hmG : Summable mG) {y' : Y}
    (hdomf : ∀ i s y, s ≤ 0 → |f i s| *
      Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') ≤ mf i)
    (hdomG : ∀ i s y, s ≤ 0 → |-deriv (deriv (f i)) s + evenSigEigenvalue h oY i ^ 2 * f i s| *
      Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') ≤ mG i)
    (e : Whitney.Data.EvenFibre WY.n) (e' : Whitney.Data.OddFibre WY.n)
    (hdA : ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
      (fun i s => WY.pairCovec h (evenSigForm h oY i) y' e * f i s))
    (hdB : ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY) (fun i s =>
        WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' * f i s))
    (hdGA : ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
      (fun i s => WY.pairCovec h (evenSigForm h oY i) y' e *
        (-deriv (deriv (f i)) s + evenSigEigenvalue h oY i ^ 2 * f i s)))
    (hdGB : ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY) (fun i s =>
        WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
          (-deriv (deriv (f i)) s + evenSigEigenvalue h oY i ^ 2 * f i s)))
    {x : M} (hx : x ∈ K) :
    formVec4 WM ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
        (neckPushT c (modeSeriesPlus h oY hdA + modeSeriesPlus h oY hdB)))) x =
      formVec4 WM (neckPushT c (modeSeriesPlus h oY hdGA + modeSeriesPlus h oY hdGB)) x := by
  set Wf := modeSeriesPlus h oY hdA + modeSeriesPlus h oY hdB with hWf
  set WG := modeSeriesPlus h oY hdGA + modeSeriesPlus h oY hdGB with hWG
  have hG : ∀ i, ContDiff ℝ ∞
      (fun s => -deriv (deriv (f i)) s + evenSigEigenvalue h oY i ^ 2 * f i s) := fun i =>
    ((((hf i).iterate_deriv 2 : ContDiff ℝ ∞ (deriv (deriv (f i)))).neg).add
      (contDiff_const.mul (hf i)))
  have hG0 : ∀ i s, s < -R / 2 ∨ ε < s →
      -deriv (deriv (f i)) s + evenSigEigenvalue h oY i ^ 2 * f i s = 0 := fun i s hs =>
    modeD2Profile_eq_zero_off (hf0 i) (evenSigEigenvalue h oY i) hs
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  -- vanishing off the window
  have hvan : ∀ {a : evenSigIdx h oY → ℝ → ℝ}, (∀ i s, s < -R / 2 ∨ ε < s → a i s = 0) →
      ∀ (hA : ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
          (fun i s => WY.pairCovec h (evenSigForm h oY i) y' e * a i s))
        (hB : ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
          (evenSigEigenvalue h oY)
          (fun i s => WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' * a i s)),
      TupleVanishesOn (modeSeriesPlus h oY hA + modeSeriesPlus h oY hB)
        {p | p.2 < -R / 2 ∨ ε < p.2} := by
    intro a ha0 hA hB p hp
    exact tupleVanishesOn_add
      (modeSeriesPlus_vanishes_at h oY hA fun i => by rw [ha0 i p.2 hp, mul_zero])
      (modeSeriesPlus_vanishes_at h oY hB fun i => by rw [ha0 i p.2 hp, mul_zero]) p rfl
  have hvf := hvan hf0 hdA hdB
  have hvG := hvan (a := fun i s => -deriv (deriv (f i)) s + evenSigEigenvalue h oY i ^ 2 * f i s)
    hG0 hdGA hdGB
  rw [← hWf] at hvf
  rw [← hWG] at hvG
  have hsG := tupleNeckSupportedIn_of_vanishes (c := c) (V := V) hwS hwV hvG
  have hpf : Wf ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus :=
    add_mem (modeSeriesPlus_mem_plus h oY hdA) (modeSeriesPlus_mem_plus h oY hdB)
  have hpG : WG ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus :=
    add_mem (modeSeriesPlus_mem_plus h oY hdGA) (modeSeriesPlus_mem_plus h oY hdGB)
  -- the weak identity
  have hweak : ∀ φ ∈ (signatureComplex4 g o).plus, ∀ δ : ℝ, 0 < δ →
      TupleVanishesOn (collarPullT c χ hχ φ) {p | -δ < p.2} →
      ∫ x in K, tupleInnerAt g x (neckPushT c WG) φ
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g =
        ∫ x in K, tupleInnerAt g x ((signatureComplex4 g o).dirac
          ((signatureComplex4 g o).dirac (neckPushT c Wf))) φ
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g := by
    intro φ _ δ hδ hφ0
    have sG := hasSum_setIntegral_modeColumn WY WM h oY g o c hc hR hwS hwV hK hAK hKs φ hG hG0
      hmG hdomG e e' hdGA hdGB
    have sF := hasSum_setIntegral_modeColumn WY WM h oY g o c hc hR hwS hwV hK hAK hKs
      ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ)) hf hf0 hmf hdomf e e'
      hdA hdB
    rw [← setIntegral_green_neckPushT (hχ := hχ) hc hχV W hWV hWs hU hUS hχU hR hAU hAW hwS hwV
      hKm hAK hKs hvf φ hδ hφ0]
    refine sG.unique (sF.congr_fun fun i => ?_)
    have e1 := setIntegral_neckPushT_modeD2 (hχ := hχ) hc hχV W hWV hWs hU hUS hχU hR hAU hAW
      hwS hwV hKm hAK hKs (hf i) (hf0 i)
      (isBEigen_evenModeTuple h oY ((evenSigEigenvalue_spec h oY).2.1 i)) φ hδ hφ0
    have e2 := setIntegral_neckPushT_modeD2 (hχ := hχ) hc hχV W hWV hWs hU hUS hχU hR hAU hAW
      hwS hwV hKm hAK hKs (hf i) (hf0 i)
      (isBEigen_oddModeTuple h oY ((evenSigEigenvalue_spec h oY).2.1 i)) φ hδ hφ0
    rw [← e1, ← e2]
  -- the strong identity
  have hweak' : ∀ φ ∈ (signatureComplex4 g o).plus, ∀ δ : ℝ, 0 < δ →
      TupleVanishesOn (collarPullT c χ hχ φ) {p | -δ < p.2} →
      ∫ x in K, tupleInnerAt g x (neckPushT c ((0 : ℝ) • WG)) φ
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g =
        -(∫ x in K, tupleInnerAt g x ((signatureComplex4 g o).dirac
            ((signatureComplex4 g o).dirac (neckPushT c Wf))) φ
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) -
          ∫ x in K, tupleInnerAt g x (neckPushT c ((-1 : ℝ) • WG)) φ
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g := by
    intro φ hφ δ hδ hφ0
    have := hweak φ hφ δ hδ hφ0
    simp only [d2_neckPushT_smul c hsG, d2_tupleInnerAt_smul, integral_const_mul]
    rw [this]
    ring
  have key := formVec4_strong_of_weak (hχ := hχ) WM hc W hWV hWs hR hAW hwS hwV hK hAK hKs Wf
    ((0 : ℝ) • WG) ((-1 : ℝ) • WG) hvf (d2_vanishes_smul hvG 0) (d2_vanishes_smul hvG (-1)) hpf
    (Submodule.smul_mem _ _ hpG) (Submodule.smul_mem _ _ hpG) hweak' hx
  rw [d2_neckPushT_smul c hsG, d2_neckPushT_smul c hsG, d2_formVec4_smul, d2_formVec4_smul,
    zero_smul, neg_one_smul, sub_neg_eq_add] at key
  exact (neg_add_eq_zero.mp key.symm)

end ModeColumnD2

end Collar

end IndexTheory

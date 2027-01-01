import IndexTheory.Geometry.CollarCylinderH4
import IndexTheory.Geometry.CollarModeColumnData
import IndexTheory.Geometry.CollarPullDirac
import IndexTheory.Geometry.CollarHalfStokes
import IndexTheory.Geometry.CollarHalfBoundary

/-!
# Time derivatives of the strong collar columns

The Whitney values of the smooth collar columns, their pointwise time derivative, its bound, and
differentiation of their pairings under the integral over the manifold.
-/
noncomputable section
open Set MeasureTheory Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

namespace Collar

section CylColumnC1

open SpectralEta ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

omit [T2Space Y] [CompactSpace Y] in
theorem tupleVanishesOn_add
    {Φ Ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4} {O : Set (Y × ℝ)}
    (hΦ : TupleVanishesOn Φ O) (hΨ : TupleVanishesOn Ψ O) : TupleVanishesOn (Φ + Ψ) O := by
  intro p hp
  obtain ⟨a0, a1, a2, a3, a4⟩ := hΦ p hp
  obtain ⟨b0, b1, b2, b3, b4⟩ := hΨ p hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, DifferentialForm.add_apply, a0, a1, a2, a3, a4, b0, b1,
      b2, b3, b4, add_zero]

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M] in
private theorem r1_cylPoint_of_mem {p : Y × ℝ} (hp : p ∈ c.source) :
    cylPoint c.symm (c p) = (-p.2, p.1) := by
  unfold cylPoint
  rw [show c.symm (c p) = p from c.toPartialEquiv.left_inv hp]

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M] in
private theorem r1_cylPoint' {x' : M} {y' : Y} {u' : ℝ} (hx' : c.symm x' = (y', -u')) :
    cylPoint c.symm x' = (u', y') := by
  unfold cylPoint
  rw [hx', neg_neg]

/-- **Whitney slices of an even + odd mode column**: if the coefficients are `c_i = ⟨φ_i(y′), e⟩`,
`d_i = ⟨⋆φ_i(y′), e′⟩` and the profiles satisfy `P_i(s) = r κ_i`, the Whitney slices at `(y, s)` are
`r ((Σ_i κ_i ⟨φ_i(y′),·⟩ ι φ_i(y)) e, (Σ_i κ_i ⟨⋆φ_i(y′),·⟩ ι ⋆φ_i(y)) e′)`. -/
theorem whitneySlices_modeColumn {c d : evenSigIdx h oY → ℝ} {P : evenSigIdx h oY → ℝ → ℝ}
    (hdA : ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
      (fun i s => c i * P i s))
    (hdB : ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY) (fun i s => d i * P i s))
    (κ : evenSigIdx h oY → ℝ) (r : ℝ) {s : ℝ} {y y' : Y} (e : Whitney.Data.EvenFibre WY.n)
    (e' : Whitney.Data.OddFibre WY.n) (hc : ∀ i, c i = WY.pairCovec h (evenSigForm h oY i) y' e)
    (hd : ∀ i, d i = WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e')
    (hP : ∀ i, P i s = r * κ i)
    (hsE : Summable fun i => WY.modeKernelTerm h (κ i) (evenSigForm h oY i) y y')
    (hsO : Summable fun i =>
      WY.oddModeKernelTerm h (κ i) (evenOddStar h oY (evenSigForm h oY i)) y y') :
    whitneySlices WY (modeSeriesPlus h oY hdA + modeSeriesPlus h oY hdB) s y =
      r • ((∑' i, WY.modeKernelTerm h (κ i) (evenSigForm h oY i) y y') e,
        (∑' i, WY.oddModeKernelTerm h (κ i) (evenOddStar h oY (evenSigForm h oY i)) y y') e') := by
  rw [whitneySlices_add]
  have hA := hasSum_whitneySlices_modeSeriesPlus WY h oY hdA s y
  have hB := hasSum_whitneySlices_modeSeriesPlus WY h oY hdB s y
  have hK := ((hsE.hasSum.mapL (ContinuousLinearMap.apply ℝ _ e)).prodMk
    (hsO.hasSum.mapL (ContinuousLinearMap.apply ℝ _ e'))).const_smul r
  have hAB := hA.add hB
  refine (hAB.congr_fun fun i => ?_).unique hK
  simp only [evenModeTuple, oddModeTuple, oddPairVec_zero, pairVec_zero,
    ContinuousLinearMap.apply_apply, Whitney.Data.modeKernelTerm, Whitney.Data.oddModeKernelTerm,
    ContinuousLinearMap.smulRight_apply, hP i, hc i, hd i]
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_zero,
      add_zero, zero_add, smul_smul] <;>
    congr 1 <;> ring

/-- **Generic Whitney value of an even + odd mode column on `K`.** Profiles `P_i` vanishing off
`[-R/2, ε]` and equal to `r(s) κ_i(s)` on its part `s ≤ 0`, coefficients `⟨φ_i(y′), e⟩`,
`⟨⋆φ_i(y′), e′⟩`, and a value `Val` given on the window by the Whitney kernel series and `0` off it:
then `ι^M(push column)(x) = Val x` for `x ∈ K`. -/
theorem formVec4_modeColumn_gen {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) {R ε : ℝ}
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {y' : Y} (e : Whitney.Data.EvenFibre WY.n) (e' : Whitney.Data.OddFibre WY.n)
    {P : evenSigIdx h oY → ℝ → ℝ} (hP0 : ∀ i s, s < -R / 2 ∨ ε < s → P i s = 0)
    (r : ℝ → ℝ) (κ : evenSigIdx h oY → ℝ → ℝ)
    (hPκ : ∀ i s, -R / 2 ≤ s → s ≤ ε → s ≤ 0 → P i s = r s * κ i s)
    (hsE : ∀ s y, s ≤ 0 → Summable fun i => WY.modeKernelTerm h (κ i s) (evenSigForm h oY i) y y')
    (hsO : ∀ s y, s ≤ 0 → Summable fun i =>
      WY.oddModeKernelTerm h (κ i s) (evenOddStar h oY (evenSigForm h oY i)) y y')
    (Val : M → Whitney.FormFibre4 WM.n)
    (hVin : ∀ y s, ((y, s) : Y × ℝ) ∈ c.source → -R / 2 ≤ s → s ≤ ε → s ≤ 0 →
      Val (c (y, s)) = embPlus WY WM h oY c.symm (c (y, s)) (r s •
        ((∑' i, WY.modeKernelTerm h (κ i s) (evenSigForm h oY i) y y') e,
          (∑' i, WY.oddModeKernelTerm h (κ i s) (evenOddStar h oY (evenSigForm h oY i)) y y') e')))
    (hVout : ∀ x, x ∉ c.target ∨ (c.symm x).2 < -R / 2 ∨ ε < (c.symm x).2 → Val x = 0)
    (hdA : ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
      (fun i s => WY.pairCovec h (evenSigForm h oY i) y' e * P i s))
    (hdB : ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY) (fun i s =>
        WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' * P i s))
    {x : M} (hxK : x ∈ K) :
    formVec4 WM (neckPushT c (modeSeriesPlus h oY hdA + modeSeriesPlus h oY hdB)) x = Val x := by
  have hP0' : ∀ (a : ℝ) i s, s < -R / 2 ∨ ε < s → a * P i s = 0 := fun a i s hs => by
    rw [hP0 i s hs, mul_zero]
  have hsA := tupleNeckSupportedIn_modeSeriesPlus h oY c hwS hwV hdA fun i s hs => hP0' _ i s hs
  have hsB := tupleNeckSupportedIn_modeSeriesPlus h oY c hwS hwV hdB fun i s hs => hP0' _ i s hs
  by_cases hin : x ∈ c.target ∧ -R / 2 ≤ (c.symm x).2 ∧ (c.symm x).2 ≤ ε
  · obtain ⟨hxt, hs1, hs2⟩ := hin
    have hpS : c.symm x ∈ c.source := c.toPartialEquiv.map_target hxt
    have hcx : c (c.symm x) = x := c.toPartialEquiv.right_inv hxt
    generalize hq : c.symm x = q at hpS hcx hs1 hs2
    obtain ⟨y, s⟩ := q
    rw [← hcx] at hxK ⊢
    have hs0 : s ≤ 0 := hKs _ hpS hxK hs1 hs2
    have hpV : ((y, s) : Y × ℝ) ∈ V := hwV ⟨mem_univ _, hs1, hs2⟩
    rw [formVec4_neckPushT_of_mem_plus WY WM h oY g o c hc (hsA.add c hsB)
      (Submodule.add_mem _ (modeSeriesPlus_mem_plus h oY _) (modeSeriesPlus_mem_plus h oY _)) hpS
      hpV, hVin y s hpS hs1 hs2 hs0,
      whitneySlices_modeColumn WY h oY hdA hdB (fun i => κ i s) (r s) e e' (fun _ => rfl)
        (fun _ => rfl) (fun i => hPκ i s hs1 hs2 hs0) (hsE s y hs0) (hsO s y hs0)]
  · have hout : x ∉ c.target ∨ (c.symm x).2 < -R / 2 ∨ ε < (c.symm x).2 := by
      by_contra hcon
      rw [not_or, not_or, not_not, not_lt, not_lt] at hcon
      exact hin ⟨hcon.1, hcon.2.1, hcon.2.2⟩
    rw [hVout x hout]
    refine formVec4_neckPushT_eq_zero WM c (hsA.add c hsB) fun hxt => ?_
    have hs' := hout.resolve_left (not_not.mpr hxt)
    exact tupleVanishesOn_add
      (modeSeriesPlus_vanishes_at h oY hdA fun i => hP0' _ i _ hs')
      (modeSeriesPlus_vanishes_at h oY hdB fun i => hP0' _ i _ hs')

/-- **(C1) The strong cylinder column has the parametrix column as its Whitney value**: at every
`x ∈ K`, `ι^M(push W_t)(x) = Ψ(x) K̃_t(x, x′) b`, where `W_t` is the even + odd mode series with
the cylinder coefficients built from `Extr⁺_{σx′} b`. -/
theorem formVec4_cylColumn {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) {R ε : ℝ}
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {y' : Y} {u' : ℝ}
    (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y', -u')) (b : Whitney.FormFibre4 WM.n)
    {x : M} (hxK : x ∈ K) :
    formVec4 WM (neckPushT c
        (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ ht u' y'
            (extrEven WY WM c (y', -u') b)) +
          modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ ht u' y'
            (extrOdd WY WM c (y', -u') b)))) x =
      neckWeight c ψ x • cylKernel4 WY WM h oY c c.symm t x x' b := by
  obtain ⟨m, hm, -, hdom⟩ := exists_apsMode_uniform_le h oY ht ht1
  refine formVec4_modeColumn_gen WY WM h oY g o c hc hwS hwV hKs (extrEven WY WM c (y', -u') b)
    (extrOdd WY WM c (y', -u') b)
    (P := fun i s => modeProfile ψ (evenSigEigenvalue h oY i) u' t s)
    (fun i s hs => modeProfile_eq_zero_off hψ0 hψε _ u' t hs) (fun s => ψ (-s))
    (fun i s => apsHeatKernel (evenSigEigenvalue h oY i) t (-s) u') (fun _ _ _ _ _ => rfl)
    (fun s y hs => summable_evenModeKernelTerm WY h oY hm fun i =>
      (hdom i t le_rfl ht1 (-s) u' y y' (neg_nonneg.mpr hs) hu').1)
    (fun s y hs => summable_oddModeKernelTerm WY h oY hm fun i =>
      (hdom i t le_rfl ht1 (-s) u' y y' (neg_nonneg.mpr hs) hu').1)
    (fun x => neckWeight c ψ x • cylKernel4 WY WM h oY c c.symm t x x' b)
    (fun y s hp _ _ _ => ?_) (fun x hx => ?_)
    (modeData_cylEven WY h oY hψ ht u' y' (extrEven WY WM c (y', -u') b))
    (modeData_cylOdd WY h oY hψ ht u' y' (extrOdd WY WM c (y', -u') b)) hxK
  · rw [neckWeight_apply_of_mem c ψ hp, map_smul]
    unfold cylKernel4
    rw [r1_cylPoint_of_mem c hp, r1_cylPoint' c hx', hx']
    rfl
  · rw [neckWeight_eq_zero c hψ0 hψε hx, zero_smul]

end CylColumnC1

end Collar

namespace Collar

section CylCommColumn

open SpectralEta ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M] in
private theorem r1i_cylPoint_of_mem {p : Y × ℝ} (hp : p ∈ c.source) :
    cylPoint c.symm (c p) = (-p.2, p.1) := by
  unfold cylPoint
  rw [show c.symm (c p) = p from c.toPartialEquiv.left_inv hp]

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M] in
private theorem r1i_cylPoint' {x' : M} {y' : Y} {u' : ℝ} (hx' : c.symm x' = (y', -u')) :
    cylPoint c.symm x' = (u', y') := by
  unfold cylPoint
  rw [hx', neg_neg]

/-- **(C1) for the commutator column**: the Whitney value of the pushed commutator mode series is
the cut-off commutator `ψ″(u) K̃_t b + 2ψ′(u) ∂_uK̃_t b` on `K`. -/
theorem formVec4_cylCommColumn {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) {R ε : ℝ}
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {y' : Y} {u' : ℝ}
    (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y', -u')) (b : Whitney.FormFibre4 WM.n)
    {x : M} (hxK : x ∈ K) :
    formVec4 WM (neckPushT c
        (modeSeriesPlus h oY (modeData_commEven WY h oY hψ ht u' y'
            (extrEven WY WM c (y', -u') b)) +
          modeSeriesPlus h oY (modeData_commOdd WY h oY hψ ht u' y'
            (extrOdd WY WM c (y', -u') b)))) x =
      neckWeight c (deriv (deriv ψ)) x • cylKernel4 WY WM h oY c c.symm t x x' b +
        neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4Du WY WM h oY c c.symm t x x' b := by
  obtain ⟨m, hm, -, hdom⟩ := exists_apsMode_uniform_le h oY ht ht1
  set O : Set ℝ := Ioi (R / 2) ∪ Iio (-ε)
  have hO : IsOpen O := isOpen_Ioi.union isOpen_Iio
  have h0 : ∀ u ∈ O, ψ u = 0 := fun u hu => hu.elim (hψ0 u) (hψε u)
  have h1 : ∀ u ∈ O, deriv ψ u = 0 := fun u hu => deriv_eq_zero_of_eqOn_zero hO h0 hu
  have h2 : ∀ u ∈ O, deriv (deriv ψ) u = 0 := fun u hu => deriv_eq_zero_of_eqOn_zero hO h1 hu
  set κ : evenSigIdx h oY → ℝ → ℝ := fun i s =>
    deriv (deriv ψ) (-s) * apsHeatKernel (evenSigEigenvalue h oY i) t (-s) u' +
      2 * deriv ψ (-s) * apsHeatKernelDu (evenSigEigenvalue h oY i) t (-s) u' with hκ
  have sE := fun s y (hs : s ≤ 0) => summable_evenModeKernelTerm WY h oY hm (y := y) (y' := y')
    (κ := fun i => apsHeatKernel (evenSigEigenvalue h oY i) t (-s) u')
    fun i => (hdom i t le_rfl ht1 (-s) u' y y' (neg_nonneg.mpr hs) hu').1
  have sEd := fun s y (hs : s ≤ 0) => summable_evenModeKernelTerm WY h oY hm (y := y) (y' := y')
    (κ := fun i => apsHeatKernelDu (evenSigEigenvalue h oY i) t (-s) u')
    fun i => (hdom i t le_rfl ht1 (-s) u' y y' (neg_nonneg.mpr hs) hu').2.2.1
  have sO := fun s y (hs : s ≤ 0) => summable_oddModeKernelTerm WY h oY hm (y := y) (y' := y')
    (κ := fun i => apsHeatKernel (evenSigEigenvalue h oY i) t (-s) u')
    fun i => (hdom i t le_rfl ht1 (-s) u' y y' (neg_nonneg.mpr hs) hu').1
  have sOd := fun s y (hs : s ≤ 0) => summable_oddModeKernelTerm WY h oY hm (y := y) (y' := y')
    (κ := fun i => apsHeatKernelDu (evenSigEigenvalue h oY i) t (-s) u')
    fun i => (hdom i t le_rfl ht1 (-s) u' y y' (neg_nonneg.mpr hs) hu').2.2.1
  have hsE : ∀ s y, s ≤ 0 → Summable fun i =>
      WY.modeKernelTerm h (κ i s) (evenSigForm h oY i) y y' := fun s y hs => by
    simp only [hκ, modeKernelTerm_add_smul]
    exact ((sE s y hs).const_smul _).add ((sEd s y hs).const_smul _)
  have hsO : ∀ s y, s ≤ 0 → Summable fun i =>
      WY.oddModeKernelTerm h (κ i s) (evenOddStar h oY (evenSigForm h oY i)) y y' :=
    fun s y hs => by
    simp only [hκ, oddModeKernelTerm_add_smul]
    exact ((sO s y hs).const_smul _).add ((sOd s y hs).const_smul _)
  refine formVec4_modeColumn_gen WY WM h oY g o c hc hwS hwV hKs (extrEven WY WM c (y', -u') b)
    (extrOdd WY WM c (y', -u') b)
    (P := fun i s => modeCommutator ψ (evenSigEigenvalue h oY i) u' t s)
    (fun i s hs => modeCommutator_eq_zero_off hψ0 hψε _ u' t hs) (fun _ => 1) κ
    (fun i s _ _ _ => ?_) hsE hsO
    (fun x => neckWeight c (deriv (deriv ψ)) x • cylKernel4 WY WM h oY c c.symm t x x' b +
      neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4Du WY WM h oY c c.symm t x x' b)
    (fun y s hp _ _ hs0 => ?_) (fun x hx => ?_)
    (modeData_commEven WY h oY hψ ht u' y' (extrEven WY WM c (y', -u') b))
    (modeData_commOdd WY h oY hψ ht u' y' (extrOdd WY WM c (y', -u') b)) hxK
  · rw [one_mul, hκ]
    unfold modeCommutator
    rw [(hasDerivAt_apsHeatKernel (evenSigEigenvalue h oY i) ht (-s) u').deriv]
  · rw [neckWeight_apply_of_mem c _ hp, neckWeight_apply_of_mem c _ hp, one_smul]
    unfold cylKernel4 cylKernel4Du
    rw [r1i_cylPoint_of_mem c hp, r1i_cylPoint' c hx', hx']
    have eE : (∑' i, WY.modeKernelTerm h (κ i s) (evenSigForm h oY i) y y') =
        deriv (deriv ψ) (-s) • apsCylinderKernel WY h oY t (-s, y) (u', y') +
          (2 * deriv ψ (-s)) • apsCylinderKernelDu WY h oY t (-s, y) (u', y') := by
      simp only [hκ, modeKernelTerm_add_smul]
      rw [Summable.tsum_add ((sE s y hs0).const_smul _) ((sEd s y hs0).const_smul _),
        Summable.tsum_const_smul _ (sE s y hs0), Summable.tsum_const_smul _ (sEd s y hs0)]
      rfl
    have eO : (∑' i, WY.oddModeKernelTerm h (κ i s) (evenOddStar h oY (evenSigForm h oY i)) y y') =
        deriv (deriv ψ) (-s) • apsCylinderKernelOdd WY h oY t (-s, y) (u', y') +
          (2 * deriv ψ (-s)) • apsCylinderKernelOddDu WY h oY t (-s, y) (u', y') := by
      simp only [hκ, oddModeKernelTerm_add_smul]
      rw [Summable.tsum_add ((sO s y hs0).const_smul _) ((sOd s y hs0).const_smul _),
        Summable.tsum_const_smul _ (sO s y hs0), Summable.tsum_const_smul _ (sOd s y hs0)]
      rfl
    rw [eE, eO]
    set A := apsCylinderKernel WY h oY t (-s, y) (u', y')
    set AD := apsCylinderKernelDu WY h oY t (-s, y) (u', y')
    set B := apsCylinderKernelOdd WY h oY t (-s, y) (u', y')
    set BD := apsCylinderKernelOddDu WY h oY t (-s, y) (u', y')
    set e := extrEven WY WM c (y', -u') b
    set e' := extrOdd WY WM c (y', -u') b
    set a := deriv (deriv ψ) (-s)
    set d := 2 * deriv ψ (-s)
    have hpair : (((a • A + d • AD) e, (a • B + d • BD) e') :
        Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n) =
        a • (A e, B e') + d • (AD e, BD e') := rfl
    rw [hpair, map_add, map_smul, map_smul]
    rfl
  · have hz : ∀ (w : ℝ → ℝ), (∀ u ∈ O, w u = 0) → neckWeight c w x = 0 := fun w hw =>
      neckWeight_eq_zero c (fun u hu => hw u (Or.inl hu)) (fun u hu => hw u (Or.inr hu)) hx
    rw [hz _ h2, hz (fun u => 2 * deriv ψ u) fun u hu => by rw [h1 u hu, mul_zero], zero_smul,
      zero_smul, add_zero]

end CylCommColumn

end Collar

namespace Collar

section CylColumnTimeDeriv

open SpectralEta ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

/-- **Whitney slices of an even + odd mode column as a series** (generic coefficients). -/
theorem hasSum_whitneySlices_modeColumn {c d : evenSigIdx h oY → ℝ}
    {P : evenSigIdx h oY → ℝ → ℝ}
    (hdA : ModeData h (fun i => evenModeTuple (evenSigForm h oY i))
      (evenSigEigenvalue h oY) (fun i s => c i * P i s))
    (hdB : ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY) (fun i s => d i * P i s)) (s : ℝ) (y : Y) :
    HasSum (fun i =>
      (c i * P i s) • ((WY.pairVec (evenSigForm h oY i) y, 0) :
        Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n) +
      (d i * P i s) • ((0, WY.oddPairVec (evenOddStar h oY (evenSigForm h oY i)) y) :
        Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n))
      (whitneySlices WY (modeSeriesPlus h oY hdA + modeSeriesPlus h oY hdB) s y) := by
  have hVe : ∀ i, ((WY.pairVec ((evenModeTuple (evenSigForm h oY i)).1,
      (evenModeTuple (evenSigForm h oY i)).2.2.1) y,
      WY.oddPairVec ((evenModeTuple (evenSigForm h oY i)).2.1,
        (evenModeTuple (evenSigForm h oY i)).2.2.2) y) :
        Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n) =
      (WY.pairVec (evenSigForm h oY i) y, 0) := fun i => by
    rw [← oddPairVec_zero WY y]
    rfl
  have hVo : ∀ i, ((WY.pairVec ((oddModeTuple (evenOddStar h oY (evenSigForm h oY i))).1,
      (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))).2.2.1) y,
      WY.oddPairVec ((oddModeTuple (evenOddStar h oY (evenSigForm h oY i))).2.1,
        (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))).2.2.2) y) :
        Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n) =
      (0, WY.oddPairVec (evenOddStar h oY (evenSigForm h oY i)) y) := fun i => by
    rw [← pairVec_zero WY y]
    rfl
  rw [whitneySlices_add]
  have h1 := hasSum_whitneySlices_modeSeriesPlus WY h oY hdA s y
  have h2 := hasSum_whitneySlices_modeSeriesPlus WY h oY hdB s y
  simp only [hVe, hVo] at h1 h2
  exact h1.add h2

/-- **Time derivative of the Whitney slices of a mode column** (generic form): for profiles
`P τ i` differentiable in `τ` with derivatives `P' τ i` dominated on an open interval `J`, the slices of
the column at `(y, s)` are differentiable in time, with derivative the slices of the `P'`-column. -/
theorem hasDerivAt_whitneySlices_modeColumn {c d : evenSigIdx h oY → ℝ}
    {P P' : ℝ → evenSigIdx h oY → ℝ → ℝ}
    (hdA : ∀ τ, 0 < τ → ModeData h (fun i => evenModeTuple (evenSigForm h oY i))
      (evenSigEigenvalue h oY) (fun i s => c i * P τ i s))
    (hdB : ∀ τ, 0 < τ → ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY) (fun i s => d i * P τ i s))
    {t : ℝ}
    (hdA' : ModeData h (fun i => evenModeTuple (evenSigForm h oY i))
      (evenSigEigenvalue h oY) (fun i s => c i * P' t i s))
    (hdB' : ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY) (fun i s => d i * P' t i s))
    {J : Set ℝ} (hJ : IsOpen J) (hJc : IsPreconnected J) (htJ : t ∈ J) (hJpos : ∀ τ ∈ J, 0 < τ)
    (s : ℝ) (y : Y)
    (hP : ∀ i τ, τ ∈ J → HasDerivAt (fun σ => P σ i s) (P' τ i s) τ)
    {bnd : evenSigIdx h oY → ℝ} (hbnd : Summable bnd)
    (hb : ∀ i τ, τ ∈ J → ‖(c i * P' τ i s) • ((WY.pairVec (evenSigForm h oY i) y, 0) :
        Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n) +
      (d i * P' τ i s) • ((0, WY.oddPairVec (evenOddStar h oY (evenSigForm h oY i)) y) :
        Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n)‖ ≤ bnd i) :
    HasDerivAt (fun τ => if hτ : 0 < τ then whitneySlices WY
        (modeSeriesPlus h oY (hdA τ hτ) + modeSeriesPlus h oY (hdB τ hτ)) s y else 0)
      (whitneySlices WY (modeSeriesPlus h oY hdA' + modeSeriesPlus h oY hdB') s y) t := by
  have hval := fun τ (hτ : 0 < τ) =>
    hasSum_whitneySlices_modeColumn WY h oY (hdA τ hτ) (hdB τ hτ) s y
  have hvalT := hasSum_whitneySlices_modeColumn WY h oY hdA' hdB' s y
  have hg : ∀ i τ, τ ∈ J → HasDerivAt (fun σ =>
      (c i * P σ i s) • ((WY.pairVec (evenSigForm h oY i) y, 0) :
        Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n) +
      (d i * P σ i s) • ((0, WY.oddPairVec (evenOddStar h oY (evenSigForm h oY i)) y) :
        Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n))
      ((c i * P' τ i s) • ((WY.pairVec (evenSigForm h oY i) y, 0) :
        Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n) +
      (d i * P' τ i s) • ((0, WY.oddPairVec (evenOddStar h oY (evenSigForm h oY i)) y) :
        Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n)) τ := fun i τ hτ =>
    (((hP i τ hτ).const_mul (c i)).smul_const _).add (((hP i τ hτ).const_mul (d i)).smul_const _)
  have hD := hasDerivAt_tsum_of_isPreconnected hbnd hJ hJc hg hb htJ
    (hval t (hJpos t htJ)).summable htJ
  rw [← hvalT.tsum_eq]
  refine hD.congr_of_eventuallyEq ?_
  filter_upwards [hJ.mem_nhds htJ] with τ hτ
  simp only [hJpos τ hτ, ↓reduceDIte]
  exact (hval τ (hJpos τ hτ)).tsum_eq.symm

end CylColumnTimeDeriv

end Collar

namespace Collar

section CylColumnTimeDeriv2

open SpectralEta ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

/-- **Time derivative of the Whitney slices of the cylinder column** at a fixed `(y, s)`, `0 < t < 1`:
the derivative is the slices of the time-derivative column `ψ(-s) ∂_t k`. -/
theorem hasDerivAt_whitneySlices_cylColumn {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (u' : ℝ) (y' : Y)
    (e : Whitney.Data.EvenFibre WY.n) (e' : Whitney.Data.OddFibre WY.n) {t : ℝ} (ht : 0 < t)
    (ht1 : t < 1) (s : ℝ) (y : Y) :
    HasDerivAt (fun τ => if hτ : 0 < τ then whitneySlices WY
        (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ hτ u' y' e) +
          modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ hτ u' y' e')) s y else 0)
      (whitneySlices WY (modeSeriesPlus h oY (modeData_timeEven WY h oY hψ ht u' y' e) +
          modeSeriesPlus h oY (modeData_timeOdd WY h oY hψ ht u' y' e')) s y) t := by
  obtain ⟨Cc, qc, hCc0, hCc⟩ := exists_abs_pairCovec_le_poly WY h oY e
  obtain ⟨Cd, qd, hCd0, hCd⟩ := exists_abs_oddPairCovec_le_poly WY h oY e'
  obtain ⟨Cv, qv, hCv0, hCv⟩ := exists_norm_pairVec_le_poly WY h oY
  obtain ⟨Cw, qw, hCw0, hCw⟩ := exists_norm_oddPairVec_le_poly WY h oY
  obtain ⟨Ck, hCk0, hCk⟩ := exists_abs_kernelTimeDeriv_le (half_pos ht) u' |-s|
  have hJpos : ∀ τ ∈ Ioo (t / 2) 1, 0 < τ := fun τ hτ => lt_trans (half_pos ht) hτ.1
  refine hasDerivAt_whitneySlices_modeColumn WY h oY
    (P := fun τ i s => modeProfile ψ (evenSigEigenvalue h oY i) u' τ s)
    (P' := fun τ i s => modeProfileTimeDeriv ψ (evenSigEigenvalue h oY i) u' τ s)
    (fun τ hτ => modeData_cylEven WY h oY hψ hτ u' y' e)
    (fun τ hτ => modeData_cylOdd WY h oY hψ hτ u' y' e')
    (modeData_timeEven WY h oY hψ ht u' y' e) (modeData_timeOdd WY h oY hψ ht u' y' e')
    isOpen_Ioo isPreconnected_Ioo ⟨by linarith, ht1⟩ hJpos s y
    (fun i τ hτ => hasDerivAt_modeProfileTimeDeriv ψ _ u' (hJpos τ hτ) s)
    ((summable_modePoly_heat h oY (half_pos ht) (qc + qv + qd + qw + 3)).mul_left
      (|ψ (-s)| * Ck * (Cc * Cv + Cd * Cw))) fun i τ hτ => ?_
  set lam := evenSigEigenvalue h oY i
  set X := lam ^ 2 + 2
  have hX1 : 1 ≤ X := by nlinarith [sq_nonneg lam]
  have hk := hCk lam τ (-s) hτ.1.le hτ.2.le le_rfl
  have hP : |modeProfileTimeDeriv ψ lam u' τ s| ≤
      |ψ (-s)| * (Ck * X ^ 3 * Real.exp (-lam ^ 2 * (t / 2))) := by
    unfold modeProfileTimeDeriv
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (hk.trans ?_) (abs_nonneg _)
    have hl : (1 + |lam|) ^ 3 ≤ X ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [sq_abs lam, abs_nonneg lam]) 3
    have he : Real.exp (-lam ^ 2 * τ) ≤ Real.exp (-lam ^ 2 * (t / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg lam, hτ.1])
    gcongr
  have pc : X ^ qc ≤ X ^ (qc + qv + qd + qw) := pow_le_pow_right₀ hX1 (by omega)
  have pv : X ^ qv ≤ X ^ (qc + qv + qd + qw) := pow_le_pow_right₀ hX1 (by omega)
  have pd : X ^ qd ≤ X ^ (qc + qv + qd + qw) := pow_le_pow_right₀ hX1 (by omega)
  have pw : X ^ qw ≤ X ^ (qc + qv + qd + qw) := pow_le_pow_right₀ hX1 (by omega)
  have hc := hCc i y'
  have hd := hCd i y'
  have hv := hCv i y
  have hw := hCw i y
  set Q := |ψ (-s)| * (Ck * X ^ 3 * Real.exp (-lam ^ 2 * (t / 2)))
  have hQ : 0 ≤ Q := by positivity
  have hP0 := abs_nonneg (modeProfileTimeDeriv ψ lam u' τ s)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Prod.norm_def, Prod.norm_def, norm_zero, norm_zero,
    max_eq_left (norm_nonneg _), max_eq_right (norm_nonneg _), Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_mul]
  set S := qc + qv + qd + qw
  have h1 : X ^ qc * X ^ qv ≤ X ^ S := by
    rw [← pow_add]; exact pow_le_pow_right₀ hX1 (by omega)
  have h2 : X ^ qd * X ^ qw ≤ X ^ S := by
    rw [← pow_add]; exact pow_le_pow_right₀ hX1 (by omega)
  calc |WY.pairCovec h (evenSigForm h oY i) y' e| * |modeProfileTimeDeriv ψ lam u' τ s| *
        ‖WY.pairVec (evenSigForm h oY i) y‖ +
      |WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e'| *
        |modeProfileTimeDeriv ψ lam u' τ s| *
        ‖WY.oddPairVec (evenOddStar h oY (evenSigForm h oY i)) y‖
      ≤ (Cc * X ^ qc) * Q * (Cv * X ^ qv) + (Cd * X ^ qd) * Q * (Cw * X ^ qw) :=
        add_le_add (mul_le_mul (mul_le_mul hc hP hP0 (by positivity)) hv (norm_nonneg _)
          (by positivity)) (mul_le_mul (mul_le_mul hd hP hP0 (by positivity)) hw (norm_nonneg _)
          (by positivity))
    _ = Q * (Cc * Cv * (X ^ qc * X ^ qv) + Cd * Cw * (X ^ qd * X ^ qw)) := by ring
    _ ≤ Q * (Cc * Cv * X ^ S + Cd * Cw * X ^ S) := by gcongr
    _ = |ψ (-s)| * Ck * (Cc * Cv + Cd * Cw) * (X ^ (S + 3) * Real.exp (-lam ^ 2 * (t / 2))) := by
        rw [pow_add]; simp only [Q]; ring

end CylColumnTimeDeriv2

end Collar

namespace Collar

section CylColumnTimeM

open SpectralEta ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

/-- Whitney value of a pushed mode column off the window is `0`; on the window it is `Emb⁺` of
the Whitney slices. -/
theorem formVec4_neckPushT_modeColumn_cases {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {c' d' : evenSigIdx h oY → ℝ} {P : evenSigIdx h oY → ℝ → ℝ}
    (hP0 : ∀ i s, s < -R / 2 ∨ ε < s → P i s = 0)
    (hdA : ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
      (fun i s => c' i * P i s))
    (hdB : ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY) (fun i s => d' i * P i s)) {x : M} :
    (x ∈ c.target ∧ -R / 2 ≤ (c.symm x).2 ∧ (c.symm x).2 ≤ ε →
      formVec4 WM (neckPushT c (modeSeriesPlus h oY hdA + modeSeriesPlus h oY hdB)) x =
        embPlus WY WM h oY c.symm x (whitneySlices WY
          (modeSeriesPlus h oY hdA + modeSeriesPlus h oY hdB) (c.symm x).2 (c.symm x).1)) ∧
    (¬ (x ∈ c.target ∧ -R / 2 ≤ (c.symm x).2 ∧ (c.symm x).2 ≤ ε) →
      formVec4 WM (neckPushT c (modeSeriesPlus h oY hdA + modeSeriesPlus h oY hdB)) x = 0) := by
  have hP0' : ∀ (a : ℝ) i s, s < -R / 2 ∨ ε < s → a * P i s = 0 := fun a i s hs => by
    rw [hP0 i s hs, mul_zero]
  have hsA := tupleNeckSupportedIn_modeSeriesPlus h oY c hwS hwV hdA fun i s hs => hP0' _ i s hs
  have hsB := tupleNeckSupportedIn_modeSeriesPlus h oY c hwS hwV hdB fun i s hs => hP0' _ i s hs
  refine ⟨fun ⟨hxt, hs1, hs2⟩ => ?_, fun hin => ?_⟩
  · have hpS : c.symm x ∈ c.source := c.toPartialEquiv.map_target hxt
    have hcx : c (c.symm x) = x := c.toPartialEquiv.right_inv hxt
    have hpV : c.symm x ∈ V := hwV ⟨mem_univ _, hs1, hs2⟩
    have key := formVec4_neckPushT_of_mem_plus WY WM h oY g o c hc (hsA.add c hsB)
      (Submodule.add_mem _ (modeSeriesPlus_mem_plus h oY _) (modeSeriesPlus_mem_plus h oY _))
      (y := (c.symm x).1) (t := (c.symm x).2) hpS hpV
    rw [hcx] at key
    exact key
  · have hout : x ∉ c.target ∨ (c.symm x).2 < -R / 2 ∨ ε < (c.symm x).2 := by
      by_contra hcon
      rw [not_or, not_or, not_not, not_lt, not_lt] at hcon
      exact hin ⟨hcon.1, hcon.2.1, hcon.2.2⟩
    refine formVec4_neckPushT_eq_zero WM c (hsA.add c hsB) fun hxt => ?_
    have hs' := hout.resolve_left (not_not.mpr hxt)
    exact tupleVanishesOn_add
      (modeSeriesPlus_vanishes_at h oY hdA fun i => hP0' _ i _ hs')
      (modeSeriesPlus_vanishes_at h oY hdB fun i => hP0' _ i _ hs')

/-- **Pointwise time derivative of the Whitney column on `M`** (`0 < t < 1`): at every point,
`d/dτ ι^M(push W_τ)(x) = ι^M(push Ẇ_t)(x)`, `Ẇ` the time-derivative column. -/
theorem hasDerivAt_formVec4_cylColumn {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (u' : ℝ) (y' : Y) (e : Whitney.Data.EvenFibre WY.n)
    (e' : Whitney.Data.OddFibre WY.n) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (x : M) :
    HasDerivAt (fun τ => if hτ : 0 < τ then formVec4 WM (neckPushT c
        (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ hτ u' y' e) +
          modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ hτ u' y' e'))) x else 0)
      (formVec4 WM (neckPushT c (modeSeriesPlus h oY (modeData_timeEven WY h oY hψ ht u' y' e) +
          modeSeriesPlus h oY (modeData_timeOdd WY h oY hψ ht u' y' e'))) x) t := by
  have caseC := fun τ (hτ : 0 < τ) => formVec4_neckPushT_modeColumn_cases WY WM h oY g o c hc hwS hwV
    (fun i s hs => modeProfile_eq_zero_off hψ0 hψε (evenSigEigenvalue h oY i) u' τ hs)
    (modeData_cylEven WY h oY hψ hτ u' y' e) (modeData_cylOdd WY h oY hψ hτ u' y' e') (x := x)
  have caseT := formVec4_neckPushT_modeColumn_cases WY WM h oY g o c hc hwS hwV
    (fun i s hs => modeProfileTimeDeriv_eq_zero_off hψ0 hψε (evenSigEigenvalue h oY i) u' t hs)
    (modeData_timeEven WY h oY hψ ht u' y' e) (modeData_timeOdd WY h oY hψ ht u' y' e') (x := x)
  by_cases hin : x ∈ c.target ∧ -R / 2 ≤ (c.symm x).2 ∧ (c.symm x).2 ≤ ε
  · have hfun : (fun τ => if hτ : 0 < τ then formVec4 WM (neckPushT c
        (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ hτ u' y' e) +
          modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ hτ u' y' e'))) x else 0) =
        fun τ => embPlus WY WM h oY c.symm x (if hτ : 0 < τ then whitneySlices WY
          (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ hτ u' y' e) +
            modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ hτ u' y' e'))
            (c.symm x).2 (c.symm x).1 else 0) := by
      funext τ
      by_cases hτ : 0 < τ
      · simp only [hτ, ↓reduceDIte]
        exact (caseC τ hτ).1 hin
      · simp only [hτ, ↓reduceDIte, map_zero]
    rw [hfun, caseT.1 hin]
    exact (embPlus WY WM h oY c.symm x).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_whitneySlices_cylColumn WY h oY hψ u' y' e e' ht ht1 _ _)
  · have hfun : (fun τ => if hτ : 0 < τ then formVec4 WM (neckPushT c
        (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ hτ u' y' e) +
          modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ hτ u' y' e'))) x else 0) = fun _ => 0 := by
      funext τ
      by_cases hτ : 0 < τ
      · simp only [hτ, ↓reduceDIte]
        exact (caseC τ hτ).2 hin
      · simp only [hτ, ↓reduceDIte]
    rw [hfun, caseT.2 hin]
    exact hasDerivAt_const t 0

end CylColumnTimeM

end Collar

namespace Collar

section CylColumnTimeBound

open SpectralEta ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
/-- Norm of one even + odd Whitney term with a common scalar factor. -/
theorem norm_modeTerm_le {a b q : ℝ} {v : Whitney.Data.EvenFibre WY.n}
    {w : Whitney.Data.OddFibre WY.n} :
    ‖(a * q) • ((v, 0) : Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n) +
      (b * q) • ((0, w) : Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n)‖ ≤
      |q| * (|a| * ‖v‖ + |b| * ‖w‖) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Prod.norm_def, Prod.norm_def, norm_zero, norm_zero,
    max_eq_left (norm_nonneg _), max_eq_right (norm_nonneg _), Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_mul]
  linarith [abs_nonneg q]

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
/-- Algebra of the term bounds: polynomial coefficients and vectors, a Gaussian-in-`λ` profile. -/
theorem norm_modeTerm_le_poly {a b q X Cc Cd Cv Cw Q E : ℝ} {qc qd qv qw : ℕ}
    {v : Whitney.Data.EvenFibre WY.n} {w : Whitney.Data.OddFibre WY.n} (hX : 1 ≤ X)
    (hCc : 0 ≤ Cc) (hCd : 0 ≤ Cd) (hCv : 0 ≤ Cv) (hCw : 0 ≤ Cw) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (ha : |a| ≤ Cc * X ^ qc) (hb : |b| ≤ Cd * X ^ qd) (hv : ‖v‖ ≤ Cv * X ^ qv)
    (hw : ‖w‖ ≤ Cw * X ^ qw) (hq : |q| ≤ Q * (X ^ 3 * E)) :
    ‖(a * q) • ((v, 0) : Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n) +
      (b * q) • ((0, w) : Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n)‖ ≤
      Q * (Cc * Cv + Cd * Cw) * (X ^ (qc + qv + qd + qw + 3) * E) := by
  refine (norm_modeTerm_le WY).trans ?_
  have h1 : X ^ qc * X ^ qv ≤ X ^ (qc + qv + qd + qw) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hX (by omega)
  have h2 : X ^ qd * X ^ qw ≤ X ^ (qc + qv + qd + qw) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hX (by omega)
  have hX0 : 0 ≤ X := by linarith
  calc |q| * (|a| * ‖v‖ + |b| * ‖w‖)
      ≤ (Q * (X ^ 3 * E)) * ((Cc * X ^ qc) * (Cv * X ^ qv) + (Cd * X ^ qd) * (Cw * X ^ qw)) := by
        gcongr
    _ = (Q * (X ^ 3 * E)) * (Cc * Cv * (X ^ qc * X ^ qv) + Cd * Cw * (X ^ qd * X ^ qw)) := by ring
    _ ≤ (Q * (X ^ 3 * E)) * (Cc * Cv * X ^ (qc + qv + qd + qw) +
          Cd * Cw * X ^ (qc + qv + qd + qw)) := by gcongr
    _ = _ := by rw [pow_add]; ring

/-- **Uniform bound for the time-derivative column on `M`**: `‖ι^M(push Ẇ_τ)(x)‖ ≤ B` for all
`x ∈ M` and `τ ∈ [t₀, 1]`. -/
theorem exists_norm_formVec4_timeColumn_le {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (u' : ℝ) (y' : Y) (e : Whitney.Data.EvenFibre WY.n)
    (e' : Whitney.Data.OddFibre WY.n) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ B, 0 ≤ B ∧ ∀ τ (hτ : 0 < τ), t₀ ≤ τ → τ ≤ 1 → ∀ x,
      ‖formVec4 WM (neckPushT c (modeSeriesPlus h oY (modeData_timeEven WY h oY hψ hτ u' y' e) +
          modeSeriesPlus h oY (modeData_timeOdd WY h oY hψ hτ u' y' e'))) x‖ ≤ B := by
  obtain ⟨Cc, qc, hCc0, hCc⟩ := exists_abs_pairCovec_le_poly WY h oY e
  obtain ⟨Cd, qd, hCd0, hCd⟩ := exists_abs_oddPairCovec_le_poly WY h oY e'
  obtain ⟨Cv, qv, hCv0, hCv⟩ := exists_norm_pairVec_le_poly WY h oY
  obtain ⟨Cw, qw, hCw0, hCw⟩ := exists_norm_oddPairVec_le_poly WY h oY
  obtain ⟨Ck, hCk0, hCk⟩ := exists_abs_kernelTimeDeriv_le ht₀ u' (|R / 2| + |ε|)
  obtain ⟨Bψ0, hBψ⟩ := (isCompact_Icc (a := -ε) (b := R / 2)).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  set Bψ := max Bψ0 0
  have hψb : ∀ u, |ψ u| ≤ Bψ := fun u => by
    by_cases hu : u ∈ Icc (-ε) (R / 2)
    · exact (Real.norm_eq_abs (ψ u) ▸ hBψ u hu).trans (le_max_left _ _)
    · simp only [mem_Icc, not_and_or, not_le] at hu
      rcases hu with hu | hu
      · rw [hψε u hu, abs_zero]; exact le_max_right _ _
      · rw [hψ0 u hu, abs_zero]; exact le_max_right _ _
  have hEc : ContinuousOn (fun p => embPlus WY WM h oY c.symm (c p))
      ((univ : Set Y) ×ˢ Icc (-R / 2) ε) :=
    (continuousOn_embPlus WY WM h oY c.symm c.open_target c.symm.contMDiffOn).comp
      (c.toOpenPartialHomeomorph.continuousOn.mono hwS) fun p hp => c.toPartialEquiv.map_source (hwS hp)
  obtain ⟨BE0, hBE⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn hEc
  set BE := max BE0 0
  have hbnd : Summable fun i => Bψ * Ck * (Cc * Cv + Cd * Cw) *
      ((evenSigEigenvalue h oY i ^ 2 + 2) ^ (qc + qv + qd + qw + 3) *
        Real.exp (-evenSigEigenvalue h oY i ^ 2 * t₀)) :=
    (summable_modePoly_heat h oY ht₀ (qc + qv + qd + qw + 3)).mul_left _
  have hB0 : 0 ≤ BE * ∑' i, Bψ * Ck * (Cc * Cv + Cd * Cw) *
      ((evenSigEigenvalue h oY i ^ 2 + 2) ^ (qc + qv + qd + qw + 3) *
        Real.exp (-evenSigEigenvalue h oY i ^ 2 * t₀)) :=
    mul_nonneg (le_max_right _ _) (tsum_nonneg fun i => by positivity)
  refine ⟨_, hB0, fun τ hτ hτ0 hτ1 x => ?_⟩
  have cases := formVec4_neckPushT_modeColumn_cases WY WM h oY g o c hc hwS hwV
    (fun i s hs => modeProfileTimeDeriv_eq_zero_off hψ0 hψε (evenSigEigenvalue h oY i) u' τ hs)
    (modeData_timeEven WY h oY hψ hτ u' y' e) (modeData_timeOdd WY h oY hψ hτ u' y' e') (x := x)
  by_cases hin : x ∈ c.target ∧ -R / 2 ≤ (c.symm x).2 ∧ (c.symm x).2 ≤ ε
  · rw [cases.1 hin]
    set s := (c.symm x).2
    set y := (c.symm x).1
    have hsA : |-s| ≤ |R / 2| + |ε| := by
      rw [abs_neg]
      rcases le_total 0 s with h0 | h0
      · rw [abs_of_nonneg h0]; linarith [le_abs_self ε, abs_nonneg (R / 2), hin.2.2]
      · rw [abs_of_nonpos h0]; linarith [le_abs_self (R / 2), abs_nonneg ε, hin.2.1]
    have hE : ‖embPlus WY WM h oY c.symm x‖ ≤ BE := by
      have := hBE (c.symm x) ⟨mem_univ _, hin.2.1, hin.2.2⟩
      have hcx : c (c.symm x) = x := c.toPartialEquiv.right_inv hin.1
      rw [hcx] at this
      exact this.trans (le_max_left _ _)
    have hS := hasSum_whitneySlices_modeColumn WY h oY
      (modeData_timeEven WY h oY hψ hτ u' y' e) (modeData_timeOdd WY h oY hψ hτ u' y' e') s y
    have hterm : ∀ i, ‖(WY.pairCovec h (evenSigForm h oY i) y' e *
          modeProfileTimeDeriv ψ (evenSigEigenvalue h oY i) u' τ s) •
          ((WY.pairVec (evenSigForm h oY i) y, 0) :
            Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n) +
        (WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
          modeProfileTimeDeriv ψ (evenSigEigenvalue h oY i) u' τ s) •
          ((0, WY.oddPairVec (evenOddStar h oY (evenSigForm h oY i)) y) :
            Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n)‖ ≤
        Bψ * Ck * (Cc * Cv + Cd * Cw) *
          ((evenSigEigenvalue h oY i ^ 2 + 2) ^ (qc + qv + qd + qw + 3) *
            Real.exp (-evenSigEigenvalue h oY i ^ 2 * t₀)) := fun i => by
      have hX1 : 1 ≤ evenSigEigenvalue h oY i ^ 2 + 2 := by
        nlinarith [sq_nonneg (evenSigEigenvalue h oY i)]
      have hP : |modeProfileTimeDeriv ψ (evenSigEigenvalue h oY i) u' τ s| ≤
          (Bψ * Ck) * ((evenSigEigenvalue h oY i ^ 2 + 2) ^ 3 *
            Real.exp (-evenSigEigenvalue h oY i ^ 2 * t₀)) := by
        unfold modeProfileTimeDeriv
        rw [abs_mul]
        have hl0 : 1 + |evenSigEigenvalue h oY i| ≤ evenSigEigenvalue h oY i ^ 2 + 2 := by
          nlinarith [sq_abs (evenSigEigenvalue h oY i), abs_nonneg (evenSigEigenvalue h oY i)]
        have hl : (1 + |evenSigEigenvalue h oY i|) ^ 3 ≤ (evenSigEigenvalue h oY i ^ 2 + 2) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hl0 3
        have he : Real.exp (-evenSigEigenvalue h oY i ^ 2 * τ) ≤
            Real.exp (-evenSigEigenvalue h oY i ^ 2 * t₀) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (evenSigEigenvalue h oY i)])
        have hk := hCk (evenSigEigenvalue h oY i) τ (-s) hτ0 hτ1 hsA
        calc |ψ (-s)| * |kernelTimeDeriv (evenSigEigenvalue h oY i) u' τ (-s)|
            ≤ Bψ * (Ck * (1 + |evenSigEigenvalue h oY i|) ^ 3 *
                Real.exp (-evenSigEigenvalue h oY i ^ 2 * τ)) :=
              mul_le_mul (hψb _) hk (abs_nonneg _) (le_max_right _ _)
          _ ≤ Bψ * (Ck * (evenSigEigenvalue h oY i ^ 2 + 2) ^ 3 *
                Real.exp (-evenSigEigenvalue h oY i ^ 2 * t₀)) := by gcongr
          _ = _ := by ring
      exact norm_modeTerm_le_poly WY hX1 hCc0 hCd0 hCv0 hCw0 (by positivity) (Real.exp_pos _).le
        (hCc i y') (hCd i y') (hCv i y) (hCw i y) hP
    generalize whitneySlices WY (modeSeriesPlus h oY (modeData_timeEven WY h oY hψ hτ u' y' e) +
      modeSeriesPlus h oY (modeData_timeOdd WY h oY hψ hτ u' y' e')) s y = Wv at hS ⊢
    have hWv := hS.norm_le_of_bounded hbnd.hasSum hterm
    exact ((embPlus WY WM h oY c.symm x).le_opNorm Wv).trans
      (mul_le_mul hE hWv (norm_nonneg _) (le_max_right _ _))
  · have h0 := cases.2 hin
    rw [h0, norm_zero]
    exact hB0

end CylColumnTimeBound

end Collar

namespace Collar

section CylColumnTimeIntegral

open SpectralEta ModeSeries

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

/-- **Differentiation under the integral for the strong column** (`0 < t < 1`):
`d/dτ ∫_K ⟪ρ_x ι^M(push W_τ)(x), H(x)⟫ = ∫_K ⟪ρ_x ι^M(push Ẇ_t)(x), H(x)⟫`. -/
theorem hasDerivAt_setIntegral_cylColumn_time {V : Set (Y × ℝ)}
    (hc : IsometricNeckOn c h oY g o V) {R ε : ℝ}
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (u' : ℝ) (y' : Y) (e : Whitney.Data.EvenFibre WY.n)
    (e' : Whitney.Data.OddFibre WY.n) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) {K : Set M}
    (hK : IsCompact K)
    (H : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) :
    HasDerivAt (fun τ => ∫ x in K, fibrePair4 WM g H x (if hτ : 0 < τ then formVec4 WM
        (neckPushT c (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ hτ u' y' e) +
          modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ hτ u' y' e'))) x else 0)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g)
      (∫ x in K, fibrePair4 WM g H x (formVec4 WM
        (neckPushT c (modeSeriesPlus h oY (modeData_timeEven WY h oY hψ ht u' y' e) +
          modeSeriesPlus h oY (modeData_timeOdd WY h oY hψ ht u' y' e'))) x)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) t := by
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have : IsFiniteMeasure ((riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨B, hB0, hB⟩ := exists_norm_formVec4_timeColumn_le WY WM h oY g o c hc hwS hwV hψ hψ0
    hψε u' y' e e' (half_pos ht)
  obtain ⟨BH0, hBH⟩ := hK.exists_bound_of_continuousOn (continuous_fibrePair4 WM g H).continuousOn
  set BH := max BH0 0
  set J : Set ℝ := Ioo (t / 2) 1
  have htJ : t ∈ J := ⟨by linarith, ht1⟩
  have hJpos : ∀ τ ∈ J, 0 < τ := fun τ hτ => lt_trans (half_pos ht) hτ.1
  have hcontT : ∀ τ (hτ : 0 < τ), Continuous fun x => fibrePair4 WM g H x (formVec4 WM
      (neckPushT c (modeSeriesPlus h oY (modeData_timeEven WY h oY hψ hτ u' y' e) +
        modeSeriesPlus h oY (modeData_timeOdd WY h oY hψ hτ u' y' e'))) x) := fun τ hτ => by
    simp only [fibrePair4_formVec4]
    exact continuous_tupleInnerAt_of_smooth _ _
  have hcontC : ∀ τ (hτ : 0 < τ), Continuous fun x => fibrePair4 WM g H x (formVec4 WM
      (neckPushT c (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ hτ u' y' e) +
        modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ hτ u' y' e'))) x) := fun τ hτ => by
    simp only [fibrePair4_formVec4]
    exact continuous_tupleInnerAt_of_smooth _ _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g).restrict K)
    (F := fun τ x => fibrePair4 WM g H x (if hτ : 0 < τ then formVec4 WM
        (neckPushT c (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ hτ u' y' e) +
          modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ hτ u' y' e'))) x else 0))
    (F' := fun τ x => if hτ : 0 < τ then fibrePair4 WM g H x (formVec4 WM
        (neckPushT c (modeSeriesPlus h oY (modeData_timeEven WY h oY hψ hτ u' y' e) +
          modeSeriesPlus h oY (modeData_timeOdd WY h oY hψ hτ u' y' e'))) x) else 0)
    (bound := fun _ => BH * B) (isOpen_Ioo.mem_nhds htJ) ?_ ?_ ?_ ?_ (integrable_const _) ?_
  · refine key.2.congr_deriv ?_
    simp only [ht, ↓reduceDIte]
  · filter_upwards [isOpen_Ioo.mem_nhds htJ] with τ hτ
    simp only [hJpos τ hτ, ↓reduceDIte]
    exact (hcontC τ (hJpos τ hτ)).aestronglyMeasurable
  · simp only [ht, ↓reduceDIte]
    exact ((hcontC t ht).continuousOn.integrableOn_compact hK)
  · simp only [ht, ↓reduceDIte]
    exact (hcontT t ht).aestronglyMeasurable
  · refine (ae_restrict_iff' hK.measurableSet).mpr (Filter.Eventually.of_forall fun x hx τ hτ => ?_)
    simp only [hJpos τ hτ, ↓reduceDIte]
    calc _ ≤ ‖fibrePair4 WM g H x‖ * ‖formVec4 WM
          (neckPushT c (modeSeriesPlus h oY (modeData_timeEven WY h oY hψ (hJpos τ hτ) u' y' e) +
            modeSeriesPlus h oY (modeData_timeOdd WY h oY hψ (hJpos τ hτ) u' y' e'))) x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ BH * B := mul_le_mul ((hBH x hx).trans (le_max_left _ _))
          (hB τ (hJpos τ hτ) hτ.1.le hτ.2.le x) (norm_nonneg _) (le_max_right _ _)
  · refine Filter.Eventually.of_forall fun x τ hτ => ?_
    simp only [hJpos τ hτ, ↓reduceDIte]
    have hd := hasDerivAt_formVec4_cylColumn WY WM h oY g o c hc hwS hwV hψ hψ0 hψε u' y' e e'
      (hJpos τ hτ) hτ.2 x
    exact (fibrePair4 WM g H x).hasFDerivAt.comp_hasDerivAt τ hd

end CylColumnTimeIntegral

end Collar

end IndexTheory

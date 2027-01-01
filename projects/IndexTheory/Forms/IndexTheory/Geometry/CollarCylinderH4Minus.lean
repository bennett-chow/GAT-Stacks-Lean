import IndexTheory.Geometry.CollarAdjointProfile
import IndexTheory.Geometry.CollarCylinderH4
import IndexTheory.Geometry.CollarModeHeatAdj
import IndexTheory.Geometry.CollarKernelMinus
import IndexTheory.Geometry.OddSignatureOperatorSymmetry3

/-!
Recovered from QSP’s existing `work/della/claude1015/OM` proofs.

# The weak heat identity for the collar piece of the `Ω⁻` parametrix

The `Ω⁻` (`DD*`) copy of `CollarCylinderH4`. Stated for the neck of the reversed boundary
orientation `−o_Y` (an isometric oriented neck for `(o_Y, o)` is one for `(−o_Y, −o)`, and
`Ω⁻(o) = Ω⁺(−o)`), with the mode basis of `B = B_{o_Y}` and the adjoint half-line kernels
`k^adj_λ`: the cut-off column of `K̃⁻_t` satisfies the weak heat equation against test forms
meeting the adjoint mode-wise conditions (normal part of `D` for `λ ≥ 0`, slice part for `λ < 0`).
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

namespace Collar

section AdjModeHeatK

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
private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

/-- **The weak heat equation of one cut-off adjoint mode on `K ⊆ M`.** For `Bξ = -λξ`, the
pushed-forward mode form `φ_τ = push modeForm(ψ(-s) k^adj_λ(τ, -s, v), ξ)` satisfies, against an
`Ω⁺` test `φ` whose collar pullback meets the adjoint mode-wise conditions,
`d/dτ ∫_K ⟪φ_τ, φ⟫ = -∫_K ⟪φ_t, D²φ⟫ - ∫_K ⟪push modeForm(R_t, ξ), φ⟫`
(`R_t` the cut-off commutator profile). Here `K` meets the window `Y × [-R/2, ε]` of the neck
only in the slab `s ≤ 0`. -/
theorem hasDerivAt_setInt_neckPushT_adjMode (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {U : Set (Y × ℝ)} (hU : IsOpen U)
    (hUS : U ⊆ c.source) (hχU : ∀ p ∈ U, χ p = 1) {R ε : ℝ} (hR : 0 < R)
    (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U) (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {K : Set M} (hK : MeasurableSet K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} {lam : ℝ} (hξ : IsBEigen h oY ξ (-lam))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (v : ℝ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1)
    {φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4} (hφ : φ ∈ (signatureComplex4 g o).plus)
    (hnormal : 0 ≤ lam → pair4 h ξ (normals4 0
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
        (collarPullT c χ hχ φ))) = 0)
    (hslice : lam < 0 → pair4 h (slices4 0 (collarPullT c χ hχ φ)) ξ = 0)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => ∫ x in K, tupleInnerAt g x (neckPushT c
        (modeForm h oY (adjProfile ψ lam v τ) (contDiff_adjProfile hψ lam v τ) ξ)) φ
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g)
      (-(∫ x in K, tupleInnerAt g x (neckPushT c
          (modeForm h oY (adjProfile ψ lam v t) (contDiff_adjProfile hψ lam v t) ξ))
          ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ))
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) -
        ∫ x in K, tupleInnerAt g x (neckPushT c
          (modeForm h oY (adjCommutator ψ lam v t) (contDiff_adjCommutator hψ lam v t) ξ)) φ
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) t := by
  have hoff : ∀ p : Y × ℝ, p ∈ c.source → c p ∈ K → p ∉ (univ : Set Y) ×ˢ Ioc (-R) 0 →
      p.2 < -R / 2 ∨ ε < p.2 := by
    intro p hpS hpK hpA
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    have h0 := hKs p hpS hpK hcon.1 hcon.2
    exact hpA ⟨mem_univ _, by linarith, h0⟩
  have hvan : ∀ {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f), (∀ s, s < -R / 2 ∨ ε < s → f s = 0) →
      TupleVanishesOn (modeForm h oY f hf ξ)
        {p | p ∈ c.source ∧ c p ∈ K ∧ p ∉ (univ : Set Y) ×ˢ Ioc (-R) 0} :=
    fun hf hf0 p hp => modeForm_vanishesOn h oY _ hf ξ (O := {p | p.2 < -R / 2 ∨ ε < p.2})
      (fun q hq => hf0 q.2 hq) p (hoff p hp.1 hp.2.1 hp.2.2)
  have hd := hasDerivAt_adjModePairing_aps h oY hξ hψ v hR hψ0 hψ1
    (collarPullT_mem_plus (hχ := hχ) hc hχV hφ) hnormal hslice ht
  exact hasDerivAt_setIntegral_neckPushT (hχ := hχ) hc hχV W hWV hWs hU hUS hχU
    (measurableSet_collarSlab R) hAW hAU hK hAK
    (fun τ => tupleNeckSupportedIn_modeForm h oY hwS hwV _
      (fun s hs => adjProfile_eq_zero_off hψ0 hψε lam v τ hs) ξ)
    (fun τ => hvan _ fun s hs => adjProfile_eq_zero_off hψ0 hψε lam v τ hs)
    (tupleNeckSupportedIn_modeForm h oY hwS hwV _
      (fun s hs => adjCommutator_eq_zero_off hψ0 hψε lam v t hs) ξ)
    (hvan _ fun s hs => adjCommutator_eq_zero_off hψ0 hψε lam v t hs) φ hd

end AdjModeHeatK

end Collar

namespace Collar

section ModeColumnSeriesOpp

open SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY oZ : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

/-- **Even mode series in Whitney coordinates as pairings with pushed mode forms.** If the
profiles satisfy `f_i(s) = r κ_i` at the neck point `c(y, s)`, then the fibre pairing of
`r Emb⁺ ((Σ_i κ_i ⟨φ_i(y′), ·⟩ ι φ_i(y)) e, 0)` with `H` is
`Σ_i ⟨φ_i(y′), e⟩ ⟪push modeForm(f_i, (f_i⁰, 0, w_i, 0)), H⟫`. -/
theorem hasSum_fibrePair4_evenSeriesOpp {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oZ g o V)
    (H : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4)
    {f : evenSigIdx h oY → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (κ : evenSigIdx h oY → ℝ)
    (r : ℝ) {y y' : Y} {s : ℝ} (e : Whitney.Data.EvenFibre WY.n)
    (hsum : Summable fun i => WY.modeKernelTerm h (κ i) (evenSigForm h oY i) y y')
    (hsupp : ∀ i, TupleNeckSupportedIn c V
      (modeForm h oZ (f i) (hf i) (evenModeTuple (evenSigForm h oY i))))
    (hp : ((y, s) : Y × ℝ) ∈ c.source) (hpV : ((y, s) : Y × ℝ) ∈ V) (hfs : ∀ i, f i s = r * κ i) :
    HasSum (fun i => WY.pairCovec h (evenSigForm h oY i) y' e *
        tupleInnerAt g (c (y, s)) (neckPushT c
          (modeForm h oZ (f i) (hf i) (evenModeTuple (evenSigForm h oY i)))) H)
      (fibrePair4 WM g H (c (y, s)) (r • embPlus WY WM h oZ c.symm (c (y, s))
        ((∑' i, WY.modeKernelTerm h (κ i) (evenSigForm h oY i) y y') e, 0))) := by
  set x := c (y, s)
  set L : (Whitney.Data.EvenFibre WY.n →L[ℝ] Whitney.Data.EvenFibre WY.n) →L[ℝ] ℝ :=
    ((fibrePair4 WM g H x).comp (r • ((embPlus WY WM h oZ c.symm x).comp
      (ContinuousLinearMap.inl ℝ _ _)))).comp (ContinuousLinearMap.apply ℝ _ e) with hL
  have hs := hsum.hasSum.mapL L
  convert hs using 1
  swap
  · rfl
  funext i
  set φ := evenSigForm h oY i
  set a := WY.pairCovec h φ y' e
  rw [← fibrePair4_formVec4 WM g, formVec4_neckPushT_modeForm (WY := WY) (WM := WM) (c := c)
    (h := h) (oY := oZ) (g := g) (o := o) hc _ _ _ (hsupp i) hp hpV]
  change a * fibrePair4 WM g H x (f i s • embPlus WY WM h oZ c.symm x
      (WY.pairVec φ y, WY.oddPairVec (0, 0) y)) =
    fibrePair4 WM g H x (r • embPlus WY WM h oZ c.symm x (a • (κ i • WY.pairVec φ y), 0))
  rw [oddPairVec_zero]
  have e1 : ((a • (κ i • WY.pairVec φ y), (0 : Whitney.Data.OddFibre WY.n)) :
      Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n) =
      (a * κ i) • (WY.pairVec φ y, 0) := by
    rw [Prod.smul_mk, smul_zero, smul_smul]
  rw [e1, hfs i]
  simp only [map_smul, smul_eq_mul]
  ring

/-- **Odd mode series in Whitney coordinates as pairings with pushed mode forms**, with
`ξ_i = (0, ⋆w_i, 0, ⋆f_i)`. -/
theorem hasSum_fibrePair4_oddSeriesOpp {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oZ g o V)
    (H : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4)
    {f : evenSigIdx h oY → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (κ : evenSigIdx h oY → ℝ)
    (r : ℝ) {y y' : Y} {s : ℝ} (e : Whitney.Data.OddFibre WY.n)
    (hsum : Summable fun i =>
      WY.oddModeKernelTerm h (κ i) (evenOddStar h oY (evenSigForm h oY i)) y y')
    (hsupp : ∀ i, TupleNeckSupportedIn c V
      (modeForm h oZ (f i) (hf i) (oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))))
    (hp : ((y, s) : Y × ℝ) ∈ c.source) (hpV : ((y, s) : Y × ℝ) ∈ V) (hfs : ∀ i, f i s = r * κ i) :
    HasSum (fun i => WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e *
        tupleInnerAt g (c (y, s)) (neckPushT c
          (modeForm h oZ (f i) (hf i) (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))))) H)
      (fibrePair4 WM g H (c (y, s)) (r • embPlus WY WM h oZ c.symm (c (y, s))
        (0, (∑' i, WY.oddModeKernelTerm h (κ i) (evenOddStar h oY (evenSigForm h oY i)) y y') e))) := by
  set x := c (y, s)
  set L : (Whitney.Data.OddFibre WY.n →L[ℝ] Whitney.Data.OddFibre WY.n) →L[ℝ] ℝ :=
    ((fibrePair4 WM g H x).comp (r • ((embPlus WY WM h oZ c.symm x).comp
      (ContinuousLinearMap.inr ℝ _ _)))).comp (ContinuousLinearMap.apply ℝ _ e) with hL
  have hs := hsum.hasSum.mapL L
  convert hs using 1
  swap
  · rfl
  funext i
  set φ := evenOddStar h oY (evenSigForm h oY i)
  set a := WY.oddPairCovec h φ y' e
  rw [← fibrePair4_formVec4 WM g, formVec4_neckPushT_modeForm (WY := WY) (WM := WM) (c := c)
    (h := h) (oY := oZ) (g := g) (o := o) hc _ _ _ (hsupp i) hp hpV]
  change a * fibrePair4 WM g H x (f i s • embPlus WY WM h oZ c.symm x
      (WY.pairVec (0, 0) y, WY.oddPairVec φ y)) =
    fibrePair4 WM g H x (r • embPlus WY WM h oZ c.symm x (0, a • (κ i • WY.oddPairVec φ y)))
  rw [pairVec_zero]
  have e1 : (((0 : Whitney.Data.EvenFibre WY.n), a • (κ i • WY.oddPairVec φ y)) :
      Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n) =
      (a * κ i) • (0, WY.oddPairVec φ y) := by
    rw [Prod.smul_mk, smul_zero, smul_smul]
  rw [e1, hfs i]
  simp only [map_smul, smul_eq_mul]
  ring

end ModeColumnSeriesOpp

end Collar

namespace Collar

section CylColumnOpp

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY oZ : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

/-- **Generic collar column as a mode series at the points of `K`**, for a neck of orientation
`o_Z` and the mode basis of `o_Y`. Profiles `f_i` vanishing
off `[-R/2, ε]`, equal to `r(s) κ_i(s)` on the part `s ≤ 0` of the window, and a value function
`Val` given at window points by the Whitney series and `0` off the window: then at every `x ∈ K`
(which meets the window only where `s ≤ 0`), `Σ_i (a_i ⟪push even_i, H⟫ + a′_i ⟪push odd_i, H⟫) = Val x`. -/
theorem hasSum_collarColumnOpp {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oZ g o V) {R ε : ℝ}
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    (H : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4)
    {f : evenSigIdx h oY → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hf0 : ∀ i s, s < -R / 2 ∨ ε < s → f i s = 0) (r : ℝ → ℝ) (κ : evenSigIdx h oY → ℝ → ℝ)
    (hfs : ∀ i s, -R / 2 ≤ s → s ≤ ε → s ≤ 0 → f i s = r s * κ i s) {y' : Y}
    (e : Whitney.Data.EvenFibre WY.n) (e' : Whitney.Data.OddFibre WY.n)
    (hsumE : ∀ s y, s ≤ 0 → Summable fun i => WY.modeKernelTerm h (κ i s) (evenSigForm h oY i) y y')
    (hsumO : ∀ s y, s ≤ 0 → Summable fun i =>
      WY.oddModeKernelTerm h (κ i s) (evenOddStar h oY (evenSigForm h oY i)) y y')
    (Val : M → ℝ)
    (hVin : ∀ y s, ((y, s) : Y × ℝ) ∈ c.source → -R / 2 ≤ s → s ≤ ε → s ≤ 0 →
      Val (c (y, s)) = fibrePair4 WM g H (c (y, s)) (r s • embPlus WY WM h oZ c.symm (c (y, s))
        ((∑' i, WY.modeKernelTerm h (κ i s) (evenSigForm h oY i) y y') e,
          (∑' i, WY.oddModeKernelTerm h (κ i s) (evenOddStar h oY (evenSigForm h oY i)) y y') e')))
    (hVout : ∀ x, x ∉ c.target ∨ (c.symm x).2 < -R / 2 ∨ ε < (c.symm x).2 → Val x = 0)
    {x : M} (hxK : x ∈ K) :
    HasSum (fun i => WY.pairCovec h (evenSigForm h oY i) y' e *
        tupleInnerAt g x (neckPushT c (modeForm h oZ (f i) (hf i)
          (evenModeTuple (evenSigForm h oY i)))) H +
      WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
        tupleInnerAt g x (neckPushT c (modeForm h oZ (f i) (hf i)
          (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))))) H) (Val x) := by
  have hsuppE := fun i => tupleNeckSupportedIn_modeForm h oZ hwS hwV (hf i) (hf0 i)
    (evenModeTuple (evenSigForm h oY i))
  have hsuppO := fun i => tupleNeckSupportedIn_modeForm h oZ hwS hwV (hf i) (hf0 i)
    (oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
  by_cases hin : x ∈ c.target ∧ -R / 2 ≤ (c.symm x).2 ∧ (c.symm x).2 ≤ ε
  · obtain ⟨hxt, hs1, hs2⟩ := hin
    have hpS : c.symm x ∈ c.source := c.toPartialEquiv.map_target hxt
    have hcx : c (c.symm x) = x := c.toPartialEquiv.right_inv hxt
    generalize hq : c.symm x = q at hpS hcx hs1 hs2
    obtain ⟨y, s⟩ := q
    rw [← hcx] at hxK ⊢
    have hs0 : s ≤ 0 := hKs _ hpS hxK hs1 hs2
    have hpV : ((y, s) : Y × ℝ) ∈ V := hwV ⟨mem_univ _, hs1, hs2⟩
    rw [hVin y s hpS hs1 hs2 hs0]
    have hsplit : ((∑' i, WY.modeKernelTerm h (κ i s) (evenSigForm h oY i) y y') e,
        (∑' i, WY.oddModeKernelTerm h (κ i s) (evenOddStar h oY (evenSigForm h oY i)) y y') e') =
        (((∑' i, WY.modeKernelTerm h (κ i s) (evenSigForm h oY i) y y') e, 0) :
          Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n) +
        (0, (∑' i, WY.oddModeKernelTerm h (κ i s) (evenOddStar h oY (evenSigForm h oY i)) y y') e') := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit, map_add, smul_add, map_add]
    exact (hasSum_fibrePair4_evenSeriesOpp WY WM h oY oZ g o c hc H hf (fun i => κ i s) (r s) e
      (hsumE s y hs0) hsuppE hpS hpV fun i => hfs i s hs1 hs2 hs0).add
      (hasSum_fibrePair4_oddSeriesOpp WY WM h oY oZ g o c hc H hf (fun i => κ i s) (r s) e'
        (hsumO s y hs0) hsuppO hpS hpV fun i => hfs i s hs1 hs2 hs0)
  · have hout : x ∉ c.target ∨ (c.symm x).2 < -R / 2 ∨ ε < (c.symm x).2 := by
      by_contra hcon
      rw [not_or, not_or, not_not, not_lt, not_lt] at hcon
      exact hin ⟨hcon.1, hcon.2.1, hcon.2.2⟩
    rw [hVout x hout]
    have hz : ∀ (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
        DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3) (i : evenSigIdx h oY),
        TupleNeckSupportedIn c V (modeForm h oZ (f i) (hf i) ξ) →
        tupleInnerAt g x (neckPushT c (modeForm h oZ (f i) (hf i) ξ)) H = 0 := by
      intro ξ i hs
      refine tupleInnerAt_neckPushT_eq_zero hs H fun hxt => ?_
      have hv := modeForm_vanishesOn h oZ (f i) (hf i) ξ (O := {p | p.2 < -R / 2 ∨ ε < p.2})
        fun p hp => hf0 i p.2 hp
      intro q hq
      rw [mem_singleton_iff] at hq
      subst hq
      exact hv _ (hout.resolve_left (not_not.mpr hxt))
    convert hasSum_zero with i
    rw [hz _ i (hsuppE i), hz _ i (hsuppO i), mul_zero, mul_zero, add_zero]

end CylColumnOpp

end Collar
namespace Collar

section CylColumnKMinus

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M]
  [T2Space M] in
private theorem ccm_cylPoint_of_mem {p : Y × ℝ} (hp : p ∈ c.source) :
    cylPoint c.symm (c p) = (-p.2, p.1) := by
  unfold cylPoint
  rw [show c.symm (c p) = p from c.toPartialEquiv.left_inv hp]

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M]
  [T2Space M] in
private theorem ccm_cylPoint' {x' : M} {y' : Y} {u' : ℝ} (hx' : c.symm x' = (y', -u')) :
    cylPoint c.symm x' = (u', y') := by
  unfold cylPoint
  rw [hx', neg_neg]

/-- **The cut-off cylinder column `Ψ(x) K̃_τ(x, x′) b`, tested against `H`, as a mode series** at
every point of `K` (`K` meets the window `[-R/2, ε]` of the neck only where `s ≤ 0`). -/
theorem hasSum_cylColumnMinus {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY.opposite g o V) {R ε : ℝ}
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    (H : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) {y' : Y} {u' : ℝ}
    (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y', -u')) (b : Whitney.FormFibre4 WM.n)
    {x : M} (hxK : x ∈ K) :
    HasSum (fun i => WY.pairCovec h (evenSigForm h oY i) y' (extrEven WY WM c (y', -u') b) *
        tupleInnerAt g x (neckPushT c (modeForm h oY.opposite
          (adjProfile ψ (evenSigEigenvalue h oY i) u' τ) (contDiff_adjProfile hψ _ u' τ)
          (evenModeTuple (evenSigForm h oY i)))) H +
      WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' (extrOdd WY WM c (y', -u') b) *
        tupleInnerAt g x (neckPushT c (modeForm h oY.opposite
          (adjProfile ψ (evenSigEigenvalue h oY i) u' τ) (contDiff_adjProfile hψ _ u' τ)
          (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))))) H)
      (fibrePair4 WM g H x (neckWeight c ψ x • cylKernel4Minus WY WM h oY c c.symm τ x x' b)) := by
  obtain ⟨m, hm, -, hdom⟩ := exists_apsMode_uniform_le h oY hτ hτ1
  refine hasSum_collarColumnOpp WY WM h oY oY.opposite g o c hc hwS hwV hKs H
    (fun i => contDiff_adjProfile hψ (evenSigEigenvalue h oY i) u' τ)
    (fun i s hs => adjProfile_eq_zero_off hψ0 hψε (evenSigEigenvalue h oY i) u' τ hs)
    (fun s => ψ (-s))
    (fun i s => apsHeatKernelAdj (evenSigEigenvalue h oY i) τ (-s) u') (fun i s _ _ _ => rfl)
    (extrEven WY WM c (y', -u') b) (extrOdd WY WM c (y', -u') b)
    (fun s y hs => summable_evenModeKernelTerm WY h oY hm fun i =>
      (hdom i τ le_rfl hτ1 (-s) u' y y' (neg_nonneg.mpr hs) hu').2.1)
    (fun s y hs => summable_oddModeKernelTerm WY h oY hm fun i =>
      (hdom i τ le_rfl hτ1 (-s) u' y y' (neg_nonneg.mpr hs) hu').2.1)
    (fun x => fibrePair4 WM g H x (neckWeight c ψ x • cylKernel4Minus WY WM h oY c c.symm τ x x' b))
    (fun y s hp _ _ _ => ?_) (fun x hx => ?_) hxK
  · rw [neckWeight_apply_of_mem c ψ hp]
    congr 2
    unfold cylKernel4Minus
    rw [ccm_cylPoint_of_mem c hp, ccm_cylPoint' c hx', hx']
    rfl
  · rw [neckWeight_eq_zero c hψ0 hψε hx, zero_smul, map_zero]

/-- **The cut-off commutator column `ψ″(u) K̃_τ + 2ψ′(u) ∂_uK̃_τ`, tested against `H`, as a mode
series** of pushed commutator mode forms, at every point of `K`. -/
theorem hasSum_cylCommutatorColumnMinus {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY.opposite g o V)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    (H : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) {y' : Y} {u' : ℝ}
    (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y', -u')) (b : Whitney.FormFibre4 WM.n)
    {x : M} (hxK : x ∈ K) :
    HasSum (fun i => WY.pairCovec h (evenSigForm h oY i) y' (extrEven WY WM c (y', -u') b) *
        tupleInnerAt g x (neckPushT c (modeForm h oY.opposite
          (adjCommutator ψ (evenSigEigenvalue h oY i) u' τ) (contDiff_adjCommutator hψ _ u' τ)
          (evenModeTuple (evenSigForm h oY i)))) H +
      WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' (extrOdd WY WM c (y', -u') b) *
        tupleInnerAt g x (neckPushT c (modeForm h oY.opposite
          (adjCommutator ψ (evenSigEigenvalue h oY i) u' τ) (contDiff_adjCommutator hψ _ u' τ)
          (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))))) H)
      (fibrePair4 WM g H x (neckWeight c (deriv (deriv ψ)) x •
          cylKernel4Minus WY WM h oY c c.symm τ x x' b +
        neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4MinusDu WY WM h oY c c.symm τ x x' b)) := by
  obtain ⟨m, hm, -, hdom⟩ := exists_apsMode_uniform_le h oY hτ hτ1
  set O : Set ℝ := Ioi (R / 2) ∪ Iio (-ε)
  have hO : IsOpen O := isOpen_Ioi.union isOpen_Iio
  have h0 : ∀ u ∈ O, ψ u = 0 := fun u hu => hu.elim (hψ0 u) (hψε u)
  have h1 : ∀ u ∈ O, deriv ψ u = 0 := fun u hu => deriv_eq_zero_of_eqOn_zero hO h0 hu
  have h2 : ∀ u ∈ O, deriv (deriv ψ) u = 0 := fun u hu => deriv_eq_zero_of_eqOn_zero hO h1 hu
  set κ : evenSigIdx h oY → ℝ → ℝ := fun i s =>
    deriv (deriv ψ) (-s) * apsHeatKernelAdj (evenSigEigenvalue h oY i) τ (-s) u' +
      2 * deriv ψ (-s) * apsHeatKernelAdjDu (evenSigEigenvalue h oY i) τ (-s) u' with hκ
  have hsE : ∀ s y, s ≤ 0 → Summable fun i =>
      WY.modeKernelTerm h (κ i s) (evenSigForm h oY i) y y' := fun s y hs => by
    simp only [hκ, modeKernelTerm_add_smul]
    exact ((summable_evenModeKernelTerm WY h oY hm fun i =>
      (hdom i τ le_rfl hτ1 (-s) u' y y' (neg_nonneg.mpr hs) hu').2.1).const_smul _).add
      ((summable_evenModeKernelTerm WY h oY hm fun i =>
        (hdom i τ le_rfl hτ1 (-s) u' y y' (neg_nonneg.mpr hs) hu').2.2.2).const_smul _)
  have hsO : ∀ s y, s ≤ 0 → Summable fun i =>
      WY.oddModeKernelTerm h (κ i s) (evenOddStar h oY (evenSigForm h oY i)) y y' := fun s y hs => by
    simp only [hκ, oddModeKernelTerm_add_smul]
    exact ((summable_oddModeKernelTerm WY h oY hm fun i =>
      (hdom i τ le_rfl hτ1 (-s) u' y y' (neg_nonneg.mpr hs) hu').2.1).const_smul _).add
      ((summable_oddModeKernelTerm WY h oY hm fun i =>
        (hdom i τ le_rfl hτ1 (-s) u' y y' (neg_nonneg.mpr hs) hu').2.2.2).const_smul _)
  refine hasSum_collarColumnOpp WY WM h oY oY.opposite g o c hc hwS hwV hKs H
    (fun i => contDiff_adjCommutator hψ (evenSigEigenvalue h oY i) u' τ)
    (fun i s hs => adjCommutator_eq_zero_off hψ0 hψε (evenSigEigenvalue h oY i) u' τ hs)
    (fun _ => 1) κ
    (fun i s _ _ _ => ?_) (extrEven WY WM c (y', -u') b) (extrOdd WY WM c (y', -u') b) hsE hsO
    (fun x => fibrePair4 WM g H x (neckWeight c (deriv (deriv ψ)) x •
        cylKernel4Minus WY WM h oY c c.symm τ x x' b +
      neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4MinusDu WY WM h oY c c.symm τ x x' b))
    (fun y s hp _ _ hs0 => ?_) (fun x hx => ?_) hxK
  · rw [one_mul, hκ]
    unfold adjCommutator
    rw [(hasDerivAt_apsHeatKernelAdj (evenSigEigenvalue h oY i) hτ (-s) u').deriv]
  · rw [neckWeight_apply_of_mem c _ hp, neckWeight_apply_of_mem c _ hp, one_smul]
    congr 1
    unfold cylKernel4Minus cylKernel4MinusDu
    rw [ccm_cylPoint_of_mem c hp, ccm_cylPoint' c hx', hx']
    have hsE' := hsE s y hs0
    have hsO' := hsO s y hs0
    have eE : (∑' i, WY.modeKernelTerm h (κ i s) (evenSigForm h oY i) y y') =
        deriv (deriv ψ) (-s) • apsCylinderKernelAdj WY h oY τ (-s, y) (u', y') +
          (2 * deriv ψ (-s)) • apsCylinderKernelAdjDu WY h oY τ (-s, y) (u', y') := by
      simp only [hκ, modeKernelTerm_add_smul]
      rw [Summable.tsum_add, Summable.tsum_const_smul, Summable.tsum_const_smul]
      · rfl
      · exact summable_evenModeKernelTerm WY h oY hm fun i =>
          (hdom i τ le_rfl hτ1 (-s) u' y y' (neg_nonneg.mpr hs0) hu').2.2.2
      · exact summable_evenModeKernelTerm WY h oY hm fun i =>
          (hdom i τ le_rfl hτ1 (-s) u' y y' (neg_nonneg.mpr hs0) hu').2.1
      · exact (summable_evenModeKernelTerm WY h oY hm fun i =>
          (hdom i τ le_rfl hτ1 (-s) u' y y' (neg_nonneg.mpr hs0) hu').2.1).const_smul _
      · exact (summable_evenModeKernelTerm WY h oY hm fun i =>
          (hdom i τ le_rfl hτ1 (-s) u' y y' (neg_nonneg.mpr hs0) hu').2.2.2).const_smul _
    have eO : (∑' i, WY.oddModeKernelTerm h (κ i s) (evenOddStar h oY (evenSigForm h oY i)) y y') =
        deriv (deriv ψ) (-s) • apsCylinderKernelOddAdj WY h oY τ (-s, y) (u', y') +
          (2 * deriv ψ (-s)) • apsCylinderKernelOddAdjDu WY h oY τ (-s, y) (u', y') := by
      simp only [hκ, oddModeKernelTerm_add_smul]
      rw [Summable.tsum_add, Summable.tsum_const_smul, Summable.tsum_const_smul]
      · rfl
      · exact summable_oddModeKernelTerm WY h oY hm fun i =>
          (hdom i τ le_rfl hτ1 (-s) u' y y' (neg_nonneg.mpr hs0) hu').2.2.2
      · exact summable_oddModeKernelTerm WY h oY hm fun i =>
          (hdom i τ le_rfl hτ1 (-s) u' y y' (neg_nonneg.mpr hs0) hu').2.1
      · exact (summable_oddModeKernelTerm WY h oY hm fun i =>
          (hdom i τ le_rfl hτ1 (-s) u' y y' (neg_nonneg.mpr hs0) hu').2.1).const_smul _
      · exact (summable_oddModeKernelTerm WY h oY hm fun i =>
          (hdom i τ le_rfl hτ1 (-s) u' y y' (neg_nonneg.mpr hs0) hu').2.2.2).const_smul _
    rw [eE, eO]
    set A := apsCylinderKernelAdj WY h oY τ (-s, y) (u', y')
    set AD := apsCylinderKernelAdjDu WY h oY τ (-s, y) (u', y')
    set B := apsCylinderKernelOddAdj WY h oY τ (-s, y) (u', y')
    set BD := apsCylinderKernelOddAdjDu WY h oY τ (-s, y) (u', y')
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
      zero_smul, add_zero, map_zero]

end CylColumnKMinus

end Collar
namespace Collar

section CylColumnBoundOpp

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY oZ : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

/-- **Uniform bound for the terms of a collar column series on `K`.** If the profiles satisfy
`|f_i(s)| √(ρ_i(y) ρ_i(y′)) ≤ m_i` for `s ≤ 0`, the pairing with `H` is bounded by `B_H` on `K`
and `Emb⁺` by `B_E` on the window, then every term of the column series is `≤ C m_i` on `K`. -/
theorem exists_abs_collarColumnOpp_term_le {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oZ g o V)
    {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    (H : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4)
    {BH BE : ℝ} (hBH : ∀ x ∈ K, ‖fibrePair4 WM g H x‖ ≤ BH)
    (hBE : ∀ p ∈ (univ : Set Y) ×ˢ Icc (-R / 2) ε, ‖embPlus WY WM h oZ c.symm (c p)‖ ≤ BE)
    {y' : Y} (e : Whitney.Data.EvenFibre WY.n) (e' : Whitney.Data.OddFibre WY.n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : evenSigIdx h oY → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)),
      (∀ i s, s < -R / 2 ∨ ε < s → f i s = 0) → ∀ {m : evenSigIdx h oY → ℝ},
      (∀ i s y, s ≤ 0 → |f i s| *
        Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') ≤ m i) →
      ∀ i, ∀ x ∈ K, |WY.pairCovec h (evenSigForm h oY i) y' e *
          tupleInnerAt g x (neckPushT c (modeForm h oZ (f i) (hf i)
            (evenModeTuple (evenSigForm h oY i)))) H +
        WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
          tupleInnerAt g x (neckPushT c (modeForm h oZ (f i) (hf i)
            (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))))) H| ≤ C * m i := by
  obtain ⟨Cv, hCv0, hCv⟩ := WY.exists_norm_pairVec_le h
  obtain ⟨Cw, hCw0, hCw⟩ := WY.exists_norm_oddPairVec_le h
  obtain ⟨Cc, hCc0, hCc⟩ := WY.exists_norm_pairCovec_le h
  obtain ⟨Cd, hCd0, hCd⟩ := WY.exists_norm_oddPairCovec_le h
  set BH' := max BH 0
  set BE' := max BE 0
  refine ⟨(Cc * ‖e‖ * Cv + Cd * ‖e'‖ * Cw) * (BH' * BE'), by positivity, ?_⟩
  intro f hf hf0 m hm i x hxK
  set φ := evenSigForm h oY i
  set ρ := fun y => evenModeDensity h oY i y
  have hsuppE := tupleNeckSupportedIn_modeForm h oZ hwS hwV (hf i) (hf0 i) (evenModeTuple φ)
  have hsuppO := tupleNeckSupportedIn_modeForm h oZ hwS hwV (hf i) (hf0 i)
    (oddModeTuple (evenOddStar h oY φ))
  have hm0 : 0 ≤ m i := (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)).trans (hm i 0 y' le_rfl)
  by_cases hin : x ∈ c.target ∧ -R / 2 ≤ (c.symm x).2 ∧ (c.symm x).2 ≤ ε
  · obtain ⟨hxt, hs1, hs2⟩ := hin
    have hpS : c.symm x ∈ c.source := c.toPartialEquiv.map_target hxt
    have hcx : c (c.symm x) = x := c.toPartialEquiv.right_inv hxt
    generalize hq : c.symm x = q at hpS hcx hs1 hs2
    obtain ⟨y, s⟩ := q
    rw [← hcx] at hxK ⊢
    have hs0 : s ≤ 0 := hKs _ hpS hxK hs1 hs2
    have hw : ((y, s) : Y × ℝ) ∈ (univ : Set Y) ×ˢ Icc (-R / 2) ε := ⟨mem_univ _, hs1, hs2⟩
    have hpV : ((y, s) : Y × ℝ) ∈ V := hwV hw
    have hH := (hBH _ hxK).trans (le_max_left BH 0)
    have hE := (hBE _ hw).trans (le_max_left BE 0)
    have hρy : 0 ≤ ρ y := evenModeDensity_nonneg h oY i y
    have hρy' : 0 ≤ ρ y' := evenModeDensity_nonneg h oY i y'
    have hfm := hm i s y hs0
    rw [Real.sqrt_mul hρy] at hfm
    -- even term
    have tE := abs_tupleInnerAt_neckPushT_modeForm_le WY WM h oZ g o c hc (f i) (hf i)
      (evenModeTuple φ) hsuppE H hpS hpV
    have nE : ‖((WY.pairVec ((evenModeTuple φ).1, (evenModeTuple φ).2.2.1) y,
        WY.oddPairVec ((evenModeTuple φ).2.1, (evenModeTuple φ).2.2.2) y) :
          Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n)‖ ≤ Cv * Real.sqrt (ρ y) := by
      change ‖((WY.pairVec φ y, WY.oddPairVec (0, 0) y) :
        Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n)‖ ≤ _
      rw [oddPairVec_zero, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact hCv φ y
    have tO := abs_tupleInnerAt_neckPushT_modeForm_le WY WM h oZ g o c hc (f i) (hf i)
      (oddModeTuple (evenOddStar h oY φ)) hsuppO H hpS hpV
    have nO : ‖((WY.pairVec ((oddModeTuple (evenOddStar h oY φ)).1,
          (oddModeTuple (evenOddStar h oY φ)).2.2.1) y,
        WY.oddPairVec ((oddModeTuple (evenOddStar h oY φ)).2.1,
          (oddModeTuple (evenOddStar h oY φ)).2.2.2) y) :
          Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n)‖ ≤ Cw * Real.sqrt (ρ y) := by
      change ‖((WY.pairVec (0, 0) y, WY.oddPairVec (evenOddStar h oY φ) y) :
        Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n)‖ ≤ _
      rw [pairVec_zero, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      have := hCw (evenOddStar h oY φ) y
      change _ ≤ Cw * Real.sqrt (oddPairDensity h (evenOddStar h oY φ) y) at this
      rwa [oddPairDensity_evenOddStar] at this
    have aE : |WY.pairCovec h φ y' e| ≤ Cc * Real.sqrt (ρ y') * ‖e‖ := by
      rw [← Real.norm_eq_abs]
      exact ((WY.pairCovec h φ y').le_opNorm e).trans
        (mul_le_mul_of_nonneg_right (hCc φ y') (norm_nonneg _))
    have aO : |WY.oddPairCovec h (evenOddStar h oY φ) y' e'| ≤ Cd * Real.sqrt (ρ y') * ‖e'‖ := by
      rw [← Real.norm_eq_abs]
      refine ((WY.oddPairCovec h (evenOddStar h oY φ) y').le_opNorm e').trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have := hCd (evenOddStar h oY φ) y'
      change _ ≤ Cd * Real.sqrt (oddPairDensity h (evenOddStar h oY φ) y') at this
      rwa [oddPairDensity_evenOddStar] at this
    have sy := Real.sqrt_nonneg (ρ y)
    have sy' := Real.sqrt_nonneg (ρ y')
    have hBH0 : 0 ≤ BH' := le_max_right _ _
    have hBE0 : 0 ≤ BE' := le_max_right _ _
    have kE : |tupleInnerAt g (c (y, s)) (neckPushT c (modeForm h oZ (f i) (hf i)
        (evenModeTuple φ))) H| ≤ |f i s| * (BH' * (BE' * (Cv * Real.sqrt (ρ y)))) :=
      tE.trans (mul_le_mul_of_nonneg_left (mul_le_mul hH (mul_le_mul hE nE (norm_nonneg _)
        hBE0) (by positivity) hBH0) (abs_nonneg _))
    have kO : |tupleInnerAt g (c (y, s)) (neckPushT c (modeForm h oZ (f i) (hf i)
        (oddModeTuple (evenOddStar h oY φ)))) H| ≤
        |f i s| * (BH' * (BE' * (Cw * Real.sqrt (ρ y)))) :=
      tO.trans (mul_le_mul_of_nonneg_left (mul_le_mul hH (mul_le_mul hE nO (norm_nonneg _)
        hBE0) (by positivity) hBH0) (abs_nonneg _))
    have hfs := abs_nonneg (f i s)
    calc _ ≤ |WY.pairCovec h φ y' e| * |tupleInnerAt g (c (y, s)) (neckPushT c
            (modeForm h oZ (f i) (hf i) (evenModeTuple φ))) H| +
          |WY.oddPairCovec h (evenOddStar h oY φ) y' e'| * |tupleInnerAt g (c (y, s))
            (neckPushT c (modeForm h oZ (f i) (hf i) (oddModeTuple (evenOddStar h oY φ)))) H| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (Cc * Real.sqrt (ρ y') * ‖e‖) * (|f i s| * (BH' * (BE' * (Cv * Real.sqrt (ρ y))))) +
          (Cd * Real.sqrt (ρ y') * ‖e'‖) * (|f i s| * (BH' * (BE' * (Cw * Real.sqrt (ρ y))))) :=
          add_le_add (mul_le_mul aE kE (abs_nonneg _) (by positivity))
            (mul_le_mul aO kO (abs_nonneg _) (by positivity))
      _ = (Cc * ‖e‖ * Cv + Cd * ‖e'‖ * Cw) * (BH' * BE') *
            (|f i s| * (Real.sqrt (ρ y) * Real.sqrt (ρ y'))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfm (by positivity)
  · have hout : x ∉ c.target ∨ (c.symm x).2 < -R / 2 ∨ ε < (c.symm x).2 := by
      by_contra hcon
      rw [not_or, not_or, not_not, not_lt, not_lt] at hcon
      exact hin ⟨hcon.1, hcon.2.1, hcon.2.2⟩
    have hz : ∀ (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
        DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3),
        TupleNeckSupportedIn c V (modeForm h oZ (f i) (hf i) ξ) →
        tupleInnerAt g x (neckPushT c (modeForm h oZ (f i) (hf i) ξ)) H = 0 := by
      intro ξ hs
      refine tupleInnerAt_neckPushT_eq_zero hs H fun hxt => ?_
      have hv := modeForm_vanishesOn h oZ (f i) (hf i) ξ (O := {p | p.2 < -R / 2 ∨ ε < p.2})
        fun p hp => hf0 i p.2 hp
      intro q hq
      rw [mem_singleton_iff] at hq
      subst hq
      exact hv _ (hout.resolve_left (not_not.mpr hxt))
    rw [hz _ hsuppE, hz _ hsuppO, mul_zero, mul_zero, add_zero, abs_zero]
    positivity

end CylColumnBoundOpp

end Collar
namespace Collar

section CylColumnH4Minus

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
private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

/-- **(H4) for the cylinder piece of the `Ω⁻` parametrix, weak form in `x`.** The neck is an
isometric oriented neck for the reversed boundary orientation `−o_Y` (and `o`, which is then the
reversal of the original orientation), `K` meets the window `Y × [-R/2, ε]` only where `s ≤ 0` and
contains the slab `Y × (-R, 0]`, and `φ ∈ Ω⁺(o)` is a test form whose collar pullback `χ c^*φ`
meets the adjoint mode-wise conditions: for every `B_{o_Y}`-eigenform `ξ` with eigenvalue `λ`, the
normal part of `D(χ c^*φ)` at `s = 0` is orthogonal to `ξ` when `λ ≥ 0` and the slice part when
`λ < 0`. Then for the cut-off column `x ↦ Ψ(x) K̃⁻_τ(x, x′) b`, at `0 < t < 1`:
`d/dt ∫_K ⟪ρ_x Ψ K̃⁻_t(x,x′) b, φ(x)⟫ = ∫_K (−⟪ρ_x Ψ K̃⁻_t b, D²φ⟫ − ⟪ρ_x C⁻_t(x,x′) b, φ⟫)`,
`C⁻_t = ψ″(u) K̃⁻_t + 2ψ′(u) ∂_uK̃⁻_t` the cut-off commutator. -/
theorem hasDerivAt_setIntegral_cylColumnMinus (hc : IsometricNeckOn c h oY.opposite g o V)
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
    {φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4} (hφ : φ ∈ (signatureComplex4 g o).plus)
    (hAPS : ∀ ξ lam, IsBEigen h oY ξ lam →
      (0 ≤ lam → pair4 h ξ (normals4 0
        ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY.opposite)).dirac
          (collarPullT c χ hχ φ))) = 0) ∧
      (lam < 0 → pair4 h (slices4 0 (collarPullT c χ hχ φ)) ξ = 0))
    {y' : Y} {u' : ℝ} (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y', -u'))
    (b : Whitney.FormFibre4 WM.n) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun τ => ∫ x in K, fibrePair4 WM g φ x
        (neckWeight c ψ x • cylKernel4Minus WY WM h oY c c.symm τ x x' b)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g)
      (∫ x in K, (-fibrePair4 WM g ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ)) x
          (neckWeight c ψ x • cylKernel4Minus WY WM h oY c c.symm t x x' b) -
        fibrePair4 WM g φ x (neckWeight c (deriv (deriv ψ)) x •
            cylKernel4Minus WY WM h oY c c.symm t x x' b +
          neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4MinusDu WY WM h oY c c.symm t x x' b))
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) t := by
  classical
  set Dg := signatureComplex4 g o
  set lam := evenSigEigenvalue h oY
  set e := extrEven WY WM c (y', -u') b
  set e' := extrOdd WY WM c (y', -u') b
  set μ := (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g).restrict K
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have : Countable (evenSigIdx h oY) := countable_evenSigIdx h oY
  -- the term families
  let T : (DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) → (f : evenSigIdx h oY → ℝ → ℝ) →
      (∀ i, ContDiff ℝ ∞ (f i)) → evenSigIdx h oY → M → ℝ := fun H f hf i x =>
    WY.pairCovec h (evenSigForm h oY i) y' e *
        tupleInnerAt g x (neckPushT c (modeForm h oY.opposite (f i) (hf i)
          (evenModeTuple (evenSigForm h oY i)))) H +
      WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
        tupleInnerAt g x (neckPushT c (modeForm h oY.opposite (f i) (hf i)
          (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))))) H
  have hTc : ∀ H f hf i, Continuous (T H f hf i) := fun H f hf i =>
    (continuous_const.mul (continuous_tupleInnerAt_of_smooth _ _)).add
      (continuous_const.mul (continuous_tupleInnerAt_of_smooth _ _))
  set P : ℝ → evenSigIdx h oY → ℝ → ℝ := fun τ i => adjProfile ψ (lam i) u' τ
  have hP : ∀ τ i, ContDiff ℝ ∞ (P τ i) := fun τ i => contDiff_adjProfile hψ (lam i) u' τ
  set Q : ℝ → evenSigIdx h oY → ℝ → ℝ := fun τ i => adjCommutator ψ (lam i) u' τ
  have hQ : ∀ τ i, ContDiff ℝ ∞ (Q τ i) := fun τ i => contDiff_adjCommutator hψ (lam i) u' τ
  set F : evenSigIdx h oY → ℝ → M → ℝ := fun i τ x => T φ (P τ) (hP τ) i x
  set G : evenSigIdx h oY → ℝ → M → ℝ := fun i τ x =>
    -T (Dg.dirac (Dg.dirac φ)) (P τ) (hP τ) i x - T φ (Q τ) (hQ τ) i x
  -- uniform mode bounds on [t/2, 1]
  obtain ⟨m, hm, hm0, hdom⟩ := exists_apsMode_uniform_le h oY (half_pos ht) (by linarith)
  set O : Set ℝ := Ioi (R / 2) ∪ Iio (-ε)
  have hO : IsOpen O := isOpen_Ioi.union isOpen_Iio
  have z0 : ∀ u ∈ O, ψ u = 0 := fun u hu => hu.elim (hψ0 u) (hψε u)
  have z1 : ∀ u ∈ O, deriv ψ u = 0 := fun u hu => deriv_eq_zero_of_eqOn_zero hO z0 hu
  have z2 : ∀ u ∈ O, deriv (deriv ψ) u = 0 := fun u hu => deriv_eq_zero_of_eqOn_zero hO z1 hu
  have hoff : ∀ u, u ∉ Icc (-ε) (R / 2) → u ∈ O := fun u hu => by
    simp only [mem_Icc, not_and_or, not_le] at hu
    rcases hu with hu | hu
    · exact Or.inr hu
    · exact Or.inl hu
  obtain ⟨B0, hB00, hB0⟩ := exists_abs_le_of_eq_zero_off hψ.continuous fun u hu => z0 u (hoff u hu)
  obtain ⟨B1, hB10, hB1⟩ := exists_abs_le_of_eq_zero_off (hψ.continuous_deriv (by simp))
    fun u hu => z1 u (hoff u hu)
  obtain ⟨B2, hB20, hB2⟩ := exists_abs_le_of_eq_zero_off
    ((hψ.iterate_deriv 2 : ContDiff ℝ ∞ (deriv (deriv ψ))).continuous) fun u hu => z2 u (hoff u hu)
  -- pairing and embedding bounds
  obtain ⟨BH1, hBH1⟩ := hK.exists_bound_of_continuousOn (continuous_fibrePair4 WM g φ).continuousOn
  obtain ⟨BH2, hBH2⟩ := hK.exists_bound_of_continuousOn
    (continuous_fibrePair4 WM g (Dg.dirac (Dg.dirac φ))).continuousOn
  have hEc : ContinuousOn (fun p => embPlus WY WM h oY.opposite c.symm (c p))
      ((univ : Set Y) ×ˢ Icc (-R / 2) ε) :=
    (continuousOn_embPlus WY WM h oY.opposite c.symm c.open_target c.symm.contMDiffOn).comp
      (c.toOpenPartialHomeomorph.continuousOn.mono hwS) fun p hp => c.toPartialEquiv.map_source (hwS hp)
  obtain ⟨BE, hBE⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn hEc
  obtain ⟨C1, hC10, hC1⟩ := exists_abs_collarColumnOpp_term_le WY WM h oY oY.opposite g o c hc hwS hwV hKs φ
    hBH1 hBE (y' := y') e e'
  obtain ⟨C2, hC20, hC2⟩ := exists_abs_collarColumnOpp_term_le WY WM h oY oY.opposite g o c hc hwS hwV hKs
    (Dg.dirac (Dg.dirac φ)) hBH2 hBE (y' := y') e e'
  set J : Set ℝ := Ioo (t / 2) 1
  have htJ : t ∈ J := ⟨by linarith, ht1⟩
  have hτpos : ∀ τ ∈ J, 0 < τ := fun τ hτ => lt_trans (half_pos ht) hτ.1
  have hPdom : ∀ τ ∈ J, ∀ i s y, s ≤ 0 → |P τ i s| *
      Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') ≤ B0 * m i := by
    intro τ hτ i s y hs
    have hk := (hdom i τ hτ.1.le hτ.2.le (-s) u' y y' (neg_nonneg.mpr hs) hu').2.1
    change |ψ (-s) * apsHeatKernelAdj (lam i) τ (-s) u'| * _ ≤ _
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (hB0 _) hk (by positivity) hB00
  have hQdom : ∀ τ ∈ J, ∀ i s y, s ≤ 0 → |Q τ i s| *
      Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') ≤ (B2 + 2 * B1) * m i := by
    intro τ hτ i s y hs
    have hd := hdom i τ hτ.1.le hτ.2.le (-s) u' y y' (neg_nonneg.mpr hs) hu'
    have hk := hd.2.1
    have hku := hd.2.2.2
    change |deriv (deriv ψ) (-s) * apsHeatKernelAdj (lam i) τ (-s) u' +
      2 * deriv ψ (-s) * deriv (fun u => apsHeatKernelAdj (lam i) τ u u') (-s)| * _ ≤ _
    rw [(hasDerivAt_apsHeatKernelAdj (lam i) (hτpos τ hτ) (-s) u').deriv]
    set S := Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y')
    have hS : 0 ≤ S := Real.sqrt_nonneg _
    calc |deriv (deriv ψ) (-s) * apsHeatKernelAdj (lam i) τ (-s) u' +
          2 * deriv ψ (-s) * apsHeatKernelAdjDu (lam i) τ (-s) u'| * S
        ≤ (|deriv (deriv ψ) (-s)| * |apsHeatKernelAdj (lam i) τ (-s) u'| +
            2 * |deriv ψ (-s)| * |apsHeatKernelAdjDu (lam i) τ (-s) u'|) * S := by
          refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) hS
          rw [abs_mul, abs_mul, abs_mul, abs_two]
      _ = |deriv (deriv ψ) (-s)| * (|apsHeatKernelAdj (lam i) τ (-s) u'| * S) +
            2 * |deriv ψ (-s)| * (|apsHeatKernelAdjDu (lam i) τ (-s) u'| * S) := by ring
      _ ≤ B2 * m i + 2 * B1 * m i :=
          add_le_add (mul_le_mul (hB2 _) hk (by positivity) hB20)
            (mul_le_mul (mul_le_mul_of_nonneg_left (hB1 _) (by norm_num)) hku (by positivity)
              (by positivity))
      _ = (B2 + 2 * B1) * m i := by ring
  have hP0 : ∀ τ i s, s < -R / 2 ∨ ε < s → P τ i s = 0 := fun τ i s hs =>
    adjProfile_eq_zero_off hψ0 hψε _ u' τ hs
  have hQ0 : ∀ τ i s, s < -R / 2 ∨ ε < s → Q τ i s = 0 := fun τ i s hs =>
    adjCommutator_eq_zero_off hψ0 hψε _ u' τ hs
  set bnd : evenSigIdx h oY → ℝ := fun i => (C1 * B0 + C2 * B0 + C1 * (B2 + 2 * B1)) * m i
  have hbnd : Summable bnd := hm.mul_left _
  have hFb : ∀ i τ, τ ∈ J → ∀ᵐ x ∂μ, |F i τ x| ≤ bnd i := fun i τ hτ =>
    (ae_restrict_iff' hKm).mpr (Filter.Eventually.of_forall fun x hx => by
      refine (hC1 (hP τ) (hP0 τ) (hPdom τ hτ) i x hx).trans ?_
      have := hm0 i
      change C1 * (B0 * m i) ≤ (C1 * B0 + C2 * B0 + C1 * (B2 + 2 * B1)) * m i
      nlinarith [mul_nonneg hC20 hB00, mul_nonneg hC10 (add_nonneg hB20 (mul_nonneg
        (by norm_num : (0:ℝ) ≤ 2) hB10)), mul_nonneg (mul_nonneg hC20 hB00) this,
        mul_nonneg (mul_nonneg hC10 (add_nonneg hB20 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB10)))
          this])
  have hGb : ∀ i τ, τ ∈ J → ∀ᵐ x ∂μ, |G i τ x| ≤ bnd i := fun i τ hτ =>
    (ae_restrict_iff' hKm).mpr (Filter.Eventually.of_forall fun x hx => by
      have h2 := hC2 (hP τ) (hP0 τ) (hPdom τ hτ) i x hx
      have h3 := hC1 (hQ τ) (hQ0 τ) (hQdom τ hτ) i x hx
      have := hm0 i
      calc |G i τ x| ≤ |T (Dg.dirac (Dg.dirac φ)) (P τ) (hP τ) i x| + |T φ (Q τ) (hQ τ) i x| := by
            change |-T _ _ _ i x - T _ _ _ i x| ≤ _
            rw [show -T (Dg.dirac (Dg.dirac φ)) (P τ) (hP τ) i x - T φ (Q τ) (hQ τ) i x =
              -(T (Dg.dirac (Dg.dirac φ)) (P τ) (hP τ) i x + T φ (Q τ) (hQ τ) i x) by ring, abs_neg]
            exact abs_add_le _ _
        _ ≤ C2 * (B0 * m i) + C1 * ((B2 + 2 * B1) * m i) := add_le_add h2 h3
        _ ≤ bnd i := by
            change _ ≤ (C1 * B0 + C2 * B0 + C1 * (B2 + 2 * B1)) * m i
            nlinarith [mul_nonneg (mul_nonneg hC10 hB00) this])
  have hint : ∀ H f hf i, IntegrableOn (T H f hf i) K
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) := fun H f hf i =>
    (hTc H f hf i).continuousOn.integrableOn_compact hK
  have hintU : ∀ (Φ H : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4), IntegrableOn (fun x => tupleInnerAt g x Φ H) K
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) := fun Φ H =>
    (continuous_tupleInnerAt_of_smooth Φ H).continuousOn.integrableOn_compact hK
  have hsplitT : ∀ H f hf i, ∫ x in K, T H f hf i x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g =
      WY.pairCovec h (evenSigForm h oY i) y' e * ∫ x in K, tupleInnerAt g x (neckPushT c
          (modeForm h oY.opposite (f i) (hf i) (evenModeTuple (evenSigForm h oY i)))) H
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g +
        WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
          ∫ x in K, tupleInnerAt g x (neckPushT c (modeForm h oY.opposite (f i) (hf i)
            (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))))) H
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g := fun H f hf i => by
    rw [integral_add ((hintU _ _).const_mul _) ((hintU _ _).const_mul _), integral_const_mul,
      integral_const_mul]
  have hd : ∀ i τ, τ ∈ J → HasDerivAt (fun σ => ∫ x, F i σ x ∂μ) (∫ x, G i τ x ∂μ) τ := by
    intro i τ hτ
    have hev := isBEigen_evenModeTuple h oY ((evenSigEigenvalue_spec h oY).2.1 i)
    have hod := isBEigen_oddModeTuple h oY ((evenSigEigenvalue_spec h oY).2.1 i)
    have dE := hasDerivAt_setInt_neckPushT_adjMode (hχ := hχ) hc hχV W hWV hWs hU hUS hχU hR
      hAU hAW hwS hwV hKm hAK hKs (isBEigen_opposite h oY hev) hψ u' hψ0 hψε hψ1 hφ (hAPS _ _ hev).1 (hAPS _ _ hev).2
      (hτpos τ hτ)
    have dO := hasDerivAt_setInt_neckPushT_adjMode (hχ := hχ) hc hχV W hWV hWs hU hUS hχU hR
      hAU hAW hwS hwV hKm hAK hKs (isBEigen_opposite h oY hod) hψ u' hψ0 hψε hψ1 hφ (hAPS _ _ hod).1 (hAPS _ _ hod).2
      (hτpos τ hτ)
    have hfun : (fun σ => ∫ x, F i σ x ∂μ) = fun σ =>
        WY.pairCovec h (evenSigForm h oY i) y' e * ∫ x in K, tupleInnerAt g x (neckPushT c
          (modeForm h oY.opposite (P σ i) (hP σ i) (evenModeTuple (evenSigForm h oY i)))) φ
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g +
        WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
          ∫ x in K, tupleInnerAt g x (neckPushT c (modeForm h oY.opposite (P σ i) (hP σ i)
            (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))))) φ
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g :=
      funext fun σ => hsplitT φ (P σ) (hP σ) i
    have hval : ∫ x, G i τ x ∂μ =
        WY.pairCovec h (evenSigForm h oY i) y' e *
          (-(∫ x in K, tupleInnerAt g x (neckPushT c (modeForm h oY.opposite (P τ i) (hP τ i)
            (evenModeTuple (evenSigForm h oY i)))) (Dg.dirac (Dg.dirac φ))
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) -
          ∫ x in K, tupleInnerAt g x (neckPushT c (modeForm h oY.opposite (Q τ i) (hQ τ i)
            (evenModeTuple (evenSigForm h oY i)))) φ
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) +
        WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
          (-(∫ x in K, tupleInnerAt g x (neckPushT c (modeForm h oY.opposite (P τ i) (hP τ i)
            (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))))) (Dg.dirac (Dg.dirac φ))
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) -
          ∫ x in K, tupleInnerAt g x (neckPushT c (modeForm h oY.opposite (Q τ i) (hQ τ i)
            (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))))) φ
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) := by
      change ∫ x in K, (-T (Dg.dirac (Dg.dirac φ)) (P τ) (hP τ) i x - T φ (Q τ) (hQ τ) i x)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g = _
      rw [integral_sub (f := fun x => -T (Dg.dirac (Dg.dirac φ)) (P τ) (hP τ) i x)
        (g := fun x => T φ (Q τ) (hQ τ) i x) (hint _ _ _ i).neg (hint _ _ _ i),
        integral_neg (f := fun x => T (Dg.dirac (Dg.dirac φ)) (P τ) (hP τ) i x), hsplitT, hsplitT]
      ring
    rw [hfun, hval]
    exact (dE.const_mul _).add (dO.const_mul _)
  have hmF : ∀ i τ, τ ∈ J → AEStronglyMeasurable (F i τ) μ := fun i τ _ =>
    (hTc _ _ _ i).aestronglyMeasurable
  have hmG : ∀ i τ, τ ∈ J → AEStronglyMeasurable (G i τ) μ := fun i τ _ =>
    ((hTc _ _ _ i).neg.sub (hTc _ _ _ i)).aestronglyMeasurable
  have key := Analysis.hasDerivAt_integral_tsum hbnd isOpen_Ioo isPreconnected_Ioo htJ hmF hmG
    hFb hGb hd
  have hGt : ∫ x, ∑' i, G i t x ∂μ =
      ∫ x in K, (-fibrePair4 WM g (Dg.dirac (Dg.dirac φ)) x
          (neckWeight c ψ x • cylKernel4Minus WY WM h oY c c.symm t x x' b) -
        fibrePair4 WM g φ x (neckWeight c (deriv (deriv ψ)) x •
            cylKernel4Minus WY WM h oY c c.symm t x x' b +
          neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4MinusDu WY WM h oY c c.symm t x x' b))
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g :=
    setIntegral_congr_fun hKm fun x hx =>
      (((hasSum_cylColumnMinus WY WM h oY g o c hc hwS hwV hKs (Dg.dirac (Dg.dirac φ)) hψ hψ0 hψε ht
        ht1.le hu' hx' b hx).neg.sub (hasSum_cylCommutatorColumnMinus WY WM h oY g o c hc hwS hwV hKs
          φ hψ hψ0 hψε ht ht1.le hu' hx' b hx)).tsum_eq)
  rw [hGt] at key
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds htJ] with τ hτ
  exact setIntegral_congr_fun hKm fun x hx =>
    ((hasSum_cylColumnMinus WY WM h oY g o c hc hwS hwV hKs φ hψ hψ0 hψε (hτpos τ hτ) hτ.2.le hu' hx' b
      hx).tsum_eq).symm

end CylColumnH4Minus

end Collar
end IndexTheory

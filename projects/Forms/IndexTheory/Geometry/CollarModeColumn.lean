import IndexTheory.Geometry.CollarWhitneyMode
import IndexTheory.Geometry.DiracPointwiseGreen

/-!
# Columns of the carried-over cylinder kernel as mode sums

The pairing of a carried-over cylinder kernel column with a form is the sum of its pairings with
the pushed-forward collar mode forms.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace Collar

section ModeColumn

open SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M)

/-- The top-degree projection of the four-dimensional Whitney fibre. -/
def fibrePr₄ {n : ℕ} : Whitney.FormFibre4 n →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- **The fibre pairing with a form tuple** `v ↦ ⟪ρ_x v, H(x)⟫_g`, summed over degrees: the pairing in
which the Whitney columns of the parametrix are tested. -/
def fibrePair4 (H : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) (x : M) : Whitney.FormFibre4 WM.n →L[ℝ] ℝ :=
  (WM.formCovec g 0 H.1 x).comp Whitney.FormFibre4.pr₀ +
    (WM.formCovec g 1 H.2.1 x).comp Whitney.FormFibre4.pr₁ +
      (WM.formCovec g 2 H.2.2.1 x).comp Whitney.FormFibre4.pr₂ +
        (WM.formCovec g 3 H.2.2.2.1 x).comp Whitney.FormFibre4.pr₃ +
          (WM.formCovec g 4 H.2.2.2.2 x).comp fibrePr₄

omit [T2Space M] in
/-- On Whitney values of form tuples the fibre pairing is the pointwise pairing. -/
theorem fibrePair4_formVec4
    (Φ H : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) (x : M) :
    fibrePair4 WM g H x (formVec4 WM Φ x) = tupleInnerAt g x Φ H := by
  unfold fibrePair4 tupleInnerAt
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, Whitney.Data.formCovec_apply]
  have e0 : Whitney.FormFibre4.pr₀ (formVec4 WM Φ x) = WM.ι 0 x (Φ.1 x) := rfl
  have e1 : Whitney.FormFibre4.pr₁ (formVec4 WM Φ x) = WM.ι 1 x (Φ.2.1 x) := rfl
  have e2 : Whitney.FormFibre4.pr₂ (formVec4 WM Φ x) = WM.ι 2 x (Φ.2.2.1 x) := rfl
  have e3 : Whitney.FormFibre4.pr₃ (formVec4 WM Φ x) = WM.ι 3 x (Φ.2.2.2.1 x) := rfl
  have e4 : fibrePr₄ (formVec4 WM Φ x) = WM.ι 4 x (Φ.2.2.2.2 x) := rfl
  have r : ∀ (k : ℕ) (α : TangentSpace 𝓘(ℝ, EM) x [⋀^Fin k]→L[ℝ] ℝ),
      WM.ρ k x (WM.ι k x α) = α := fun k α => WM.ρ_ι k x α
  rw [e0, e1, e2, e3, e4, r, r, r, r, r,
    metricExteriorInnerAt_symm g x (H.1 x), metricExteriorInnerAt_symm g x (H.2.1 x),
    metricExteriorInnerAt_symm g x (H.2.2.1 x), metricExteriorInnerAt_symm g x (H.2.2.2.1 x),
    metricExteriorInnerAt_symm g x (H.2.2.2.2 x)]

/-- The even mode tuple `(f, 0, w, 0)` of an even pair `(f, w)`. -/
def evenModeTuple (φ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) :
    DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3 :=
  (φ.1, 0, φ.2, 0)

/-- The odd mode tuple `(0, β, 0, γ)` of an odd pair `(β, γ)`. -/
def oddModeTuple (ψ : DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 3) :
    DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3 :=
  (0, ψ.1, 0, ψ.2)

omit [T2Space Y] in
theorem isBEigen_evenModeTuple {φ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2}
    {lam : ℝ} (hφ : evenSignatureOperator3 h oY φ = lam • φ) :
    IsBEigen h oY (evenModeTuple φ) lam := by
  refine ⟨hφ, ?_⟩
  change oddSignatureOperator3 h oY 0 = lam • 0
  rw [map_zero, smul_zero]

omit [T2Space Y] in
theorem isBEigen_oddModeTuple {φ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2}
    {lam : ℝ} (hφ : evenSignatureOperator3 h oY φ = lam • φ) :
    IsBEigen h oY (oddModeTuple (evenOddStar h oY φ)) lam := by
  refine ⟨?_, (oddSignatureOperator3_eigen_iff h oY φ lam).mpr hφ⟩
  change evenSignatureOperator3 h oY 0 = lam • 0
  rw [map_zero, smul_zero]

omit [T2Space Y] in
theorem pairVec_zero (y : Y) : WY.pairVec (0, 0) y = 0 := by
  unfold Whitney.Data.pairVec Whitney.Data.formVec Whitney.Data.EvenFibre.mk
  rw [DifferentialForm.zero_apply, DifferentialForm.zero_apply]
  exact Prod.ext (map_zero _) (map_zero _)

omit [T2Space Y] in
theorem oddPairVec_zero (y : Y) : WY.oddPairVec (0, 0) y = 0 := by
  unfold Whitney.Data.oddPairVec Whitney.Data.formVec Whitney.Data.OddFibre.mk
  rw [DifferentialForm.zero_apply, DifferentialForm.zero_apply]
  exact Prod.ext (map_zero _) (map_zero _)

end ModeColumn

end Collar

namespace Collar

section ModeColumnSeries

open SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

omit [T2Space M] in
/-- Even mode terms `κ_i · ⟨φ_i(y′), ·⟩ ι φ_i(y)` are summable in operator norm as soon as
`|κ_i| √(|φ_i(y)|² |φ_i(y′)|²)` is dominated by a summable sequence. -/
theorem summable_evenModeKernelTerm {κ : evenSigIdx h oY → ℝ} {m : evenSigIdx h oY → ℝ}
    (hm : Summable m) {y y' : Y}
    (hdom : ∀ i, |κ i| * Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') ≤ m i) :
    Summable fun i => WY.modeKernelTerm h (κ i) (evenSigForm h oY i) y y' := by
  obtain ⟨C, hC0, hC⟩ := WY.exists_norm_pairKernel_le h
  refine Summable.of_norm_bounded (hm.mul_left C) fun i => ?_
  rw [Whitney.Data.norm_modeKernelTerm]
  have hk : ‖WY.pairKernel h (evenSigForm h oY i) y y'‖ ≤
      C * (Real.sqrt (pairDensity h (evenSigForm h oY i) y) *
        Real.sqrt (pairDensity h (evenSigForm h oY i) y')) := hC (evenSigForm h oY i) y y'
  rw [← Real.sqrt_mul (pairDensity_nonneg h _ y)] at hk
  calc |κ i| * ‖WY.pairKernel h (evenSigForm h oY i) y y'‖
      ≤ |κ i| * (C * Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y')) :=
        mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ = C * (|κ i| * Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y')) := by ring
    _ ≤ C * m i := mul_le_mul_of_nonneg_left (hdom i) hC0

omit [T2Space M] in
/-- Odd mode terms (star images of the even eigenforms) are summable under the same domination. -/
theorem summable_oddModeKernelTerm {κ : evenSigIdx h oY → ℝ} {m : evenSigIdx h oY → ℝ}
    (hm : Summable m) {y y' : Y}
    (hdom : ∀ i, |κ i| * Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') ≤ m i) :
    Summable fun i => WY.oddModeKernelTerm h (κ i) (evenOddStar h oY (evenSigForm h oY i)) y y' := by
  obtain ⟨C, hC0, hC⟩ := WY.exists_norm_oddPairKernel_le h
  refine Summable.of_norm_bounded (hm.mul_left C) fun i => ?_
  rw [Whitney.Data.norm_oddModeKernelTerm]
  have hk : ‖WY.oddPairKernel h (evenOddStar h oY (evenSigForm h oY i)) y y'‖ ≤
      C * (Real.sqrt (oddPairDensity h (evenOddStar h oY (evenSigForm h oY i)) y) *
        Real.sqrt (oddPairDensity h (evenOddStar h oY (evenSigForm h oY i)) y')) :=
    hC (evenOddStar h oY (evenSigForm h oY i)) y y'
  rw [← Real.sqrt_mul (oddPairDensity_nonneg h _ y)] at hk
  rw [oddPairDensity_evenOddStar, oddPairDensity_evenOddStar] at hk
  calc |κ i| * ‖WY.oddPairKernel h (evenOddStar h oY (evenSigForm h oY i)) y y'‖
      ≤ |κ i| * (C * Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y')) :=
        mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ = C * (|κ i| * Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y')) := by ring
    _ ≤ C * m i := mul_le_mul_of_nonneg_left (hdom i) hC0

/-- **Even mode series in Whitney coordinates as pairings with pushed mode forms.** If the
profiles satisfy `f_i(s) = r κ_i` at the neck point `c(y, s)`, then the fibre pairing of
`r Emb⁺ ((Σ_i κ_i ⟨φ_i(y′), ·⟩ ι φ_i(y)) e, 0)` with `H` is
`Σ_i ⟨φ_i(y′), e⟩ ⟪push modeForm(f_i, (f_i⁰, 0, w_i, 0)), H⟫`. -/
theorem hasSum_fibrePair4_evenSeries {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V)
    (H : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4)
    {f : evenSigIdx h oY → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (κ : evenSigIdx h oY → ℝ)
    (r : ℝ) {y y' : Y} {s : ℝ} (e : Whitney.Data.EvenFibre WY.n)
    (hsum : Summable fun i => WY.modeKernelTerm h (κ i) (evenSigForm h oY i) y y')
    (hsupp : ∀ i, TupleNeckSupportedIn c V
      (modeForm h oY (f i) (hf i) (evenModeTuple (evenSigForm h oY i))))
    (hp : ((y, s) : Y × ℝ) ∈ c.source) (hpV : ((y, s) : Y × ℝ) ∈ V) (hfs : ∀ i, f i s = r * κ i) :
    HasSum (fun i => WY.pairCovec h (evenSigForm h oY i) y' e *
        tupleInnerAt g (c (y, s)) (neckPushT c
          (modeForm h oY (f i) (hf i) (evenModeTuple (evenSigForm h oY i)))) H)
      (fibrePair4 WM g H (c (y, s)) (r • embPlus WY WM h oY c.symm (c (y, s))
        ((∑' i, WY.modeKernelTerm h (κ i) (evenSigForm h oY i) y y') e, 0))) := by
  set x := c (y, s)
  set L : (Whitney.Data.EvenFibre WY.n →L[ℝ] Whitney.Data.EvenFibre WY.n) →L[ℝ] ℝ :=
    ((fibrePair4 WM g H x).comp (r • ((embPlus WY WM h oY c.symm x).comp
      (ContinuousLinearMap.inl ℝ _ _)))).comp (ContinuousLinearMap.apply ℝ _ e) with hL
  have hs := hsum.hasSum.mapL L
  convert hs using 1
  swap
  · rfl
  funext i
  set φ := evenSigForm h oY i
  set a := WY.pairCovec h φ y' e
  rw [← fibrePair4_formVec4 WM g, formVec4_neckPushT_modeForm (WY := WY) (WM := WM) (c := c)
    (h := h) (oY := oY) (g := g) (o := o) hc _ _ _ (hsupp i) hp hpV]
  change a * fibrePair4 WM g H x (f i s • embPlus WY WM h oY c.symm x
      (WY.pairVec φ y, WY.oddPairVec (0, 0) y)) =
    fibrePair4 WM g H x (r • embPlus WY WM h oY c.symm x (a • (κ i • WY.pairVec φ y), 0))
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
theorem hasSum_fibrePair4_oddSeries {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V)
    (H : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4)
    {f : evenSigIdx h oY → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (κ : evenSigIdx h oY → ℝ)
    (r : ℝ) {y y' : Y} {s : ℝ} (e : Whitney.Data.OddFibre WY.n)
    (hsum : Summable fun i =>
      WY.oddModeKernelTerm h (κ i) (evenOddStar h oY (evenSigForm h oY i)) y y')
    (hsupp : ∀ i, TupleNeckSupportedIn c V
      (modeForm h oY (f i) (hf i) (oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))))
    (hp : ((y, s) : Y × ℝ) ∈ c.source) (hpV : ((y, s) : Y × ℝ) ∈ V) (hfs : ∀ i, f i s = r * κ i) :
    HasSum (fun i => WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e *
        tupleInnerAt g (c (y, s)) (neckPushT c
          (modeForm h oY (f i) (hf i) (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))))) H)
      (fibrePair4 WM g H (c (y, s)) (r • embPlus WY WM h oY c.symm (c (y, s))
        (0, (∑' i, WY.oddModeKernelTerm h (κ i) (evenOddStar h oY (evenSigForm h oY i)) y y') e))) := by
  set x := c (y, s)
  set L : (Whitney.Data.OddFibre WY.n →L[ℝ] Whitney.Data.OddFibre WY.n) →L[ℝ] ℝ :=
    ((fibrePair4 WM g H x).comp (r • ((embPlus WY WM h oY c.symm x).comp
      (ContinuousLinearMap.inr ℝ _ _)))).comp (ContinuousLinearMap.apply ℝ _ e) with hL
  have hs := hsum.hasSum.mapL L
  convert hs using 1
  swap
  · rfl
  funext i
  set φ := evenOddStar h oY (evenSigForm h oY i)
  set a := WY.oddPairCovec h φ y' e
  rw [← fibrePair4_formVec4 WM g, formVec4_neckPushT_modeForm (WY := WY) (WM := WM) (c := c)
    (h := h) (oY := oY) (g := g) (o := o) hc _ _ _ (hsupp i) hp hpV]
  change a * fibrePair4 WM g H x (f i s • embPlus WY WM h oY c.symm x
      (WY.pairVec (0, 0) y, WY.oddPairVec φ y)) =
    fibrePair4 WM g H x (r • embPlus WY WM h oY c.symm x (0, a • (κ i • WY.oddPairVec φ y)))
  rw [pairVec_zero]
  have e1 : (((0 : Whitney.Data.EvenFibre WY.n), a • (κ i • WY.oddPairVec φ y)) :
      Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n) =
      (a * κ i) • (0, WY.oddPairVec φ y) := by
    rw [Prod.smul_mk, smul_zero, smul_smul]
  rw [e1, hfs i]
  simp only [map_smul, smul_eq_mul]
  ring

end ModeColumnSeries

end Collar

namespace Collar

section ModeColumnBound

open SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

omit [T2Space M] in
/-- The fibre pairing with a smooth form tuple depends continuously on the point. -/
theorem continuous_fibrePair4
    (H : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) :
    Continuous (fibrePair4 WM g H) := by
  unfold fibrePair4
  exact (((((WM.continuous_formCovec g 0 H.1).clm_comp continuous_const).add
    ((WM.continuous_formCovec g 1 H.2.1).clm_comp continuous_const)).add
    ((WM.continuous_formCovec g 2 H.2.2.1).clm_comp continuous_const)).add
    ((WM.continuous_formCovec g 3 H.2.2.2.1).clm_comp continuous_const)).add
    ((WM.continuous_formCovec g 4 H.2.2.2.2).clm_comp continuous_const)

/-- **Pointwise bound for a pushed mode form paired with a test tuple** at a neck point:
`|⟪push modeForm(f, ξ), H⟫_{c(y,s)}| ≤ |f(s)| ‖⟪ρ ·, H⟫‖ ‖Emb⁺‖ ‖(V_{ξ_ev}(y), V_{ξ_odd}(y))‖`. -/
theorem abs_tupleInnerAt_neckPushT_modeForm_le {V : Set (Y × ℝ)}
    (hc : IsometricNeckOn c h oY g o V) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3)
    (hsupp : TupleNeckSupportedIn c V (modeForm h oY f hf ξ))
    (H : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) {y : Y} {s : ℝ}
    (hp : ((y, s) : Y × ℝ) ∈ c.source) (hpV : ((y, s) : Y × ℝ) ∈ V) :
    |tupleInnerAt g (c (y, s)) (neckPushT c (modeForm h oY f hf ξ)) H| ≤
      |f s| * (‖fibrePair4 WM g H (c (y, s))‖ * (‖embPlus WY WM h oY c.symm (c (y, s))‖ *
        ‖((WY.pairVec (ξ.1, ξ.2.2.1) y, WY.oddPairVec (ξ.2.1, ξ.2.2.2) y) :
          Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n)‖)) := by
  rw [← fibrePair4_formVec4 WM g, formVec4_neckPushT_modeForm (WY := WY) (WM := WM) (c := c)
    (h := h) (oY := oY) (g := g) (o := o) hc _ _ _ hsupp hp hpV, map_smul, smul_eq_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  exact ((fibrePair4 WM g H _).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((embPlus WY WM h oY c.symm _).le_opNorm _) (norm_nonneg _))

end ModeColumnBound

end Collar

end IndexTheory

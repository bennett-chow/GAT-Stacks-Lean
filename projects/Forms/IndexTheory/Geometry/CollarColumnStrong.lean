import IndexTheory.Geometry.CollarCylinderH4
import IndexTheory.Geometry.CollarModeColumnData
import IndexTheory.Geometry.CollarPullDirac
import IndexTheory.Geometry.CollarHalfStokes
import IndexTheory.Geometry.CollarHalfBoundary

/-!
# The strong heat equation for the collar columns

Green's formula on the domain, the weak-to-strong identity for the collar columns and the bump
argument give the heat equation for the columns pointwise at every point of the domain.
-/
noncomputable section
open Set MeasureTheory Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

namespace Collar

section ColumnGreenK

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

omit [CompactSpace Y] [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
/-- The boundary form `ω(α, β)` vanishes where the tuple `β` vanishes. -/
theorem diracBoundaryForm_apply_eq_zero_of_right
    (α β : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) {p : Y × ℝ}
    (hβ : β.1 p = 0 ∧ β.2.1 p = 0 ∧ β.2.2.1 p = 0 ∧ β.2.2.2.1 p = 0 ∧ β.2.2.2.2 p = 0) :
    diracBoundaryForm (productMetric h) (timeFirstOrientation h oY) α β p = 0 := by
  have hanti : diracBoundaryForm (productMetric h) (timeFirstOrientation h oY) α β =
      -diracBoundaryForm (productMetric h) (timeFirstOrientation h oY) β α := by
    unfold diracBoundaryForm
    rw [neg_sub]
  rw [hanti, DifferentialForm.neg_apply,
    diracBoundaryForm_apply_eq_zero_of_left h oY β α hβ, smul_zero]

omit [T2Space Y] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- A tuple vanishing on `{s < -R/2} ∪ {ε < s}` is neck-supported once the window lies in the neck
source and in `V`. -/
theorem tupleNeckSupportedIn_of_vanishes {R ε : ℝ}
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {Φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hΦ0 : TupleVanishesOn Φ {p | p.2 < -R / 2 ∨ ε < p.2}) : TupleNeckSupportedIn c V Φ := by
  have hK : IsCompact ((univ : Set Y) ×ˢ Icc (-R / 2) ε) := isCompact_univ.prod isCompact_Icc
  have hout : ∀ p : Y × ℝ, p ∉ (univ : Set Y) ×ˢ Icc (-R / 2) ε → p.2 < -R / 2 ∨ ε < p.2 := by
    intro p hp
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    exact hp ⟨mem_univ _, hcon.1, hcon.2⟩
  exact ⟨⟨_, hK, hwS, hwV, fun p hp => (hΦ0 p (hout p hp)).1⟩,
    ⟨_, hK, hwS, hwV, fun p hp => (hΦ0 p (hout p hp)).2.1⟩,
    ⟨_, hK, hwS, hwV, fun p hp => (hΦ0 p (hout p hp)).2.2.1⟩,
    ⟨_, hK, hwS, hwV, fun p hp => (hΦ0 p (hout p hp)).2.2.2.1⟩,
    ⟨_, hK, hwS, hwV, fun p hp => (hΦ0 p (hout p hp)).2.2.2.2⟩⟩

/-- **Green's formula on `K` for pushed collar tuples against tests vanishing near `∂K`**:
`∫_K ⟪push Φ, D²φ⟫ = ∫_K ⟪D²(push Φ), φ⟫` when `Φ` vanishes off the window and `χ c^*φ` vanishes for
`s > -δ`. -/
theorem setIntegral_green_neckPushT (hc : IsometricNeckOn c h oY g o V)
    (hχV : tsupport χ ⊆ V) (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {U : Set (Y × ℝ)} (hU : IsOpen U)
    (hUS : U ⊆ c.source) (hχU : ∀ p ∈ U, χ p = 1) {R ε : ℝ} (hR : 0 < R)
    (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U) (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {K : Set M} (hK : MeasurableSet K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {Φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hΦ0 : TupleVanishesOn Φ {p | p.2 < -R / 2 ∨ ε < p.2})
    (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) {δ : ℝ} (hδ : 0 < δ)
    (hφ0 : TupleVanishesOn (collarPullT c χ hχ φ) {p | -δ < p.2}) :
    ∫ x in K, tupleInnerAt g x (neckPushT c Φ)
        ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ))
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g =
      ∫ x in K, tupleInnerAt g x
        ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac (neckPushT c Φ))) φ
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g := by
  set C := signatureComplex4 (productMetric h) (timeFirstOrientation h oY)
  set A := (univ : Set Y) ×ˢ Ioc (-R) 0
  set G := collarPullT c χ hχ φ
  have hO : IsOpen {p : Y × ℝ | p.2 < -R / 2 ∨ ε < p.2} :=
    (isOpen_lt continuous_snd continuous_const).union (isOpen_lt continuous_const continuous_snd)
  have hO' : IsOpen {p : Y × ℝ | -δ < p.2} := isOpen_lt continuous_const continuous_snd
  have hDΦ0 := hΦ0.dirac (productMetric h) (timeFirstOrientation h oY) hO
  have hDDΦ0 := hDΦ0.dirac (productMetric h) (timeFirstOrientation h oY) hO
  have hDG0 := hφ0.dirac (productMetric h) (timeFirstOrientation h oY) hO'
  have hχA : ∀ p ∈ A, χ p = 1 := fun p hp => hχU p (hAU hp)
  have hoff : ∀ {Ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4},
      TupleVanishesOn Ψ {p | p.2 < -R / 2 ∨ ε < p.2} →
      TupleVanishesOn Ψ {p | p ∈ c.source ∧ c p ∈ K ∧ p ∉ A} := fun hΨ p hp => by
    refine hΨ p ?_
    by_contra hcon
    rw [mem_ofPred_eq, not_or, not_lt, not_lt] at hcon
    have h0 := hKs p hp.1 hp.2.1 hcon.1 hcon.2
    exact hp.2.2 ⟨mem_univ _, by linarith, h0⟩
  have hA : MeasurableSet A := measurableSet_collarSlab R
  -- left side to the slab
  have e1 := setIntegral_tupleInnerAt_neckPushT (hχ := hχ) hc W hWV hWs hA hAW hχA
    (tupleNeckSupportedIn_of_vanishes hwS hwV hΦ0) hK hAK (hoff hΦ0)
    ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ))
  have hDD := dirac_dirac_collarPullT_vanishesOn (hχ := hχ) hc hχV hU hUS hχU φ
  have e2 : ∫ p in A, tupleInnerAt (productMetric h) p Φ
        (collarPullT c χ hχ ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ)))
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) =
      ∫ p in A, tupleInnerAt (productMetric h) p Φ (C.dirac (C.dirac G))
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) :=
    setIntegral_congr_fun hA fun p hp => (tupleInnerAt_congr_right_of_vanishes
      fun q hq => hDD q (by rw [mem_singleton_iff.mp hq]; exact hAU hp)).symm
  -- right side to the slab
  have hsΦ := tupleNeckSupportedIn_of_vanishes hwS hwV hΦ0
  have hsDΦ := tupleNeckSupportedIn_of_vanishes hwS hwV hDΦ0
  have hpush : (signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac (neckPushT c Φ)) =
      neckPushT c (C.dirac (C.dirac Φ)) := by
    rw [neckPushT_dirac hc hsDΦ, neckPushT_dirac hc hsΦ]
  have e3 := setIntegral_tupleInnerAt_neckPushT (hχ := hχ) hc W hWV hWs hA hAW hχA
    (tupleNeckSupportedIn_of_vanishes hwS hwV hDDΦ0) hK hAK (hoff hDDΦ0) φ
  -- Green on the slab
  have hgreen := setIntegral_dirac_sq_green_slab h oY Φ G hR
    (fun y => hΦ0 (y, -R) (Or.inl (by simp only; linarith)))
    (fun y => hDΦ0 (y, -R) (Or.inl (by simp only; linarith)))
  have hbd : slice 0 (diracBoundaryForm (productMetric h) (timeFirstOrientation h oY)
      (C.dirac Φ) G + diracBoundaryForm (productMetric h) (timeFirstOrientation h oY) Φ
        (C.dirac G)) = 0 := by
    apply ContMDiffSection.ext
    intro y
    rw [slice_apply_eq_comp, DifferentialForm.add_apply,
      diracBoundaryForm_apply_eq_zero_of_right _ _ (hφ0 (y, 0) (by show -δ < (0 : ℝ); linarith)),
      diracBoundaryForm_apply_eq_zero_of_right _ _ (hDG0 (y, 0) (by show -δ < (0 : ℝ); linarith)),
      add_zero]
    rfl
  rw [hbd, integralTopForm_zero] at hgreen
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ))
      (M := Y × ℝ) (productMetric h)) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hAc : A ⊆ (univ : Set Y) ×ˢ Icc (-R) 0 := prod_mono le_rfl Ioc_subset_Icc_self
  have hint : ∀ α β : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4,
      IntegrableOn (fun p => tupleInnerAt (productMetric h) p α β) A
        (riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h)) :=
    fun α β => ((continuous_tupleInnerAt h α β).continuousOn.integrableOn_compact
      (isCompact_univ.prod isCompact_Icc)).mono_set hAc
  rw [integral_sub (hint _ _) (hint _ _), sub_eq_zero] at hgreen
  rw [e1, e2, hpush, e3, ← hgreen]

end ColumnGreenK

end Collar

namespace Collar

section ColumnWeakStrong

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

omit [T2Space Y] [CompactSpace Y] in
/-- Slices and normal slices of a tuple vanishing along `s = t` are zero. -/
theorem slices4_normals4_eq_zero_of_vanishes {t : ℝ}
    {X : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hX : TupleVanishesOn X {p | p.2 = t}) : slices4 t X = 0 ∧ normals4 t X = 0 := by
  have hs : ∀ {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k),
      (∀ y, w (y, t) = 0) → slice t w = 0 := fun w hw => by
    apply ContMDiffSection.ext
    intro y
    rw [slice_apply_eq_comp, hw y]
    rfl
  have hn : ∀ {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)),
      (∀ y, w (y, t) = 0) → slice t (normal w) = 0 := fun w hw => hs _ fun y => by
    rw [normal_apply, hw y]
    rfl
  have v := fun y => hX (y, t) rfl
  refine ⟨?_, ?_⟩
  · unfold slices4
    rw [hs _ fun y => (v y).1, hs _ fun y => (v y).2.1, hs _ fun y => (v y).2.2.1,
      hs _ fun y => (v y).2.2.2.1, neg_zero]
    rfl
  · unfold normals4
    rw [hn _ fun y => (v y).2.1, hn _ fun y => (v y).2.2.1, hn _ fun y => (v y).2.2.2.1,
      hn _ fun y => (v y).2.2.2.2, neg_zero]
    rfl

variable (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

/-- **From the weak heat identity to an integral identity for smooth columns.** If `F_τ` is the
Whitney column `Ψ K̃_τ b` on `K` (`0 < τ < 1`), `Φ_t` a pushed collar tuple with Whitney value
`Ψ K̃_t b` and `Φ_C` one with Whitney value the commutator column, and `d/dτ ∫_K ⟪F_τ, φ⟫ =
∫_K ⟪push Φ_T, φ⟫`, then for every `Ω⁺` test `φ` vanishing near `∂K`:
`∫_K ⟪push Φ_T, φ⟫ = −∫_K ⟪D²(push Φ_t), φ⟫ − ∫_K ⟪push Φ_C, φ⟫`. -/
theorem setIntegral_column_strong (hc : IsometricNeckOn c h oY g o V)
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
      DifferentialForm 𝓘(ℝ, EM) M 4} (hφ : φ ∈ (signatureComplex4 g o).plus) {δ : ℝ}
    (hδ : 0 < δ) (hφ0 : TupleVanishesOn (collarPullT c χ hχ φ) {p | -δ < p.2})
    {y' : Y} {u' : ℝ} (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y', -u'))
    (b : Whitney.FormFibre4 WM.n) {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (F : ℝ → M → Whitney.FormFibre4 WM.n)
    (hF : ∀ τ ∈ Ioo 0 1, ∀ x ∈ K, F τ x = neckWeight c ψ x • cylKernel4 WY WM h oY c c.symm τ x x' b)
    (Φt ΦT ΦC : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4)
    (hΦt0 : TupleVanishesOn Φt {p | p.2 < -R / 2 ∨ ε < p.2})
    (hΦt : ∀ x ∈ K, formVec4 WM (neckPushT c Φt) x =
      neckWeight c ψ x • cylKernel4 WY WM h oY c c.symm t x x' b)
    (hΦC : ∀ x ∈ K, formVec4 WM (neckPushT c ΦC) x =
      neckWeight c (deriv (deriv ψ)) x • cylKernel4 WY WM h oY c c.symm t x x' b +
        neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4Du WY WM h oY c c.symm t x x' b)
    (hT : HasDerivAt (fun τ => ∫ x in K, fibrePair4 WM g φ x (F τ x)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g)
      (∫ x in K, fibrePair4 WM g φ x (formVec4 WM (neckPushT c ΦT) x)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) t) :
    ∫ x in K, tupleInnerAt g x (neckPushT c ΦT) φ
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g =
      -(∫ x in K, tupleInnerAt g x ((signatureComplex4 g o).dirac
          ((signatureComplex4 g o).dirac (neckPushT c Φt))) φ
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) -
        ∫ x in K, tupleInnerAt g x (neckPushT c ΦC) φ
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g := by
  set C := signatureComplex4 (productMetric h) (timeFirstOrientation h oY)
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  set G := collarPullT c χ hχ φ
  have hO' : IsOpen {p : Y × ℝ | -δ < p.2} := isOpen_lt continuous_const continuous_snd
  have hG0 : TupleVanishesOn G {p | p.2 = 0} := fun p hp => hφ0 p (by
    simp only [mem_ofPred_eq] at hp ⊢; rw [hp]; linarith)
  have hDG0' := hφ0.dirac (productMetric h) (timeFirstOrientation h oY) hO'
  have hDG0 : TupleVanishesOn (C.dirac G) {p | p.2 = 0} := fun p hp => hDG0' p (by
    simp only [mem_ofPred_eq] at hp ⊢; rw [hp]; linarith)
  have hAPS : ∀ ξ lam, IsBEigen h oY ξ lam →
      (0 ≤ lam → pair4 h (slices4 0 G) ξ = 0) ∧
      (lam < 0 → pair4 h ξ (normals4 0 (C.dirac G)) = 0) := fun ξ lam _ =>
    ⟨fun _ => by
      rw [(slices4_normals4_eq_zero_of_vanishes hG0).1]
      simp [pair4, metricFormL2Inner_zero_left],
     fun _ => by
      rw [(slices4_normals4_eq_zero_of_vanishes hDG0).2]
      simp [pair4, metricFormL2Inner_zero_right]⟩
  have hK6 := hasDerivAt_setIntegral_cylColumn WY WM hc hχV W hWV hWs hU hUS hχU hR hAU hAW hwS
    hwV hK hAK hKs hψ hψ0 hψε hψ1 hφ hAPS hu' hx' b ht ht1
  have heq : (fun τ => ∫ x in K, fibrePair4 WM g φ x (F τ x)
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) =ᶠ[𝓝 t]
      (fun τ => ∫ x in K, fibrePair4 WM g φ x
        (neckWeight c ψ x • cylKernel4 WY WM h oY c c.symm τ x x' b)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) := by
    filter_upwards [Ioo_mem_nhds ht ht1] with τ hτ
    exact setIntegral_congr_fun hKm fun x hx => by rw [hF τ hτ x hx]
  have hVK := (hK6.congr_of_eventuallyEq heq).unique hT
  have hint : ∀ Φ ψ' : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4, IntegrableOn (fun x => tupleInnerAt g x Φ ψ') K
        (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) := fun Φ ψ' =>
    (continuous_tupleInnerAt_of_smooth Φ ψ').continuousOn.integrableOn_compact hK
  have hgreen := setIntegral_green_neckPushT (hχ := hχ) hc hχV W hWV hWs hU hUS hχU hR hAU hAW hwS
    hwV hKm hAK hKs hΦt0 φ hδ hφ0
  calc ∫ x in K, tupleInnerAt g x (neckPushT c ΦT) φ
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g
      = ∫ x in K, fibrePair4 WM g φ x (formVec4 WM (neckPushT c ΦT) x)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g :=
        setIntegral_congr_fun hKm fun x _ => (fibrePair4_formVec4 WM g _ _ x).symm
    _ = ∫ x in K, (-fibrePair4 WM g ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ)) x
          (neckWeight c ψ x • cylKernel4 WY WM h oY c c.symm t x x' b) -
        fibrePair4 WM g φ x (neckWeight c (deriv (deriv ψ)) x •
            cylKernel4 WY WM h oY c c.symm t x x' b +
          neckWeight c (fun u => 2 * deriv ψ u) x • cylKernel4Du WY WM h oY c c.symm t x x' b))
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g := hVK.symm
    _ = ∫ x in K, (-tupleInnerAt g x (neckPushT c Φt)
          ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ)) -
        tupleInnerAt g x (neckPushT c ΦC) φ)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g :=
        setIntegral_congr_fun hKm fun x hx => by
          rw [← hΦt x hx, ← hΦC x hx, fibrePair4_formVec4, fibrePair4_formVec4]
    _ = _ := by
        rw [integral_sub (f := fun x => -tupleInnerAt g x (neckPushT c Φt)
          ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ))) (hint _ _).neg
          (hint _ _), integral_neg, hgreen]

end ColumnWeakStrong

end Collar

namespace Collar

section ColumnBump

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

omit [T2Space Y] [CompactSpace Y] [FiniteDimensional ℝ EM] [SigmaCompactSpace M] in
/-- Pushing a cut-off pullback back to `M` multiplies by the cut-off: on the neck target,
`push (β c^*α) = β(c⁻¹ x) α`. -/
theorem neckPush_collarPull_apply (β : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯)
    (hβ : tsupport β ⊆ c.source) {k : ℕ} (α : DifferentialForm 𝓘(ℝ, EM) M k)
    (hw : NeckSupported c (collarPull c β hβ α)) {x : M} (hx : x ∈ c.target) :
    neckPush c (collarPull c β hβ α) x = β (c.symm x) • α x := by
  have hp : c.symm x ∈ c.source := c.toPartialEquiv.map_target hx
  have hcx : c (c.symm x) = x := c.toPartialEquiv.right_inv hx
  have e := neckPush_apply_of_mem c hw ⟨x, hx⟩
  rw [neckPull_apply] at e
  change neckPush c _ x = _ at e
  rw [e, collarPull_apply_of_mem c β hβ α hp]
  ext v
  change β (c.symm x) * (α (c (c.symm x))) (fun i => mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c
    (c.symm x) (mfderiv 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) c.symm x (v i))) = β (c.symm x) * α x v
  rw [hcx]
  congr 2
  funext i
  exact neck_mfderiv_comp_symm c hx (v i)

omit [T2Space M] [SigmaCompactSpace M] in
/-- The pointwise pairing of a tuple with itself is nonnegative. -/
theorem tupleInnerAt_self_nonneg (x : M)
    (A : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) : 0 ≤ tupleInnerAt g x A A := by
  unfold tupleInnerAt
  have := metricExteriorInnerAt_self_nonneg g x (A.1 x)
  have := metricExteriorInnerAt_self_nonneg g x (A.2.1 x)
  have := metricExteriorInnerAt_self_nonneg g x (A.2.2.1 x)
  have := metricExteriorInnerAt_self_nonneg g x (A.2.2.2.1 x)
  have := metricExteriorInnerAt_self_nonneg g x (A.2.2.2.2 x)
  linarith

omit [T2Space M] [SigmaCompactSpace M] in
/-- A tuple whose pointwise square norm vanishes at `x` vanishes at `x`. -/
theorem tupleVanishesOn_of_tupleInnerAt_self_eq_zero {x : M}
    {A : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4} (hA : tupleInnerAt g x A A = 0) :
    TupleVanishesOn A {x} := by
  intro z hz
  rw [mem_singleton_iff] at hz
  subst hz
  unfold tupleInnerAt at hA
  have h0 := metricExteriorInnerAt_self_nonneg g z (A.1 z)
  have h1 := metricExteriorInnerAt_self_nonneg g z (A.2.1 z)
  have h2 := metricExteriorInnerAt_self_nonneg g z (A.2.2.1 z)
  have h3 := metricExteriorInnerAt_self_nonneg g z (A.2.2.2.1 z)
  have h4 := metricExteriorInnerAt_self_nonneg g z (A.2.2.2.2 z)
  exact ⟨(metricExteriorInnerAt_self_eq_zero g z _).mp (by linarith),
    (metricExteriorInnerAt_self_eq_zero g z _).mp (by linarith),
    (metricExteriorInnerAt_self_eq_zero g z _).mp (by linarith),
    (metricExteriorInnerAt_self_eq_zero g z _).mp (by linarith),
    (metricExteriorInnerAt_self_eq_zero g z _).mp (by linarith)⟩

omit [T2Space M] [SigmaCompactSpace M] in
/-- If every component of `B` at `x` is `a •` that of `A`, then `⟪A, B⟫_x = a ⟪A, A⟫_x`. -/
theorem tupleInnerAt_eq_mul_self_of_smul {x : M} {a : ℝ}
    {A B : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4}
    (hB : B.1 x = a • A.1 x ∧ B.2.1 x = a • A.2.1 x ∧ B.2.2.1 x = a • A.2.2.1 x ∧
      B.2.2.2.1 x = a • A.2.2.2.1 x ∧ B.2.2.2.2 x = a • A.2.2.2.2 x) :
    tupleInnerAt g x A B = a * tupleInnerAt g x A A := by
  have key : ∀ {k : ℕ} (α : TangentSpace 𝓘(ℝ, EM) x [⋀^Fin k]→L[ℝ] ℝ),
      metricExteriorInnerAt g x α (a • α) = a * metricExteriorInnerAt g x α α := fun α => by
    rw [metricExteriorInnerAt_symm, metricExteriorInnerAt_smul_left]
  obtain ⟨e0, e1, e2, e3, e4⟩ := hB
  unfold tupleInnerAt
  rw [e0, e1, e2, e3, e4, key, key, key, key, key]
  ring

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Bump tests force a weakly vanishing `Ω⁺` tuple to vanish on the open collar.** Let `A ∈ Ω⁺(M)`
with `∫_K ⟪A, φ⟫ = 0` for every `Ω⁺` test `φ` whose cut-off pullback `χ c^*φ` vanishes on some
`{s > -δ}` (`δ > 0`). Then `A` vanishes at `c(y, s)` for every `-R < s < 0`. The tests used are
`φ = push(β c^*A)` with `β` a bump in `s`. -/
theorem tupleVanishesOn_of_setIntegral_bump (hc : IsometricNeckOn c h oY g o V)
    (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V) (hWs : (W : Set (Y × ℝ)) ⊆ c.source)
    {R : ℝ} (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W)
    {K : Set M} (hK : IsCompact K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    {A : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4} (hA : A ∈ (signatureComplex4 g o).plus)
    (hint : ∀ φ ∈ (signatureComplex4 g o).plus, ∀ δ : ℝ, 0 < δ →
      TupleVanishesOn (collarPullT c χ hχ φ) {p | -δ < p.2} →
      ∫ x in K, tupleInnerAt g x A φ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g = 0)
    {p : Y × ℝ} (hp1 : -R < p.2) (hp2 : p.2 < 0) : TupleVanishesOn A {c p} := by
  -- the bump in `s`
  set r := min (-p.2) (p.2 + R) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; exact half_pos (lt_min (by linarith) (by linarith))
  have hr1 : p.2 + r < 0 := by
    have := min_le_left (-p.2) (p.2 + R); rw [hr]; linarith
  have hr2 : -R < p.2 - r := by
    have := min_le_right (-p.2) (p.2 + R); rw [hr]; linarith
  let bump : ContDiffBump p.2 := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  have hbc : ContDiff ℝ ∞ (bump : ℝ → ℝ) := bump.contDiff
  let β : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun q => bump q.2, hbc.contMDiff.comp contMDiff_snd⟩
  have hβapp : ∀ q, β q = bump q.2 := fun _ => rfl
  have hβ0 : ∀ q : Y × ℝ, β q ≠ 0 → q.2 ∈ Ioo (p.2 - r) (p.2 + r) := fun q hq => by
    rw [hβapp] at hq
    have hmem : q.2 ∈ Function.support (bump : ℝ → ℝ) := hq
    rw [bump.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  set Kβ : Set (Y × ℝ) := (univ : Set Y) ×ˢ Icc (p.2 - r) (p.2 + r)
  have hKβ : IsCompact Kβ := isCompact_univ.prod isCompact_Icc
  have hKβA : Kβ ⊆ (univ : Set Y) ×ˢ Ioc (-R) 0 := fun q hq =>
    ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have hβt : tsupport β ⊆ Kβ := closure_minimal (fun q hq => ⟨mem_univ _,
    Ioo_subset_Icc_self (hβ0 q hq)⟩) hKβ.isClosed
  have hβS : tsupport β ⊆ c.source := hβt.trans (hKβA.trans (hAW.trans hWs))
  have hβV : tsupport β ⊆ V := hβt.trans (hKβA.trans (hAW.trans hWV))
  have hβz : ∀ q, q ∉ Kβ → β q = 0 := fun q hq => by
    by_contra hne
    exact hq (hβt (subset_tsupport _ hne))
  -- the test
  set w := collarPullT c β hβS A
  have hns : ∀ {k : ℕ} (α : DifferentialForm 𝓘(ℝ, EM) M k),
      NeckSupportedIn c V (collarPull c β hβS α) := fun α =>
    ⟨Kβ, hKβ, hKβA.trans (hAW.trans hWs), hKβA.trans (hAW.trans hWV),
      fun q hq => collarPull_apply_of_eq_zero c β hβS α (hβz q hq)⟩
  have hw : TupleNeckSupportedIn c V w := ⟨hns _, hns _, hns _, hns _, hns _⟩
  set φ := neckPushT c w
  have hφ : φ ∈ (signatureComplex4 g o).plus :=
    neckPushT_mem_plus hc hw (collarPullT_mem_plus (χ := β) (hχ := hβS) hc hβV hA)
  have hφx : ∀ x, x ∈ c.target →
      φ.1 x = β (c.symm x) • A.1 x ∧ φ.2.1 x = β (c.symm x) • A.2.1 x ∧
      φ.2.2.1 x = β (c.symm x) • A.2.2.1 x ∧ φ.2.2.2.1 x = β (c.symm x) • A.2.2.2.1 x ∧
      φ.2.2.2.2 x = β (c.symm x) • A.2.2.2.2 x := fun x hx =>
    ⟨neckPush_collarPull_apply β hβS _ (hns _).neckSupported hx,
      neckPush_collarPull_apply β hβS _ (hns _).neckSupported hx,
      neckPush_collarPull_apply β hβS _ (hns _).neckSupported hx,
      neckPush_collarPull_apply β hβS _ (hns _).neckSupported hx,
      neckPush_collarPull_apply β hβS _ (hns _).neckSupported hx⟩
  have hφout : ∀ x, x ∉ c.target →
      φ.1 x = (0 : ℝ) • A.1 x ∧ φ.2.1 x = (0 : ℝ) • A.2.1 x ∧
      φ.2.2.1 x = (0 : ℝ) • A.2.2.1 x ∧ φ.2.2.2.1 x = (0 : ℝ) • A.2.2.2.1 x ∧
      φ.2.2.2.2 x = (0 : ℝ) • A.2.2.2.2 x := fun x hx => by
    simp only [zero_smul]
    exact ⟨neckPush_apply_of_not_mem c hx, neckPush_apply_of_not_mem c hx,
      neckPush_apply_of_not_mem c hx, neckPush_apply_of_not_mem c hx,
      neckPush_apply_of_not_mem c hx⟩
  -- the integrand is `β ⟪A, A⟫ ≥ 0`
  set F : M → ℝ := fun x => tupleInnerAt g x A φ
  have hF0 : ∀ x, 0 ≤ F x := fun x => by
    by_cases hx : x ∈ c.target
    · change 0 ≤ tupleInnerAt g x A φ
      rw [tupleInnerAt_eq_mul_self_of_smul (hφx x hx), hβapp]
      exact mul_nonneg bump.nonneg (tupleInnerAt_self_nonneg x A)
    · change 0 ≤ tupleInnerAt g x A φ
      rw [tupleInnerAt_eq_mul_self_of_smul (hφout x hx), zero_mul]
  -- the test vanishes near `∂K`
  have hφ0 : TupleVanishesOn (collarPullT c χ hχ φ) {q | -(-(p.2 + r)) < q.2} := by
    intro q hq
    simp only [neg_neg, mem_ofPred_eq] at hq
    have hcomp : ∀ {k : ℕ} (α : DifferentialForm 𝓘(ℝ, EM) M k),
        α (c q) = 0 → collarPull c χ hχ α q = 0 := fun α hα => by
      by_cases hqS : q ∈ c.source
      · rw [collarPull_apply_of_mem c χ hχ α hqS, hα]
        ext v
        simp
      · have h0 : χ q = 0 := by
          by_contra hne
          exact hqS (hχ (subset_tsupport _ hne))
        exact collarPull_apply_of_eq_zero c χ hχ α h0
    by_cases hqS : q ∈ c.source
    · have hxq : c q ∈ c.target := c.toPartialEquiv.map_source hqS
      have hsq : c.symm (c q) = q := c.toPartialEquiv.left_inv hqS
      have hβq : β q = 0 := by
        by_contra hne
        have := (hβ0 q hne).2
        linarith
      obtain ⟨e0, e1, e2, e3, e4⟩ := hφx (c q) hxq
      rw [hsq, hβq, zero_smul] at e0 e1 e2 e3 e4
      exact ⟨hcomp _ e0, hcomp _ e1, hcomp _ e2, hcomp _ e3, hcomp _ e4⟩
    · have h0 : χ q = 0 := by
        by_contra hne
        exact hqS (hχ (subset_tsupport _ hne))
      exact ⟨collarPull_apply_of_eq_zero c χ hχ _ h0, collarPull_apply_of_eq_zero c χ hχ _ h0,
        collarPull_apply_of_eq_zero c χ hχ _ h0, collarPull_apply_of_eq_zero c χ hχ _ h0,
        collarPull_apply_of_eq_zero c χ hχ _ h0⟩
  have hI := hint φ hφ (-(p.2 + r)) (by linarith) hφ0
  -- from `∫_K F = 0` and `F ≥ 0` continuous to `F = 0` on the open collar
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have : (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure g
  have hFc : Continuous F := continuous_tupleInnerAt_of_smooth A φ
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hF0)
    (hFc.continuousOn.integrableOn_compact hK)).mp hI
  set N : Set (Y × ℝ) := (univ : Set Y) ×ˢ Ioo (-R) 0
  have hNS : N ⊆ c.source := fun q hq =>
    hWs (hAW ⟨mem_univ _, hq.2.1, hq.2.2.le⟩)
  have hNo : IsOpen (c '' N) :=
    c.toOpenPartialHomeomorph.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo) hNS
  have hNK : c '' N ⊆ K := fun x ⟨q, hq, hqx⟩ => hAK ⟨q, ⟨mem_univ _, hq.2.1, hq.2.2.le⟩, hqx⟩
  have hFN := MeasureTheory.Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hNK hae) hNo
    hFc.continuousOn continuousOn_const
  have hpN : c p ∈ c '' N := ⟨p, ⟨mem_univ _, hp1, hp2⟩, rfl⟩
  have hFp : F (c p) = 0 := hFN hpN
  have hpS : p ∈ c.source := hNS ⟨mem_univ _, hp1, hp2⟩
  have hxp : c p ∈ c.target := c.toPartialEquiv.map_source hpS
  have hsp : c.symm (c p) = p := c.toPartialEquiv.left_inv hpS
  have hbp : 0 < β p := by
    rw [hβapp, bump.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr0).le)]
    exact one_pos
  change tupleInnerAt g (c p) A φ = 0 at hFp
  rw [tupleInnerAt_eq_mul_self_of_smul (hφx (c p) hxp), hsp] at hFp
  exact tupleVanishesOn_of_tupleInnerAt_self_eq_zero
    ((mul_eq_zero.mp hFp).resolve_left hbp.ne')

end ColumnBump

end Collar

namespace Collar

section ColumnStrongPointwise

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

omit [T2Space Y] [CompactSpace Y] [FiniteDimensional ℝ EM] [SigmaCompactSpace M] in
/-- A pushed tuple vanishes at `x` if the tuple vanishes at `c⁻¹ x` (or `x` is off the neck). -/
theorem tupleVanishesOn_neckPushT
    {Φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hΦ : TupleNeckSupportedIn c V Φ) {x : M}
    (hx : x ∈ c.target → TupleVanishesOn Φ {c.symm x}) : TupleVanishesOn (neckPushT c Φ) {x} := by
  have key : ∀ {k : ℕ} {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k},
      NeckSupported c w → (x ∈ c.target → w (c.symm x) = 0) → neckPush c w x = 0 := by
    intro k w hw hx0
    by_cases hxt : x ∈ c.target
    · have e := neckPush_apply_of_mem c hw ⟨x, hxt⟩
      rw [neckPull_apply] at e
      change neckPush c w x = _ at e
      rw [e]
      change (w (c.symm x)).compContinuousLinearMap _ = 0
      rw [hx0 hxt]
      ext v
      rfl
    · exact neckPush_apply_of_not_mem c hxt
  obtain ⟨h0, h1, h2, h3, h4⟩ := hΦ
  have z := fun hxt : x ∈ c.target => hx hxt (c.symm x) rfl
  intro x' hx'
  rw [mem_singleton_iff] at hx'
  subst hx'
  exact ⟨key h0.neckSupported fun hxt => (z hxt).1, key h1.neckSupported fun hxt => (z hxt).2.1,
    key h2.neckSupported fun hxt => (z hxt).2.2.1, key h3.neckSupported fun hxt => (z hxt).2.2.2.1,
    key h4.neckSupported fun hxt => (z hxt).2.2.2.2⟩

omit [FiniteDimensional ℝ EM] [T2Space M] [SigmaCompactSpace M] in
/-- Sums of tuples vanishing on `O` vanish on `O`. -/
theorem tupleVanishesOn_add_M
    {Φ Ψ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4} {O : Set M}
    (hΦ : TupleVanishesOn Φ O) (hΨ : TupleVanishesOn Ψ O) : TupleVanishesOn (Φ + Ψ) O := by
  intro p hp
  obtain ⟨a0, a1, a2, a3, a4⟩ := hΦ p hp
  obtain ⟨b0, b1, b2, b3, b4⟩ := hΨ p hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, DifferentialForm.add_apply, a0, a1, a2, a3, a4, b0, b1,
      b2, b3, b4, add_zero]

omit [T2Space M] [SigmaCompactSpace M] in
/-- The pointwise pairing is additive in the first slot. -/
theorem tupleInnerAt_add_left (x : M)
    (Φ Ψ H : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) :
    tupleInnerAt g x (Φ + Ψ) H = tupleInnerAt g x Φ H + tupleInnerAt g x Ψ H := by
  unfold tupleInnerAt
  simp only [Prod.fst_add, Prod.snd_add, DifferentialForm.add_apply, metricExteriorInnerAt_add_left]
  ring

omit [FiniteDimensional ℝ EM] [T2Space M] [SigmaCompactSpace M] in
/-- Whitney values of three tuples whose sum vanishes at `x`. -/
theorem formVec4_eq_neg_sub_of_vanishes (WM : Whitney.Data EM M) {x : M}
    {P Q S : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4} (hA : TupleVanishesOn (P + Q + S) {x}) :
    formVec4 WM P x = -formVec4 WM Q x - formVec4 WM S x := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := hA x rfl
  simp only [Prod.fst_add, Prod.snd_add, DifferentialForm.add_apply] at a0 a1 a2 a3 a4
  have key : ∀ {k : ℕ} {a b d : TangentSpace 𝓘(ℝ, EM) x [⋀^Fin k]→L[ℝ] ℝ}, a + b + d = 0 →
      WM.ι k x a = -WM.ι k x b - WM.ι k x d := by
    intro k a b d habd
    have e : a = -b - d := by
      calc a = (a + b + d) - b - d := by abel
        _ = -b - d := by rw [habd]; abel
    rw [e]
    exact (map_sub (WM.ι k x) (-b) d).trans (congrArg (· - WM.ι k x d) (map_neg (WM.ι k x) b))
  unfold formVec4
  rw [key a0, key a1, key a2, key a3, key a4]
  rfl

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The strong heat equation on `K` from the weak one.** Let `Φ_t, Φ_T, Φ_C` be `Ω⁺` collar tuples
supported in the window `[-R/2, ε]`. If for every `Ω⁺` test `φ` whose cut-off pullback vanishes on
some `{s > -δ}`, `∫_K ⟪push Φ_T, φ⟫ = −∫_K ⟪D²(push Φ_t), φ⟫ − ∫_K ⟪push Φ_C, φ⟫`, then pointwise on `K`:
`ι(push Φ_T) = −ι(D² push Φ_t) − ι(push Φ_C)`. -/
theorem formVec4_strong_of_weak (WM : Whitney.Data EM M) (hc : IsometricNeckOn c h oY g o V)
    (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V) (hWs : (W : Set (Y × ℝ)) ⊆ c.source)
    {R ε : ℝ} (hR : 0 < R) (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {K : Set M} (hK : IsCompact K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    (Φt ΦT ΦC : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4)
    (hΦt0 : TupleVanishesOn Φt {p | p.2 < -R / 2 ∨ ε < p.2})
    (hΦT0 : TupleVanishesOn ΦT {p | p.2 < -R / 2 ∨ ε < p.2})
    (hΦC0 : TupleVanishesOn ΦC {p | p.2 < -R / 2 ∨ ε < p.2})
    (hΦtp : Φt ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus)
    (hΦTp : ΦT ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus)
    (hΦCp : ΦC ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus)
    (hweak : ∀ φ ∈ (signatureComplex4 g o).plus, ∀ δ : ℝ, 0 < δ →
      TupleVanishesOn (collarPullT c χ hχ φ) {p | -δ < p.2} →
      ∫ x in K, tupleInnerAt g x (neckPushT c ΦT) φ
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g =
        -(∫ x in K, tupleInnerAt g x ((signatureComplex4 g o).dirac
            ((signatureComplex4 g o).dirac (neckPushT c Φt))) φ
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) -
          ∫ x in K, tupleInnerAt g x (neckPushT c ΦC) φ
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g)
    {x : M} (hx : x ∈ K) :
    formVec4 WM (neckPushT c ΦT) x =
      -formVec4 WM ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
          (neckPushT c Φt))) x - formVec4 WM (neckPushT c ΦC) x := by
  have hst := tupleNeckSupportedIn_of_vanishes (c := c) (V := V) hwS hwV hΦt0
  have hsT := tupleNeckSupportedIn_of_vanishes (c := c) (V := V) hwS hwV hΦT0
  have hsC := tupleNeckSupportedIn_of_vanishes (c := c) (V := V) hwS hwV hΦC0
  set D := (signatureComplex4 g o).dirac
  set A := neckPushT c ΦT + D (D (neckPushT c Φt)) + neckPushT c ΦC with hAdef
  have hAp : A ∈ (signatureComplex4 g o).plus :=
    add_mem (add_mem (neckPushT_mem_plus hc hsT hΦTp)
      ((signatureComplex4 g o).dirac_mem_plus
        ((signatureComplex4 g o).dirac_mem_minus (neckPushT_mem_plus hc hst hΦtp))))
      (neckPushT_mem_plus hc hsC hΦCp)
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hint : ∀ Φ ψ' : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4, IntegrableOn (fun x => tupleInnerAt g x Φ ψ') K
        (riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g) := fun Φ ψ' =>
    (continuous_tupleInnerAt_of_smooth Φ ψ').continuousOn.integrableOn_compact hK
  have hzero : ∀ φ ∈ (signatureComplex4 g o).plus, ∀ δ : ℝ, 0 < δ →
      TupleVanishesOn (collarPullT c χ hχ φ) {p | -δ < p.2} →
      ∫ x in K, tupleInnerAt g x A φ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g = 0 :=
    fun φ hφ δ hδ hφ0 => by
      have e := hweak φ hφ δ hδ hφ0
      have hsplit : (fun x => tupleInnerAt g x A φ) = fun x =>
          tupleInnerAt g x (neckPushT c ΦT) φ + tupleInnerAt g x (D (D (neckPushT c Φt))) φ +
            tupleInnerAt g x (neckPushT c ΦC) φ := funext fun x => by
        rw [hAdef, tupleInnerAt_add_left, tupleInnerAt_add_left]
      rw [hsplit, integral_add (f := fun x => tupleInnerAt g x (neckPushT c ΦT) φ +
          tupleInnerAt g x (D (D (neckPushT c Φt))) φ)
          (g := fun x => tupleInnerAt g x (neckPushT c ΦC) φ) ((hint _ _).add (hint _ _)) (hint _ _),
        integral_add (hint _ _) (hint _ _), e]
      ring
  -- `A` vanishes on the open collar `c(Y × (-R, 0))`
  have hband : ∀ p : Y × ℝ, -R < p.2 → p.2 < 0 → TupleVanishesOn A {c p} := fun p hp1 hp2 =>
    tupleVanishesOn_of_setIntegral_bump hc W hWV hWs hAW hK hAK hAp hzero hp1 hp2
  have hcont : Continuous fun z => tupleInnerAt g z A A := continuous_tupleInnerAt_of_smooth A A
  have hAx : TupleVanishesOn A {x} := by
    by_cases hin : x ∈ c.target ∧ -R / 2 ≤ (c.symm x).2 ∧ (c.symm x).2 ≤ ε
    · obtain ⟨hxt, hs1, hs2⟩ := hin
      have hpS : c.symm x ∈ c.source := c.toPartialEquiv.map_target hxt
      have hcx : c (c.symm x) = x := c.toPartialEquiv.right_inv hxt
      have hs0 : (c.symm x).2 ≤ 0 := hKs _ hpS (by rw [hcx]; exact hx) hs1 hs2
      rcases hs0.lt_or_eq with hlt | heq
      · have := hband (c.symm x) (by linarith) hlt
        rwa [hcx] at this
      · -- the boundary point: a limit of band points
        set y := (c.symm x).1
        have hpx : c.symm x = (y, 0) := Prod.ext rfl heq
        have hpS' : (y, (0 : ℝ)) ∈ c.source := hpx ▸ hpS
        apply tupleVanishesOn_of_tupleInnerAt_self_eq_zero
        have hγ : ContinuousAt (fun s : ℝ => c (y, s)) 0 :=
          (c.toOpenPartialHomeomorph.continuousOn.continuousAt (c.open_source.mem_nhds hpS')).comp
            (Continuous.prodMk_right y).continuousAt
        have hlim : Filter.Tendsto (fun s : ℝ => tupleInnerAt g (c (y, s)) A A) (𝓝[<] 0)
            (𝓝 (tupleInnerAt g (c (y, 0)) A A)) :=
          ((hcont.continuousAt.comp hγ).tendsto).mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ s in 𝓝[<] (0 : ℝ), tupleInnerAt g (c (y, s)) A A = 0 := by
          filter_upwards [Ioo_mem_nhdsLT (show -R < (0 : ℝ) by linarith)] with s hs
          have hv := hband (y, s) hs.1 hs.2 (c (y, s)) rfl
          unfold tupleInnerAt
          rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
          simp only [metricExteriorInnerAt_zero_left, add_zero]
        have h0 := tendsto_nhds_unique hlim
          (tendsto_const_nhds.congr' (hev.mono fun s hs => hs.symm))
        rw [← hcx, hpx]
        exact h0
    · -- off the closed image of the window, everything vanishes near `x`
      set win : Set (Y × ℝ) := (univ : Set Y) ×ˢ Icc (-R / 2) ε
      have hwc : IsCompact (c '' win) :=
        (isCompact_univ.prod isCompact_Icc).image_of_continuousOn (c.toOpenPartialHomeomorph.continuousOn.mono hwS)
      have hO : IsOpen (c '' win)ᶜ := hwc.isClosed.isOpen_compl
      have hoff : ∀ z ∈ (c '' win)ᶜ, z ∈ c.target → ∀ {Φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ))
          (Y × ℝ) 0 × DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
          DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
          DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
          DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4},
          TupleVanishesOn Φ {p | p.2 < -R / 2 ∨ ε < p.2} → TupleVanishesOn Φ {c.symm z} :=
        fun z hz hzt Φ hΦ q hq => by
          rw [mem_singleton_iff] at hq
          subst hq
          refine hΦ _ ?_
          by_contra hne
          simp only [mem_ofPred_eq, not_or, not_lt] at hne
          exact hz ⟨c.symm z, ⟨mem_univ _, hne.1, hne.2⟩, c.toPartialEquiv.right_inv hzt⟩
      have hvan : ∀ {Φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
          DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
          DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
          DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
          DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4},
          TupleNeckSupportedIn c V Φ → TupleVanishesOn Φ {p | p.2 < -R / 2 ∨ ε < p.2} →
          TupleVanishesOn (neckPushT c Φ) (c '' win)ᶜ := fun hs h0 z hz =>
        tupleVanishesOn_neckPushT hs (fun hzt => hoff z hz hzt h0) z rfl
      have hxO : x ∈ (c '' win)ᶜ := by
        rintro ⟨p, hp, rfl⟩
        have hl : c.symm (c p) = p := c.toPartialEquiv.left_inv (hwS hp)
        exact hin ⟨c.toPartialEquiv.map_source (hwS hp), by rw [hl]; exact hp.2.1,
          by rw [hl]; exact hp.2.2⟩
      have hD := ((hvan hst hΦt0).dirac g o hO).dirac g o hO
      exact fun z hz => (tupleVanishesOn_add_M (tupleVanishesOn_add_M (hvan hsT hΦT0) hD)
        (hvan hsC hΦC0)) z (by rw [mem_singleton_iff.mp hz]; exact hxO)
  exact formVec4_eq_neg_sub_of_vanishes WM hAx

end ColumnStrongPointwise

end Collar

end IndexTheory

import IndexTheory.Geometry.DiracPointwiseGreen
import IndexTheory.Geometry.CollarNeckPush

/-!
# The collar boundary pairing in slices

The boundary pairing of Green's formula expressed through slices and normal slices, its
antisymmetry between the positive and negative parts, and the boundary term for the square of the
signature operator on the positive part.
-/
noncomputable section
open Set Manifold DifferentialGeometry TopologicalSpace MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace IndexTheory

/-! #### Signature operator is local -/

section DiracLocal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- A form tuple vanishing on an open set `O`: every component vanishes on `O`. -/
def TupleVanishesOn
    (φ : DifferentialForm I M 0 × DifferentialForm I M 1 × DifferentialForm I M 2 ×
      DifferentialForm I M 3 × DifferentialForm I M 4) (O : Set M) : Prop :=
  ∀ z ∈ O, φ.1 z = 0 ∧ φ.2.1 z = 0 ∧ φ.2.2.1 z = 0 ∧ φ.2.2.2.1 z = 0 ∧ φ.2.2.2.2 z = 0

/-- **Locality of `D = d + δ`**: if a tuple vanishes on an open set, so does its image. -/
theorem TupleVanishesOn.dirac
    {φ : DifferentialForm I M 0 × DifferentialForm I M 1 × DifferentialForm I M 2 ×
      DifferentialForm I M 3 × DifferentialForm I M 4} {O : Set M} (hO : IsOpen O)
    (hφ : TupleVanishesOn φ O) : TupleVanishesOn ((signatureComplex4 g o).dirac φ) O := by
  have dz : ∀ {k : ℕ} {w : DifferentialForm I M k}, (∀ z ∈ O, w z = 0) →
      ∀ z ∈ O, DifferentialForm.exteriorDerivative w z = 0 :=
    fun hw z hz => exteriorDerivative_apply_eq_zero_of_isOpen hO hw hz
  have h0 : ∀ z ∈ O, φ.1 z = 0 := fun z hz => (hφ z hz).1
  have h1 : ∀ z ∈ O, φ.2.1 z = 0 := fun z hz => (hφ z hz).2.1
  have h2 : ∀ z ∈ O, φ.2.2.1 z = 0 := fun z hz => (hφ z hz).2.2.1
  have h3 : ∀ z ∈ O, φ.2.2.2.1 z = 0 := fun z hz => (hφ z hz).2.2.2.1
  have h4 : ∀ z ∈ O, φ.2.2.2.2 z = 0 := fun z hz => (hφ z hz).2.2.2.2
  have c1 : ∀ z ∈ O, metricCodifferentialOneForm g o φ.2.1 z = 0 := fun z hz => by
    rw [metricCodifferentialOneForm_apply, DifferentialForm.neg_apply,
      metricHodgeStarFourForm_apply_eq_zero g o (dz (fun z hz =>
        metricHodgeStarOneForm_apply_eq_zero g o (h1 z hz)) z hz), smul_zero]
  have c2 : ∀ z ∈ O, metricCodifferentialTwoForm g o φ.2.2.1 z = 0 := fun z hz => by
    rw [metricCodifferentialTwoForm_apply, DifferentialForm.neg_apply,
      metricHodgeStarThreeForm_apply_eq_zero g o (dz (fun z hz =>
        metricHodgeStarTwoForm_apply_eq_zero g o (h2 z hz)) z hz), smul_zero]
  have c3 : ∀ z ∈ O, metricCodifferentialThreeForm g o φ.2.2.2.1 z = 0 := fun z hz => by
    rw [metricCodifferentialThreeForm_apply, DifferentialForm.neg_apply,
      metricHodgeStarTwoForm_apply_eq_zero g o (dz (fun z hz =>
        metricHodgeStarThreeForm_apply_eq_zero g o (h3 z hz)) z hz), smul_zero]
  have c4 : ∀ z ∈ O, metricCodifferentialFourForm g o φ.2.2.2.2 z = 0 := fun z hz => by
    rw [metricCodifferentialFourForm_apply, DifferentialForm.neg_apply,
      metricHodgeStarOneForm_apply_eq_zero g o (dz (fun z hz =>
        metricHodgeStarFourForm_apply_eq_zero g o (h4 z hz)) z hz), smul_zero]
  intro z hz
  simp only [signatureComplex4_dirac_apply, DifferentialForm.add_apply]
  exact ⟨c1 z hz, by rw [dz h0 z hz, c2 z hz, add_zero], by rw [dz h1 z hz, c3 z hz, add_zero],
    by rw [dz h2 z hz, c4 z hz, add_zero], dz h3 z hz⟩

end DiracLocal

namespace Collar

section HalfBoundary

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

/-- `∫_Y a ∧ ⋆b = ⟨a, b⟩_{L²}`, functions. -/
theorem integralTopForm_wedge_star3_zero (a b : DifferentialForm (𝓡 3) Y 0) :
    integralTopForm h oY (DifferentialForm.wedge (k := 0) (l := 3) a (metricHodgeStar3Zero h oY b)) =
      metricFormL2Inner h a b := by
  unfold integralTopForm metricFormL2Inner
  congr 1
  funext y
  exact topFormDensity_eq_of_eq_smul h oY _ y _ (wedge_metricHodgeStar3Zero_apply h oY a b y)

/-- `∫_Y a ∧ ⋆b = ⟨a, b⟩_{L²}`, one-forms. -/
theorem integralTopForm_wedge_star3_one (a b : DifferentialForm (𝓡 3) Y 1) :
    integralTopForm h oY (DifferentialForm.wedge (k := 1) (l := 2) a (metricHodgeStar3One h oY b)) =
      metricFormL2Inner h a b := by
  unfold integralTopForm metricFormL2Inner
  congr 1
  funext y
  exact topFormDensity_eq_of_eq_smul h oY _ y _ (wedge_metricHodgeStar3One_apply h oY a b y)

/-- `∫_Y a ∧ ⋆b = ⟨a, b⟩_{L²}`, two-forms. -/
theorem integralTopForm_wedge_star3_two (a b : DifferentialForm (𝓡 3) Y 2) :
    integralTopForm h oY (DifferentialForm.wedge (k := 2) (l := 1) a (metricHodgeStar3Two h oY b)) =
      metricFormL2Inner h a b := by
  unfold integralTopForm metricFormL2Inner
  congr 1
  funext y
  exact topFormDensity_eq_of_eq_smul h oY _ y _ (wedge_metricHodgeStar3Two_apply h oY a b y)

/-- `∫_Y ⋆c ∧ a = ⟨a, c⟩_{L²}`, three-forms. -/
theorem integralTopForm_star3_wedge_three (a c : DifferentialForm (𝓡 3) Y 3) :
    integralTopForm h oY (DifferentialForm.wedge (k := 0) (l := 3) (metricHodgeStar3Three h oY c) a) =
      metricFormL2Inner h a c := by
  conv_lhs => rw [← metricHodgeStar3Zero_three h oY a]
  rw [integralTopForm_wedge_star3_zero]
  unfold metricFormL2Inner
  congr 1
  funext y
  rw [metricExteriorInnerAt_metricHodgeStar3Three, metricExteriorInnerAt_symm]

/-- **The boundary pairing of the half cylinder in slices**:
`∫_Y (Σₖ αₖ ∧ ⋆βₖ₊₁)|_t = Σₖ ⟨αₖ|_t, (ι_{∂t} βₖ₊₁)|_t⟩_{L²(Y)}`. -/
theorem integralTopForm_slice_diracBoundaryHalf
    (α β : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) (t : ℝ) :
    integralTopForm h oY
        (slice t (diracBoundaryHalf (productMetric h) (timeFirstOrientation h oY) α β)) =
      metricFormL2Inner h (slice t α.1) (slice t (normal β.2.1)) +
        metricFormL2Inner h (slice t α.2.1) (slice t (normal β.2.2.1)) +
        metricFormL2Inner h (slice t α.2.2.1) (slice t (normal β.2.2.2.1)) +
        metricFormL2Inner h (slice t α.2.2.2.1) (slice t (normal β.2.2.2.2)) := by
  unfold diracBoundaryHalf
  rw [slice_add, slice_add, slice_add, integralTopForm_add_of_compactSpace,
    integralTopForm_add_of_compactSpace, integralTopForm_add_of_compactSpace]
  erw [slice_wedge, slice_wedge, slice_wedge, slice_wedge]
  rw [slice_hodgeStarOneForm_product, slice_hodgeStarTwoForm_product,
    slice_hodgeStarThreeForm_product, slice_hodgeStarFourForm_product,
    integralTopForm_wedge_star3_zero, integralTopForm_wedge_star3_one,
    integralTopForm_wedge_star3_two, integralTopForm_star3_wedge_three]

/-- The full boundary pairing `∫_Y ω(α, β)|_t` in slices. -/
theorem integralTopForm_slice_diracBoundaryForm
    (α β : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) (t : ℝ) :
    integralTopForm h oY
        (slice t (diracBoundaryForm (productMetric h) (timeFirstOrientation h oY) α β)) =
      (metricFormL2Inner h (slice t α.1) (slice t (normal β.2.1)) +
        metricFormL2Inner h (slice t α.2.1) (slice t (normal β.2.2.1)) +
        metricFormL2Inner h (slice t α.2.2.1) (slice t (normal β.2.2.2.1)) +
        metricFormL2Inner h (slice t α.2.2.2.1) (slice t (normal β.2.2.2.2))) -
      (metricFormL2Inner h (slice t β.1) (slice t (normal α.2.1)) +
        metricFormL2Inner h (slice t β.2.1) (slice t (normal α.2.2.1)) +
        metricFormL2Inner h (slice t β.2.2.1) (slice t (normal α.2.2.2.1)) +
        metricFormL2Inner h (slice t β.2.2.2.1) (slice t (normal α.2.2.2.2))) := by
  unfold diracBoundaryForm
  rw [sub_eq_add_neg, slice_add, slice_neg, integralTopForm_add_of_compactSpace,
    integralTopForm_neg, integralTopForm_slice_diracBoundaryHalf,
    integralTopForm_slice_diracBoundaryHalf, ← sub_eq_add_neg]

end HalfBoundary

end Collar

namespace Collar

section HalfBoundaryPlus

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

theorem metricFormL2Inner_star3Zero (u : DifferentialForm (𝓡 3) Y 0)
    (v : DifferentialForm (𝓡 3) Y 3) :
    metricFormL2Inner h (metricHodgeStar3Zero h oY u) v =
      metricFormL2Inner h u (metricHodgeStar3Three h oY v) := by
  conv_lhs => rw [← metricHodgeStar3Zero_three h oY v]
  unfold metricFormL2Inner
  simp only [metricExteriorInnerAt_metricHodgeStar3Zero]

theorem metricFormL2Inner_star3One (u : DifferentialForm (𝓡 3) Y 1)
    (v : DifferentialForm (𝓡 3) Y 2) :
    metricFormL2Inner h (metricHodgeStar3One h oY u) v =
      metricFormL2Inner h u (metricHodgeStar3Two h oY v) := by
  conv_lhs => rw [← metricHodgeStar3One_two h oY v]
  unfold metricFormL2Inner
  simp only [metricExteriorInnerAt_metricHodgeStar3One]

theorem metricFormL2Inner_star3Two (u : DifferentialForm (𝓡 3) Y 2)
    (v : DifferentialForm (𝓡 3) Y 1) :
    metricFormL2Inner h (metricHodgeStar3Two h oY u) v =
      metricFormL2Inner h u (metricHodgeStar3One h oY v) := by
  conv_lhs => rw [← metricHodgeStar3Two_one h oY v]
  unfold metricFormL2Inner
  simp only [metricExteriorInnerAt_metricHodgeStar3Two]

theorem metricFormL2Inner_star3Three (u : DifferentialForm (𝓡 3) Y 3)
    (v : DifferentialForm (𝓡 3) Y 0) :
    metricFormL2Inner h (metricHodgeStar3Three h oY u) v =
      metricFormL2Inner h u (metricHodgeStar3Zero h oY v) := by
  conv_lhs => rw [← metricHodgeStar3Three_zero h oY v]
  unfold metricFormL2Inner
  simp only [metricExteriorInnerAt_metricHodgeStar3Three]

/-- The slice pairing `P(α, β)_t = Σₖ ⟨αₖ|_t, (ι_{∂t} βₖ₊₁)|_t⟩_{L²(Y)}`. -/
def slicePairing
    (α β : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) (t : ℝ) : ℝ :=
  metricFormL2Inner h (slice t α.1) (slice t (normal β.2.1)) +
    metricFormL2Inner h (slice t α.2.1) (slice t (normal β.2.2.1)) +
    metricFormL2Inner h (slice t α.2.2.1) (slice t (normal β.2.2.2.1)) +
    metricFormL2Inner h (slice t α.2.2.2.1) (slice t (normal β.2.2.2.2))

private theorem hb_neg_left {k : ℕ} (u v : DifferentialForm (𝓡 3) Y k) :
    metricFormL2Inner h (-u) v = -metricFormL2Inner h u v := by
  rw [← neg_one_smul ℝ u, metricFormL2Inner_smul_left, neg_one_mul]

/-- **Antisymmetry of the slice pairing between `Ω⁺` and `Ω⁻`**:
`P(ψ, φ)_t = -P(φ, ψ)_t` for `φ ∈ Ω⁺`, `ψ ∈ Ω⁻` on the product collar. -/
theorem slicePairing_minus_plus
    {φ ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hφ : φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus)
    (hψ : ψ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus) (t : ℝ) :
    slicePairing h ψ φ t = -slicePairing h φ ψ t := by
  obtain ⟨a, b, c, e, f⟩ := φ
  obtain ⟨A, B, C, E, F⟩ := ψ
  obtain ⟨pA, pB, pC, pD, -⟩ := (mem_signatureComplex4_plus _ _ a b c e f).mp hφ
  obtain ⟨mA, mB, mC, mD, -⟩ := (mem_signatureComplex4_minus _ _ A B C E F).mp hψ
  -- `Ω⁺`: slices of `φ` from its normal slices
  have pa : slice t a = -metricHodgeStar3Three h oY (slice t (normal f)) := by
    rw [← pA, slice_neg, slice_hodgeStarFourForm_product]
  have pb : slice t b = metricHodgeStar3Two h oY (slice t (normal e)) := by
    rw [← pB, slice_hodgeStarThreeForm_product]
  have pc : slice t c = metricHodgeStar3One h oY (slice t (normal c)) := by
    conv_lhs => rw [← pC]
    rw [slice_hodgeStarTwoForm_product]
  have pe : slice t e = -metricHodgeStar3Zero h oY (slice t (normal b)) := by
    rw [← pD, slice_neg, slice_hodgeStarOneForm_product]
  -- `Ω⁻`: slices of `ψ` from its normal slices
  have mA' : A = metricHodgeStarFourForm (productMetric h) (timeFirstOrientation h oY) F :=
    (neg_inj.mp mA).symm
  have mB' : B = -metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h oY) E := by
    rw [mB, neg_neg]
  have mC' : C = -metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h oY) C := by
    rw [mC, neg_neg]
  have mE' : E = metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h oY) B :=
    (neg_inj.mp mD).symm
  have ma : slice t A = metricHodgeStar3Three h oY (slice t (normal F)) := by
    rw [mA', slice_hodgeStarFourForm_product]
  have mb : slice t B = -metricHodgeStar3Two h oY (slice t (normal E)) := by
    rw [mB', slice_neg, slice_hodgeStarThreeForm_product]
  have mc : slice t C = -metricHodgeStar3One h oY (slice t (normal C)) := by
    conv_lhs => rw [mC']
    rw [slice_neg, slice_hodgeStarTwoForm_product]
  have me : slice t E = metricHodgeStar3Zero h oY (slice t (normal B)) := by
    rw [mE', slice_hodgeStarOneForm_product]
  unfold slicePairing
  dsimp only
  rw [ma, mb, mc, me, pa, pb, pc, pe, hb_neg_left, hb_neg_left, hb_neg_left, hb_neg_left]
  have e1 : metricFormL2Inner h (metricHodgeStar3Zero h oY (slice t (normal b))) (slice t (normal F)) =
      metricFormL2Inner h (metricHodgeStar3Three h oY (slice t (normal F))) (slice t (normal b)) := by
    rw [metricFormL2Inner_star3Zero, metricFormL2Inner_symm]
  have e2 : metricFormL2Inner h (metricHodgeStar3Zero h oY (slice t (normal B))) (slice t (normal f)) =
      metricFormL2Inner h (metricHodgeStar3Three h oY (slice t (normal f))) (slice t (normal B)) := by
    rw [metricFormL2Inner_star3Zero, metricFormL2Inner_symm]
  have e3 : metricFormL2Inner h (metricHodgeStar3One h oY (slice t (normal c))) (slice t (normal E)) =
      metricFormL2Inner h (metricHodgeStar3Two h oY (slice t (normal E))) (slice t (normal c)) := by
    rw [metricFormL2Inner_star3One, metricFormL2Inner_symm]
  have e4 : metricFormL2Inner h (metricHodgeStar3One h oY (slice t (normal C))) (slice t (normal e)) =
      metricFormL2Inner h (metricHodgeStar3Two h oY (slice t (normal e))) (slice t (normal C)) := by
    rw [metricFormL2Inner_star3One, metricFormL2Inner_symm]
  linarith

/-- **The `D²` boundary term between elements of `Ω⁺`**:
`∫_Y (ω(Dφ, G) + ω(φ, DG))|_t = 2 P(φ, DG)_t - 2 P(G, Dφ)_t`. -/
theorem integralTopForm_slice_boundary_plus
    {φ G : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hφ : φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus)
    (hG : G ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus) (t : ℝ) :
    integralTopForm h oY (slice t
        (diracBoundaryForm (productMetric h) (timeFirstOrientation h oY)
          ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ) G +
        diracBoundaryForm (productMetric h) (timeFirstOrientation h oY) φ
          ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac G))) =
      2 * slicePairing h φ
          ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac G) t -
        2 * slicePairing h G
          ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ) t := by
  set C := signatureComplex4 (productMetric h) (timeFirstOrientation h oY)
  rw [slice_add, integralTopForm_add_of_compactSpace, integralTopForm_slice_diracBoundaryForm,
    integralTopForm_slice_diracBoundaryForm]
  have a1 := slicePairing_minus_plus h oY hG (C.dirac_mem_minus hφ) t
  have a2 := slicePairing_minus_plus h oY hφ (C.dirac_mem_minus hG) t
  unfold slicePairing at a1 a2 ⊢
  linarith

end HalfBoundaryPlus

end Collar

end IndexTheory

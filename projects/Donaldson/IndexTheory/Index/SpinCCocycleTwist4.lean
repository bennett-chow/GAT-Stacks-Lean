import IndexTheory.Index.SpinCBundleCore4

/-!
# Twisting a genuine spin-c cocycle by a smooth circle cocycle

Both cocycles use exactly the same open cover. The circle transitions give an
actual complex line bundle core. Their image in the actual central circle of
`CliffordSpinC4` twists the supplied spin-c cocycle. The tangent action is
unchanged, both chiral actions acquire weight one, and the determinant action
acquires weight two. This constructs gluing data and its bundles; it asserts
neither line-bundle classification nor a global tensor-product isomorphism.
-/

namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- The original circle embedding is central in the actual quotient group. -/
theorem spinCCentralCircle_mul_comm (z : Circle) (g : CliffordSpinC4) :
    spinCCentralCircle z * g = g * spinCCentralCircle z := by
  induction g using Quotient.inductionOn' with
  | h p =>
    change (QuotientGroup.mk' spinCDiagonal) (1, z) *
        (QuotientGroup.mk' spinCDiagonal) p =
      (QuotientGroup.mk' spinCDiagonal) p *
        (QuotientGroup.mk' spinCDiagonal) (1, z)
    rw [← map_mul, ← map_mul]
    congr 1
    apply Prod.ext
    · simp
    · exact mul_comm _ _

/-- The canonical full matrix has central weight one. -/
theorem spinCCentralCircle_mul_matrix (z : Circle) (g : CliffordSpinC4) :
    (spinCMatrixRepresentation (spinCCentralCircle z * g) : SpinMatrix) =
      (z : ℂ) • (spinCMatrixRepresentation g : SpinMatrix) := by
  rw [map_mul]
  change (spinCMatrixRepresentation (spinCCentralCircle z) : SpinMatrix) *
    (spinCMatrixRepresentation g : SpinMatrix) = _
  rw [spinCCentralCircle_matrix, smul_mul_assoc, one_mul]

/-- Weight one on the actual full spinor space. -/
theorem spinCCentralCircle_mul_fiber (z : Circle) (g : CliffordSpinC4) (ψ : SpinorFiber) :
    spinCFiberRepresentation (spinCCentralCircle z * g) ψ =
      (z : ℂ) • spinCFiberRepresentation g ψ := by
  rw [map_mul]
  exact spinCCentralCircle_fiber z (spinCFiberRepresentation g ψ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}

namespace SpinCCocycle4
variable (C : SpinCCocycle4 I M ι)

/-- Smooth circle-valued line gluing data on the exact cover of `C`, with the
same `i → j → k` coordinate convention. Smoothness concerns the actual complex
values on overlaps; no choice of logarithms is supplied or required. -/
structure CircleCocycleOn where
  transition : ι → ι → M → Circle
  transition_self : ∀ i, ∀ x ∈ C.baseSet i, transition i i x = 1
  transition_comp : ∀ i j k, ∀ x ∈ C.baseSet i ∩ C.baseSet j ∩ C.baseSet k,
    transition j k x * transition i j x = transition i k x
  contMDiffOn_scalar : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℂ) ∞
    (fun x => (transition i j x : ℂ)) (C.baseSet i ∩ C.baseSet j)

variable (L : C.CircleCocycleOn)

set_option backward.isDefEq.respectTransparency false in
/-- Central twisting of actual spin-c gluing data on its original open cover. -/
def twist : SpinCCocycle4 I M ι where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  transition i j x := spinCCentralCircle (L.transition i j x) * C.transition i j x
  transition_self i x hx := by
    rw [L.transition_self i x hx, C.transition_self i x hx, map_one, one_mul]
  transition_comp i j k x hx := by
    calc
      _ = (spinCCentralCircle (L.transition j k x) *
          spinCCentralCircle (L.transition i j x)) *
          (C.transition j k x * C.transition i j x) := by
        simp only [mul_assoc]
        rw [← mul_assoc (C.transition j k x), ← spinCCentralCircle_mul_comm,
          mul_assoc]
      _ = _ := by rw [← map_mul, L.transition_comp i j k x hx,
        C.transition_comp i j k x hx]
  contMDiffOn_matrix i j := by
    have h : ContDiff ℝ ∞ (fun p : ℂ × SpinMatrix => p.1 • p.2) :=
      contDiff_fst.smul contDiff_snd
    simpa only [Function.comp_def, spinCCentralCircle_mul_matrix] using
      h.contMDiff.comp_contMDiffOn
        ((L.contMDiffOn_scalar i j).prodMk_space (C.contMDiffOn_matrix i j))

@[simp] theorem twist_baseSet : (C.twist L).baseSet = C.baseSet := rfl
@[simp] theorem twist_indexAt : (C.twist L).indexAt = C.indexAt := rfl

@[simp] theorem twist_transition (i j : ι) (x : M) :
    (C.twist L).transition i j x =
      spinCCentralCircle (L.transition i j x) * C.transition i j x := rfl

/-- The actual smooth canonical matrix of the twisted cocycle. -/
theorem twist_matrix (i j : ι) (x : M) :
    (spinCMatrixRepresentation ((C.twist L).transition i j x) : SpinMatrix) =
      (L.transition i j x : ℂ) • (spinCMatrixRepresentation (C.transition i j x) : SpinMatrix) :=
  spinCCentralCircle_mul_matrix _ _

/-- The orthogonal tangent transitions are exactly preserved. -/
theorem twist_tangent (i j : ι) (x : M) :
    spinCTangentIsometry ((C.twist L).transition i j x) =
      spinCTangentIsometry (C.transition i j x) := by
  simp only [twist_transition, map_mul, spinCCentralCircle_tangent, one_mul]

/-- The determinant character is multiplied by the square of the supplied
circle transition, with no sign or inverse change in the cover convention. -/
theorem twist_determinant (i j : ι) (x : M) :
    spinCDeterminant ((C.twist L).transition i j x) =
      L.transition i j x ^ 2 * spinCDeterminant (C.transition i j x) := by
  simp only [twist_transition, map_mul, spinCCentralCircle_determinant]

/-- Twisting preserves exactly the existing coframe compatibility condition. -/
theorem twist_matchesCoframes_iff
    {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
    (q : ι → ∀ x : M, T x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    (C.twist L).MatchesCoframes q ↔ C.MatchesCoframes q := by
  simp only [MatchesCoframes, twist_baseSet, twist_tangent]

/-- The actual positive-spinor operator transition acquires weight one. -/
theorem twist_positiveCore_coordChange (i j : ι) (x : M) :
    (C.twist L).positiveCore.coordChange i j x =
      (L.transition i j x : ℂ) • C.positiveCore.coordChange i j x := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  exact spinCCentralCircle_mul_fiber _ _ _

/-- The actual negative-spinor operator transition also acquires weight one. -/
theorem twist_negativeCore_coordChange (i j : ι) (x : M) :
    (C.twist L).negativeCore.coordChange i j x =
      (L.transition i j x : ℂ) • C.negativeCore.coordChange i j x := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  exact spinCCentralCircle_mul_fiber _ _ _

/-- The actual determinant-line operator transition acquires weight two. -/
theorem twist_determinantCore_coordChange (i j : ι) (x : M) :
    (C.twist L).determinantCore.coordChange i j x =
      (L.transition i j x : ℂ) ^ 2 • C.determinantCore.coordChange i j x := by
  change (spinCDeterminant ((C.twist L).transition i j x) : ℂ) •
    ContinuousLinearMap.id ℂ ℂ = _
  rw [twist_determinant, Circle.coe_mul, Circle.coe_pow, mul_smul]
  rfl

namespace CircleCocycleOn

/-- The actual weight-one complex line glued by the supplied circle cocycle. -/
def lineCore : VectorBundleCore ℂ M ℂ ι where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  coordChange i j x := (L.transition i j x : ℂ) • ContinuousLinearMap.id ℂ ℂ
  coordChange_self i x hx v := by
    simp [L.transition_self i x hx]
  continuousOn_coordChange i j :=
    (L.contMDiffOn_scalar i j).continuousOn.smul continuousOn_const
  coordChange_comp i j k x hx v := by
    change (L.transition j k x : ℂ) * ((L.transition i j x : ℂ) * v) =
      (L.transition i k x : ℂ) * v
    rw [← mul_assoc, ← Circle.coe_mul, L.transition_comp i j k x hx]

/-- Restriction to real scalars keeps the exact original line atlas. -/
def lineRealCore : VectorBundleCore ℝ M ℂ ι where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  coordChange i j x := ((L.lineCore C).coordChange i j x).restrictScalars ℝ
  coordChange_self := (L.lineCore C).coordChange_self
  continuousOn_coordChange i j :=
    (ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ).continuous.comp_continuousOn
      ((L.lineCore C).continuousOn_coordChange i j)
  coordChange_comp := (L.lineCore C).coordChange_comp

theorem lineRealCore_sameFiberBundleCore :
    (L.lineRealCore C).toFiberBundleCore = (L.lineCore C).toFiberBundleCore := rfl

instance lineRealVectorBundle : VectorBundle ℝ ℂ (L.lineCore C).Fiber :=
  (L.lineRealCore C).vectorBundle

set_option backward.isDefEq.respectTransparency false in
/-- The supplied line gluing data yield an actual smooth line atlas over the
real base, with no smooth structure on `Circle` needed for this construction. -/
instance lineRealCoreIsContMDiff : (L.lineRealCore C).IsContMDiff I ∞ where
  contMDiffOn_coordChange i j := by
    let S : ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (ContinuousLinearMap.id ℂ ℂ)).restrictScalars ℝ
    have hs : ContDiff ℝ ∞ S := S.contDiff
    have hr : ContDiff ℝ ∞ (ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ) :=
      ContinuousLinearMap.contDiff _
    exact hr.contMDiff.comp_contMDiffOn
      (hs.contMDiff.comp_contMDiffOn (L.contMDiffOn_scalar i j))

instance lineContMDiffVectorBundle : ContMDiffVectorBundle ∞ ℂ (L.lineCore C).Fiber I :=
  (L.lineRealCore C).instContMDiffVectorBundle

/-- Every actual glued fiber is complex one-dimensional. -/
theorem lineFiber_finrank (x : M) : Module.finrank ℂ ((L.lineCore C).Fiber x) = 1 :=
  Module.finrank_self ℂ

end CircleCocycleOn

end SpinCCocycle4
end
end IndexTheory.Index.Spin4

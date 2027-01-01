import IndexTheory.Index.SpinCKernel4
import IndexTheory.Index.SpinCCocycleTwist4
import IndexTheory.Index.SpinCRotor4

/-! Conditional defect and correction algebra for the actual four-dimensional
spin-c quotient group. No existence of overlap lifts or corrections is asserted. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.Spin4.SpinCDefect4

/-- The actual ordered triple defect: first `a`, then `b`, compared with `c`. -/
def defect (a b c : CliffordSpinC4) : CliffordSpinC4 := b * a * c⁻¹

/-- A total Circle scalar; its meaning is asserted only on the tangent kernel. -/
def kernelScalar (g : CliffordSpinC4) : Circle := by
  classical
  exact if h : spinCTangentIsometry g = 1 then
    Classical.choose ((spinCTangentIsometry_eq_one_iff g).mp h)
  else 1

theorem kernelScalar_spec (g : CliffordSpinC4) (h : spinCTangentIsometry g = 1) :
    spinCCentralCircle (kernelScalar g) = g := by
  simp only [kernelScalar, dite_eq_left h]
  exact Classical.choose_spec ((spinCTangentIsometry_eq_one_iff g).mp h)

theorem kernelScalar_unique (g : CliffordSpinC4) (h : spinCTangentIsometry g = 1) :
    ∃! z : Circle, spinCCentralCircle z = g := by
  exact ⟨kernelScalar g, kernelScalar_spec g h,
    fun z hz => spinCCentralCircle_injective (hz.trans (kernelScalar_spec g h).symm)⟩

theorem defect_tangent (a b c : CliffordSpinC4)
    (h : spinCTangentIsometry b * spinCTangentIsometry a = spinCTangentIsometry c) :
    spinCTangentIsometry (defect a b c) = 1 := by
  simp only [defect, map_mul, map_inv, h, mul_inv_cancel]

/-- The unique central Circle defect, when the tangent triple identity holds. -/
def defectScalar (a b c : CliffordSpinC4) : Circle := kernelScalar (defect a b c)

theorem defectScalar_spec (a b c : CliffordSpinC4)
    (h : spinCTangentIsometry b * spinCTangentIsometry a = spinCTangentIsometry c) :
    spinCCentralCircle (defectScalar a b c) = defect a b c :=
  kernelScalar_spec _ (defect_tangent a b c h)

theorem defectScalar_factor (a b c : CliffordSpinC4)
    (h : spinCTangentIsometry b * spinCTangentIsometry a = spinCTangentIsometry c) :
    spinCCentralCircle (defectScalar a b c) * c = b * a := by
  rw [defectScalar_spec a b c h]
  simp [defect, mul_assoc]

/-- The quadruple identity in the repository's transition order. -/
theorem defectScalar_quadruple (a b c d e f : CliffordSpinC4)
    (habc : spinCTangentIsometry b * spinCTangentIsometry a = spinCTangentIsometry c)
    (hbde : spinCTangentIsometry d * spinCTangentIsometry b = spinCTangentIsometry e)
    (haef : spinCTangentIsometry e * spinCTangentIsometry a = spinCTangentIsometry f)
    (hcdf : spinCTangentIsometry d * spinCTangentIsometry c = spinCTangentIsometry f) :
    defectScalar b d e * defectScalar a e f =
      defectScalar a b c * defectScalar c d f := by
  apply spinCCentralCircle_injective
  simp only [map_mul, defectScalar_spec _ _ _ habc, defectScalar_spec _ _ _ hbde,
    defectScalar_spec _ _ _ haef, defectScalar_spec _ _ _ hcdf]
  have hc : defect a b c * d = d * defect a b c := by
    rw [← defectScalar_spec a b c habc]
    exact spinCCentralCircle_mul_comm _ _
  calc
    defect b d e * defect a e f = d * (defect a b c * (c * f⁻¹)) := by
      simp only [defect]
      group
    _ = defect a b c * (d * (c * f⁻¹)) := by rw [← mul_assoc, ← hc, mul_assoc]
    _ = defect a b c * defect c d f := by simp only [defect, mul_assoc]

/-- Explicit supplied corrections cancel an actual central triple defect. -/
theorem corrected_triple (a b c : CliffordSpinC4) (la lb lc : Circle)
    (h : spinCTangentIsometry b * spinCTangentIsometry a = spinCTangentIsometry c)
    (hl : lb * la * defectScalar a b c = lc) :
    (spinCCentralCircle lb * b) * (spinCCentralCircle la * a) =
      spinCCentralCircle lc * c := by
  calc
    _ = (spinCCentralCircle lb * spinCCentralCircle la) * (b * a) := by
      simp only [mul_assoc]
      rw [← mul_assoc b, ← spinCCentralCircle_mul_comm, mul_assoc]
    _ = spinCCentralCircle (lb * la * defectScalar a b c) * c := by
      simp only [map_mul, mul_assoc]
      rw [defectScalar_factor a b c h]
    _ = _ := by rw [hl]


/-- Twisting three genuine transitions by an arbitrary cochain computes their
actual defect, with no cocycle hypothesis on the three circle values. -/
theorem defectScalar_central_cochain (a b c : CliffordSpinC4) (p q r : Circle)
    (h : b * a = c) :
    defectScalar (spinCCentralCircle p * a) (spinCCentralCircle q * b)
      (spinCCentralCircle r * c) = q * p * r⁻¹ := by
  have ht : spinCTangentIsometry (spinCCentralCircle q * b) *
      spinCTangentIsometry (spinCCentralCircle p * a) =
      spinCTangentIsometry (spinCCentralCircle r * c) := by
    simp only [map_mul, spinCCentralCircle_tangent, one_mul]
    rw [← map_mul, h]
  apply spinCCentralCircle_injective
  rw [defectScalar_spec _ _ _ ht]
  unfold defect
  have hp : (spinCCentralCircle q * b) * (spinCCentralCircle p * a) =
      spinCCentralCircle (q * p) * (b * a) := by
    rw [map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc b, ← spinCCentralCircle_mul_comm, mul_assoc]
  rw [hp, h]
  simp only [map_mul, map_inv]
  group

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (ι : Type*)

/-- Supplied whole-overlap lifts of a tangent cocycle. The spin-c triple law is
not assumed; smoothness is that of the canonical actual representation matrix. -/
structure OverlapLifts where
  baseSet : ι → Set M
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  indexAt : M → ι
  mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x)
  transition : ι → ι → M → CliffordSpinC4
  tangent_comp : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k,
    spinCTangentIsometry (transition j k x) * spinCTangentIsometry (transition i j x) =
      spinCTangentIsometry (transition i k x)
  contMDiffOn_matrix : ∀ i j, ContMDiffOn I 𝓘(ℝ, SpinMatrix) ∞
    (fun x => (spinCMatrixRepresentation (transition i j x) : SpinMatrix))
    (baseSet i ∩ baseSet j)

variable {I M ι}
namespace OverlapLifts
variable (L : OverlapLifts I M ι)

/-- Actual central defect function on triple overlaps. -/
def circleDefect (i j k : ι) (x : M) : Circle :=
  defectScalar (L.transition i j x) (L.transition j k x) (L.transition i k x)

theorem circleDefect_spec (i j k : ι) (x : M)
    (hx : x ∈ L.baseSet i ∩ L.baseSet j ∩ L.baseSet k) :
    spinCCentralCircle (L.circleDefect i j k x) =
      L.transition j k x * L.transition i j x * (L.transition i k x)⁻¹ :=
  defectScalar_spec _ _ _ (L.tangent_comp i j k x hx)

theorem circleDefect_unique (i j k : ι) (x : M)
    (hx : x ∈ L.baseSet i ∩ L.baseSet j ∩ L.baseSet k) :
    ∃! z : Circle, spinCCentralCircle z =
      L.transition j k x * L.transition i j x * (L.transition i k x)⁻¹ :=
  kernelScalar_unique _ (defect_tangent _ _ _ (L.tangent_comp i j k x hx))

theorem circleDefect_quadruple (i j k l : ι) (x : M)
    (hx : x ∈ L.baseSet i ∩ L.baseSet j ∩ L.baseSet k ∩ L.baseSet l) :
    L.circleDefect j k l x * L.circleDefect i j l x =
      L.circleDefect i j k x * L.circleDefect i k l x := by
  exact defectScalar_quadruple _ _ _ _ _ _
    (L.tangent_comp i j k x hx.1)
    (L.tangent_comp j k l x ⟨⟨hx.1.1.2, hx.1.2⟩, hx.2⟩)
    (L.tangent_comp i j l x ⟨hx.1.1, hx.2⟩)
    (L.tangent_comp i k l x ⟨⟨hx.1.1.1, hx.1.2⟩, hx.2⟩)

private def matrixEntry : SpinMatrix →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A 0 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem spinC_matrix_inv (g : CliffordSpinC4) :
    (spinCMatrixRepresentation g⁻¹ : SpinMatrix) =
      (spinCMatrixRepresentation g : SpinMatrix)ᴴ := by
  rw [map_inv, ← Unitary.star_eq_inv]
  rfl

/-- The chosen Circle defect is the actual matrix entry on a triple overlap. -/
theorem circleDefect_matrix_entry (i j k : ι) (x : M)
    (hx : x ∈ L.baseSet i ∩ L.baseSet j ∩ L.baseSet k) :
    (L.circleDefect i j k x : ℂ) =
      (spinCMatrixRepresentation
        (L.transition j k x * L.transition i j x * (L.transition i k x)⁻¹) :
          SpinMatrix) 0 0 := by
  have h := congrArg (fun g => (spinCMatrixRepresentation g : SpinMatrix) 0 0)
    (L.circleDefect_spec i j k x hx)
  simpa only [spinCCentralCircle_matrix, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] using h

/-- Smooth scalar extraction on the actual triple overlap; no Lie-group
structure on the quotient carrier is required. -/
theorem contMDiffOn_circleDefect (i j k : ι) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => (L.circleDefect i j k x : ℂ))
      (L.baseSet i ∩ L.baseSet j ∩ L.baseSet k) := by
  have hm : ContDiff ℝ ∞ (fun p : SpinMatrix × SpinMatrix => p.1 * p.2) :=
    ((complexMatrixMulCLM 4).contDiff.comp contDiff_fst).clm_apply contDiff_snd
  have hik : ContMDiffOn I 𝓘(ℝ, SpinMatrix) ∞
      (fun x => (spinCMatrixRepresentation (L.transition i k x) : SpinMatrix))
      (L.baseSet i ∩ L.baseSet j ∩ L.baseSet k) :=
    (L.contMDiffOn_matrix i k).mono (fun _ hx => ⟨hx.1.1, hx.2⟩)
  have hjk : ContMDiffOn I 𝓘(ℝ, SpinMatrix) ∞
      (fun x => (spinCMatrixRepresentation (L.transition j k x) : SpinMatrix))
      (L.baseSet i ∩ L.baseSet j ∩ L.baseSet k) :=
    (L.contMDiffOn_matrix j k).mono (fun _ hx => ⟨hx.1.2, hx.2⟩)
  have hij : ContMDiffOn I 𝓘(ℝ, SpinMatrix) ∞
      (fun x => (spinCMatrixRepresentation (L.transition i j x) : SpinMatrix))
      (L.baseSet i ∩ L.baseSet j ∩ L.baseSet k) :=
    (L.contMDiffOn_matrix i j).mono (fun _ hx => hx.1)
  have hi := spinAdjointCLM.contDiff.contMDiff.comp_contMDiffOn hik
  have hp := hm.contMDiff.comp_contMDiffOn (hjk.prodMk_space hij)
  have hall := matrixEntry.contDiff.contMDiff.comp_contMDiffOn
    (hm.contMDiff.comp_contMDiffOn (hp.prodMk_space hi))
  apply hall.congr
  intro x hx
  rw [L.circleDefect_matrix_entry i j k x hx]
  simp only [Function.comp_def, map_mul, Submonoid.coe_mul, spinC_matrix_inv]
  rfl

/-- A supplied correction cochain; the equation is the explicit scalar
obstruction-cancellation input, not an existence assertion. -/
structure Correction where
  scalar : ι → ι → M → Circle
  cancels : ∀ i j k, ∀ x ∈ L.baseSet i ∩ L.baseSet j ∩ L.baseSet k,
    scalar j k x * scalar i j x * L.circleDefect i j k x = scalar i k x
  contMDiffOn_scalar : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℂ) ∞
    (fun x => (scalar i j x : ℂ)) (L.baseSet i ∩ L.baseSet j)

variable (correction : L.Correction)

/-- The actual smooth spin-c cocycle constructed from explicitly corrected lifts. -/
def corrected : SpinCCocycle4 I M ι where
  baseSet := L.baseSet
  isOpen_baseSet := L.isOpen_baseSet
  indexAt := L.indexAt
  mem_baseSet_at := L.mem_baseSet_at
  transition i j x := spinCCentralCircle (correction.scalar i j x) * L.transition i j x
  transition_self i x hx := by
    have h := corrected_triple (L.transition i i x) (L.transition i i x)
      (L.transition i i x) (correction.scalar i i x) (correction.scalar i i x)
      (correction.scalar i i x) (L.tangent_comp i i i x ⟨⟨hx, hx⟩, hx⟩)
      (correction.cancels i i i x ⟨⟨hx, hx⟩, hx⟩)
    exact mul_left_cancel (h.trans (mul_one _).symm)
  transition_comp i j k x hx :=
    corrected_triple _ _ _ _ _ _ (L.tangent_comp i j k x hx) (correction.cancels i j k x hx)
  contMDiffOn_matrix i j := by
    have h : ContDiff ℝ ∞ (fun p : ℂ × SpinMatrix => p.1 • p.2) :=
      contDiff_fst.smul contDiff_snd
    simpa only [Function.comp_def, spinCCentralCircle_mul_matrix] using
      h.contMDiff.comp_contMDiffOn
        ((correction.contMDiffOn_scalar i j).prodMk_space (L.contMDiffOn_matrix i j))

@[simp] theorem corrected_transition (i j : ι) (x : M) :
    (L.corrected correction).transition i j x =
      spinCCentralCircle (correction.scalar i j x) * L.transition i j x := rfl

theorem corrected_tangent (i j : ι) (x : M) :
    spinCTangentIsometry ((L.corrected correction).transition i j x) =
      spinCTangentIsometry (L.transition i j x) := by
  simp only [corrected_transition, map_mul, spinCCentralCircle_tangent, one_mul]

theorem corrected_determinant (i j : ι) (x : M) :
    spinCDeterminant ((L.corrected correction).transition i j x) =
      (correction.scalar i j x) ^ 2 * spinCDeterminant (L.transition i j x) := by
  simp only [corrected_transition, map_mul, spinCCentralCircle_determinant]

/-- The corrected actual spinor action has central weight one. -/
theorem corrected_spinor (i j : ι) (x : M) (ψ : SpinorFiber) :
    spinCFiberRepresentation ((L.corrected correction).transition i j x) ψ =
      (correction.scalar i j x : ℂ) •
        spinCFiberRepresentation (L.transition i j x) ψ :=
  spinCCentralCircle_mul_fiber _ _ _

end OverlapLifts

/-- Arbitrarily rephased genuine transitions give actual supplied overlap lifts.
The circle cochain is smooth but has no normalization or triple-law premise. -/
def cochainLifts (C : SpinCCocycle4 I M ι) (μ : ι → ι → M → Circle)
    (hsmooth : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℂ) ∞
      (fun x => (μ i j x : ℂ)) (C.baseSet i ∩ C.baseSet j)) : OverlapLifts I M ι where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  transition i j x := spinCCentralCircle (μ i j x) * C.transition i j x
  tangent_comp i j k x hx := by
    simp only [map_mul, spinCCentralCircle_tangent, one_mul]
    rw [← map_mul, C.transition_comp i j k x hx]
  contMDiffOn_matrix i j := by
    have h : ContDiff ℝ ∞ (fun p : ℂ × SpinMatrix => p.1 • p.2) :=
      contDiff_fst.smul contDiff_snd
    simpa only [Function.comp_def, spinCCentralCircle_mul_matrix] using
      h.contMDiff.comp_contMDiffOn ((hsmooth i j).prodMk_space (C.contMDiffOn_matrix i j))

variable (C : SpinCCocycle4 I M ι) (μ : ι → ι → M → Circle)
  (hsmooth : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℂ) ∞
    (fun x => (μ i j x : ℂ)) (C.baseSet i ∩ C.baseSet j))

theorem cochainLifts_defect (i j k : ι) (x : M)
    (hx : x ∈ C.baseSet i ∩ C.baseSet j ∩ C.baseSet k) :
    (cochainLifts C μ hsmooth).circleDefect i j k x =
      μ j k x * μ i j x * (μ i k x)⁻¹ :=
  defectScalar_central_cochain _ _ _ _ _ _ (C.transition_comp i j k x hx)

/-- The inverse cochain explicitly cancels the defect produced by rephasing an
already genuine cocycle. This does not solve an arbitrary obstruction. -/
def inverseCochainCorrection : (cochainLifts C μ hsmooth).Correction where
  scalar i j x := (μ i j x)⁻¹
  cancels i j k x hx := by
    rw [cochainLifts_defect C μ hsmooth i j k x hx]
    simp [mul_assoc, mul_comm, mul_left_comm]
  contMDiffOn_scalar i j := by
    simpa only [Function.comp_def, Circle.coe_inv_eq_conj, Complex.conjCLE_apply,
      cochainLifts] using
      Complex.conjCLE.contDiff.contMDiff.comp_contMDiffOn (hsmooth i j)

/-- Correcting the arbitrary cochain recovers each original transition exactly. -/
theorem inverseCochainCorrection_recovers (i j : ι) (x : M) :
    ((cochainLifts C μ hsmooth).corrected
      (inverseCochainCorrection C μ hsmooth)).transition i j x = C.transition i j x := by
  change spinCCentralCircle (μ i j x)⁻¹ *
    (spinCCentralCircle (μ i j x) * C.transition i j x) = _
  rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

end IndexTheory.Index.Spin4.SpinCDefect4

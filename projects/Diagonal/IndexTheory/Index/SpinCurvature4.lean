import IndexTheory.Index.SpinRepresentation4
import IndexTheory.Index.TwoFormRepresentation4
import IndexTheory.Index.TwoFormWedge4

/-!
# Four-dimensional spinor curvature supertraces

The increasing pair order `01,02,03,12,13,23` is shared with the exterior-square
representation. The complex two-form coefficients allow imaginary determinant
curvature. The spin lift has coefficient `-1/2` on increasing pairs, equivalently
`-1/4` on ordered pairs; determinant curvature acts with coefficient `1/2`.

These identities are universal finite curvature contractions. Connecting their
coefficients to a spin-c connection and to actual exterior forms is a separate
geometric obligation.
-/

namespace IndexTheory.Index.Spin4

noncomputable section
open TwoFormRepresentation4

/-- Clifford multiplication by the increasing orthonormal bivector `p`. -/
def bivector (p : Fin 6) : SpinMatrix := clifford (pairFirst p) * clifford (pairSecond p)

/-- Clifford action of a complex two-form, with no extra factor of two. -/
def twoFormClifford (F : Fin 6 → ℂ) : SpinMatrix := ∑ p, F p • bivector p

/-- Complex extension of the oriented exterior pairing in the shared pair order. -/
def complexWedgeTop (F G : Fin 6 → ℂ) : ℂ :=
  F 0 * G 5 - F 1 * G 4 + F 2 * G 3 +
    F 3 * G 2 - F 4 * G 1 + F 5 * G 0

theorem complexWedgeTop_real (v w : Fin 6 → ℝ) :
    complexWedgeTop (fun p => (v p : ℂ)) (fun p => (w p : ℂ)) = wedgeTop v w := by
  simp [complexWedgeTop, wedgeTop]

theorem twoFormClifford_eq (F : Fin 6 → ℂ) :
    twoFormClifford F =
      F 0 • (clifford 0 * clifford 1) + F 1 • (clifford 0 * clifford 2) +
      F 2 • (clifford 0 * clifford 3) + F 3 • (clifford 1 * clifford 2) +
      F 4 • (clifford 1 * clifford 3) + F 5 • (clifford 2 * clifford 3) := by
  simp [twoFormClifford, bivector, pairFirst, pairSecond, Fin.sum_univ_succ]
  abel

@[simp] theorem supertrace_twoFormClifford (F : Fin 6 → ℂ) :
    supertrace (twoFormClifford F) = 0 := by
  simp [twoFormClifford_eq]

theorem chirality_commutes_twoFormClifford (F : Fin 6 → ℂ) :
    chirality * twoFormClifford F = twoFormClifford F * chirality := by
  simp only [twoFormClifford, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, bivector, chirality_commutes_pair]

/-- The polarized spinor supertrace of two actual Clifford bivector actions. -/
theorem supertrace_twoFormClifford_mul (F G : Fin 6 → ℂ) :
    supertrace (twoFormClifford F * twoFormClifford G) =
      -4 * complexWedgeTop F G := by
  simp [supertrace_eq, twoFormClifford_eq, clifford, complexWedgeTop]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Scalar terms have zero supertrace, including their mixed bivector products. -/
theorem supertrace_scalar_add_twoForm_sq (a b : ℂ) (F : Fin 6 → ℂ) :
    supertrace ((a • (1 : SpinMatrix) + b • twoFormClifford F) *
      (a • (1 : SpinMatrix) + b • twoFormClifford F)) =
      -4 * b ^ 2 * complexWedgeTop F F := by
  simp [add_mul, mul_add, supertrace_twoFormClifford_mul, smul_smul]
  ring

/-- The Lichnerowicz potential with the prescribed determinant half-curvature. -/
def diracPotential (s : ℝ) (F : Fin 6 → ℂ) : SpinMatrix :=
  (-(s : ℂ) / 4) • (1 : SpinMatrix) + (-1 / 2 : ℂ) • twoFormClifford F

@[simp] theorem supertrace_diracPotential (s : ℝ) (F : Fin 6 → ℂ) :
    supertrace (diracPotential s F) = 0 := by
  simp [diracPotential]

theorem chirality_commutes_diracPotential (s : ℝ) (F : Fin 6 → ℂ) :
    chirality * diracPotential s F = diracPotential s F * chirality := by
  simp [diracPotential, mul_add, add_mul, chirality_commutes_twoFormClifford]

/-- The local target `str(E²)dV = -F ∧ F`, at the coefficient level. -/
theorem supertrace_diracPotential_sq (s : ℝ) (F : Fin 6 → ℂ) :
    supertrace (diracPotential s F * diracPotential s F) = -complexWedgeTop F F := by
  rw [diracPotential, supertrace_scalar_add_twoForm_sq]
  ring

/-- Spin-c curvature acting on one increasing tangent pair. The column of `R`
contains the six skew-frame curvature entries at that pair. -/
def spinCurvature (R : Matrix (Fin 6) (Fin 6) ℝ) (F : Fin 6 → ℂ)
    (p : Fin 6) : SpinMatrix :=
  (F p / 2) • (1 : SpinMatrix) +
    (-1 / 2 : ℂ) • twoFormClifford (fun a => (R a p : ℂ))

theorem supertrace_spinCurvature_sq
    (R : Matrix (Fin 6) (Fin 6) ℝ) (F : Fin 6 → ℂ) (p : Fin 6) :
    supertrace (spinCurvature R F p * spinCurvature R F p) =
      -(wedgeTop (fun a => R a p) (fun a => R a p) : ℂ) := by
  rw [spinCurvature, supertrace_scalar_add_twoForm_sq, complexWedgeTop_real]
  ring

/-- Pair symmetry converts the ordered tangent-pair spinor contraction into the
frame trace-wedge coefficient. The factor two is the ordered-pair multiplicity. -/
theorem ordered_supertrace_spinCurvature
    (R : Matrix (Fin 6) (Fin 6) ℝ) (hR : R.IsSymm) (F : Fin 6 → ℂ) :
    2 * ∑ p, supertrace (spinCurvature R F p * spinCurvature R F p) =
      ((-2 * ∑ a, wedgeTop (R a) (R a) : ℝ) : ℂ) := by
  have hcol (p : Fin 6) : (fun a => R a p) = R p := by
    funext a
    exact congrFun (congrFun hR p) a
  simp_rw [supertrace_spinCurvature_sq, hcol]
  simp

/-- The infinitesimal spin lift for the column convention `∇eⱼ = ∑ᵢ eᵢωⁱⱼ`. -/
def spinLift (v : Fin 6 → ℝ) : SpinMatrix :=
  (-1 / 2 : ℂ) • twoFormClifford (fun p => (v p : ℂ))

set_option maxHeartbeats 1000000 in
/-- The lift acts on Clifford generators by the original skew matrix. This fixes
the minus sign in the spin connection without referring to a chosen textbook. -/
theorem spinLift_commutator (v : Fin 6 → ℝ) (k : Fin 4) :
    spinLift v * clifford k - clifford k * spinLift v =
      symbolComplex (fun i => ((skewMatrix v) i k : ℂ)) := by
  ext a b
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [spinLift, twoFormClifford_eq, symbolComplex, clifford, skewMatrix,
      Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Upper coordinates of the commutator of two skew matrices. -/
def skewBracket (v w : Fin 6 → ℝ) (p : Fin 6) : ℝ :=
  (skewMatrix v * skewMatrix w - skewMatrix w * skewMatrix v)
    (pairFirst p) (pairSecond p)

set_option maxHeartbeats 1000000 in
/-- The infinitesimal spin lift is a Lie algebra representation. -/
theorem spinLift_lie (v w : Fin 6 → ℝ) :
    spinLift (skewBracket v w) = spinLift v * spinLift w - spinLift w * spinLift v := by
  ext a b
  simp only [spinLift, twoFormClifford_eq, skewBracket]
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  fin_cases a <;> fin_cases b <;>
    simp [clifford, skewMatrix,
      pairFirst, pairSecond, Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Spin curvature for all sixteen ordered tangent pairs, directly from the skew
two-form matrices. The determinant matrix can be arbitrary: its trace cancels. -/
def spinCurvatureOrdered (R : Matrix (Fin 6) (Fin 6) ℝ) (F : SpinMatrix)
    (i j : Fin 4) : SpinMatrix :=
  (F i j / 2) • (1 : SpinMatrix) +
    (-1 / 2 : ℂ) • twoFormClifford (fun a => ((skewMatrix (R a)) i j : ℂ))

theorem supertrace_spinCurvatureOrdered_sq
    (R : Matrix (Fin 6) (Fin 6) ℝ) (F : SpinMatrix) (i j : Fin 4) :
    supertrace (spinCurvatureOrdered R F i j * spinCurvatureOrdered R F i j) =
      -(wedgeTop (fun a => (skewMatrix (R a)) i j)
        (fun a => (skewMatrix (R a)) i j) : ℂ) := by
  rw [spinCurvatureOrdered, supertrace_scalar_add_twoForm_sq, complexWedgeTop_real]
  ring

/-- The full ordered-index sum produces the factor two used in the heat coefficient. -/
theorem sum_supertrace_spinCurvatureOrdered
    (R : Matrix (Fin 6) (Fin 6) ℝ) (F : SpinMatrix) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      supertrace (spinCurvatureOrdered R F i j * spinCurvatureOrdered R F i j)) =
      2 * ∑ p, supertrace (spinCurvature R
        (fun q => F (pairFirst q) (pairSecond q)) p *
          spinCurvature R (fun q => F (pairFirst q) (pairSecond q)) p) := by
  simp [supertrace_spinCurvatureOrdered_sq, supertrace_spinCurvature_sq,
    wedgeTop, skewMatrix, Fin.sum_univ_succ]
  ring

/-- The spinor curvature contraction with all sixteen ordered indices. -/
theorem sum_supertrace_spinCurvatureOrdered_eq
    (R : Matrix (Fin 6) (Fin 6) ℝ) (hR : R.IsSymm) (F : SpinMatrix) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      supertrace (spinCurvatureOrdered R F i j * spinCurvatureOrdered R F i j)) =
      ((-2 * ∑ a, wedgeTop (R a) (R a) : ℝ) : ℂ) := by
  rw [sum_supertrace_spinCurvatureOrdered, ordered_supertrace_spinCurvature R hR]

section ActualForms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Complex-valued actual two-forms have the same six-term exterior coefficient. -/
theorem complexWedgeTop_coordinates (α β : V [⋀^Fin 2]→L[ℝ] ℂ) (v : Fin 4 → V) :
    complexWedgeTop (TwoFormWedge4.coordinates α v) (TwoFormWedge4.coordinates β v) =
      ContinuousAlternatingMap.wedgeProduct α β (ContinuousLinearMap.mul ℝ ℂ) v := by
  rw [TwoFormWedge4.wedge_apply]
  rfl

/-- The potential supertrace target with the actual exterior product of determinant
curvature, evaluated on any ordered four vectors. -/
theorem supertrace_diracPotential_sq_form
    (s : ℝ) (F : V [⋀^Fin 2]→L[ℝ] ℂ) (v : Fin 4 → V) :
    supertrace (diracPotential s (TwoFormWedge4.coordinates F v) *
      diracPotential s (TwoFormWedge4.coordinates F v)) =
      -ContinuousAlternatingMap.wedgeProduct F F (ContinuousLinearMap.mul ℝ ℂ) v := by
  rw [supertrace_diracPotential_sq, complexWedgeTop_coordinates]

/-- Frame and two-form entries of a matrix of actual curvature two-forms. -/
def curvatureCoordinates (Ω : Fin 4 → Fin 4 → V [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin 4 → V) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun p => TwoFormWedge4.coordinates (Ω (pairFirst p) (pairSecond p)) v

/-- The curvature contraction equals the actual trace exterior square. Pair
symmetry is precisely the algebraic curvature hypothesis needed here. -/
theorem sum_supertrace_spinCurvatureOrdered_form
    (Ω : Fin 4 → Fin 4 → V [⋀^Fin 2]→L[ℝ] ℝ)
    (hskew : ∀ i j, Ω j i = -Ω i j) (v : Fin 4 → V)
    (hpair : (curvatureCoordinates Ω v).IsSymm) (F : SpinMatrix) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      supertrace (spinCurvatureOrdered (curvatureCoordinates Ω v) F i j *
        spinCurvatureOrdered (curvatureCoordinates Ω v) F i j)) =
      ((∑ i : Fin 4, ∑ j : Fin 4,
        ContinuousAlternatingMap.wedgeProduct (Ω i j) (Ω j i)
          (ContinuousLinearMap.mul ℝ ℝ) v : ℝ) : ℂ) := by
  rw [sum_supertrace_spinCurvatureOrdered_eq _ hpair,
    TwoFormWedge4.trace_wedge_eq_neg_two Ω hskew]
  simp only [TwoFormWedge4.wedge_apply_eq_wedgeTop, curvatureCoordinates]

end ActualForms

end
end IndexTheory.Index.Spin4

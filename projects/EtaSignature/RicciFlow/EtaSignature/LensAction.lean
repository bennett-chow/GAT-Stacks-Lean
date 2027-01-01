/-
No license is granted by this file.
Authors: RicciFlow contributors
-/
import IndexTheory.Topology.SphericalCotangentDefect

/-!
# Oriented cyclic lens actions

The action uses the ordered complex coordinates `(x₀ + i x₁, x₂ + i x₃)` on the
standard oriented Euclidean four-space. Thus the two rotation angles have the
same orientation as `SphericalCotangentDefect.blockRotation`.
-/


namespace RicciFlow.EtaSignature

open scoped Real
open IndexTheory.SphericalCotangentDefect

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- Multiplication by two circle elements on the ordered complex coordinate planes. -/
noncomputable def torusApply (z w : Circle) (x : E4) : E4 :=
  WithLp.toLp 2 ![(z : ℂ).re * x 0 - (z : ℂ).im * x 1,
    (z : ℂ).im * x 0 + (z : ℂ).re * x 1,
    (w : ℂ).re * x 2 - (w : ℂ).im * x 3,
    (w : ℂ).im * x 2 + (w : ℂ).re * x 3]

@[simp] theorem torusApply_one (x : E4) : torusApply 1 1 x = x := by
  ext i
  fin_cases i <;> simp [torusApply]

theorem torusApply_mul (z w z' w' : Circle) (x : E4) :
    torusApply (z * z') (w * w') x = torusApply z w (torusApply z' w' x) := by
  ext i
  fin_cases i <;> simp [torusApply, Complex.mul_re, Complex.mul_im] <;> ring

theorem norm_torusApply (z w : Circle) (x : E4) :
    ‖torusApply z w x‖ = ‖x‖ := by
  have hz := Circle.normSq_coe z
  have hw := Circle.normSq_coe w
  rw [Complex.normSq_apply] at hz hw
  have hn : ‖torusApply z w x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_four]
    change ((z : ℂ).re * x 0 - (z : ℂ).im * x 1)^2 +
      ((z : ℂ).im * x 0 + (z : ℂ).re * x 1)^2 +
      ((w : ℂ).re * x 2 - (w : ℂ).im * x 3)^2 +
      ((w : ℂ).im * x 2 + (w : ℂ).re * x 3)^2 = _
    nlinarith only [congrArg (fun t : ℝ => t * x 0 ^ 2) hz,
      congrArg (fun t : ℝ => t * x 1 ^ 2) hz,
      congrArg (fun t : ℝ => t * x 2 ^ 2) hw,
      congrArg (fun t : ℝ => t * x 3 ^ 2) hw]
  nlinarith [norm_nonneg x, norm_nonneg (torusApply z w x)]

/-- The standard two-torus in the orthogonal group of real four-space. -/
noncomputable def torusIsometry (z w : Circle) : E4 ≃ₗᵢ[ℝ] E4 where
  toFun := torusApply z w
  invFun := torusApply z⁻¹ w⁻¹
  left_inv x := by rw [← torusApply_mul]; simp
  right_inv x := by rw [← torusApply_mul]; simp
  map_add' x y := by ext i; fin_cases i <;> simp [torusApply] <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp [torusApply] <;> ring
  norm_map' := norm_torusApply z w

/-- The lens action with weights `1,q` and period `p`.

The parameter `q` is a residue class. Its being a unit is needed for freeness,
not for defining the orthogonal representation. -/
noncomputable def lensAction (p : ℕ) [NeZero p] (q : ZMod p) :
    Multiplicative (ZMod p) →* (E4 ≃ₗᵢ[ℝ] E4) where
  toFun k := torusIsometry (ZMod.toCircle k.toAdd) (ZMod.toCircle (q * k.toAdd))
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    change torusApply (ZMod.toCircle (0 : ZMod p)) (ZMod.toCircle (q * 0)) x = x
    simp
  map_mul' k l := by
    apply LinearIsometryEquiv.ext
    intro x
    change torusApply (ZMod.toCircle (k.toAdd + l.toAdd))
      (ZMod.toCircle (q * (k.toAdd + l.toAdd))) x = _
    rw [mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, torusApply_mul]
    rfl

/-- First complex coordinate, compatible with the standard orientation. -/
def firstComplexCoordinate (x : E4) : ℂ := ⟨x 0, x 1⟩

/-- Second complex coordinate, compatible with the standard orientation. -/
def secondComplexCoordinate (x : E4) : ℂ := ⟨x 2, x 3⟩

@[simp] theorem firstComplexCoordinate_torusApply (z w : Circle) (x : E4) :
    firstComplexCoordinate (torusApply z w x) = (z : ℂ) * firstComplexCoordinate x := by
  apply Complex.ext <;> simp [firstComplexCoordinate, torusApply, Complex.mul_re,
    Complex.mul_im, add_comm]

@[simp] theorem secondComplexCoordinate_torusApply (z w : Circle) (x : E4) :
    secondComplexCoordinate (torusApply z w x) = (w : ℂ) * secondComplexCoordinate x := by
  apply Complex.ext <;> simp [secondComplexCoordinate, torusApply, Complex.mul_re,
    Complex.mul_im, add_comm]

/-- The two displayed complex coordinates detect the zero vector. -/
theorem eq_zero_of_complexCoordinates (x : E4)
    (h₁ : firstComplexCoordinate x = 0) (h₂ : secondComplexCoordinate x = 0) : x = 0 := by
  have h₀ := congrArg Complex.re h₁
  have h₁' := congrArg Complex.im h₁
  have h₂' := congrArg Complex.re h₂
  have h₃ := congrArg Complex.im h₂
  ext i
  fin_cases i
  · simpa [firstComplexCoordinate] using h₀
  · simpa [firstComplexCoordinate] using h₁'
  · simpa [secondComplexCoordinate] using h₂'
  · simpa [secondComplexCoordinate] using h₃

/-- A nonzero vector fixed by a unit-weight lens action forces the acting element to be trivial. -/
theorem lensAction_free_nonzero (p : ℕ) [NeZero p] (q : ZMod p) (hq : IsUnit q)
    (k : Multiplicative (ZMod p)) (x : E4) (hx : x ≠ 0)
    (hfix : lensAction p q k x = x) : k = 1 := by
  have hfix' : torusApply (ZMod.toCircle k.toAdd)
      (ZMod.toCircle (q * k.toAdd)) x = x := hfix
  have hc₁ := congrArg firstComplexCoordinate hfix'
  have hc₂ := congrArg secondComplexCoordinate hfix'
  rw [firstComplexCoordinate_torusApply] at hc₁
  rw [secondComplexCoordinate_torusApply] at hc₂
  have hk : k.toAdd = 0 := by
    by_cases h₁ : firstComplexCoordinate x = 0
    · have h₂ : secondComplexCoordinate x ≠ 0 := by
        intro h₂
        exact hx (eq_zero_of_complexCoordinates x h₁ h₂)
      have hc : ZMod.toCircle (q * k.toAdd) = 1 :=
        Circle.coe_eq_one.mp ((mul_eq_right₀ h₂).mp hc₂)
      have hqk : q * k.toAdd = 0 := ZMod.injective_toCircle (by simpa using hc)
      exact (hq.mul_left_cancel (show q * k.toAdd = q * 0 by simpa using hqk))
    · have hc : ZMod.toCircle k.toAdd = 1 :=
        Circle.coe_eq_one.mp ((mul_eq_right₀ h₁).mp hc₁)
      exact ZMod.injective_toCircle (by simpa using hc)
  exact Multiplicative.toAdd.injective hk

/-- Freeness in exactly the form required by Ayush's oriented sphere quotient. -/
theorem lensAction_free (p : ℕ) [NeZero p] (q : ZMod p) (hq : IsUnit q)
    (k : Multiplicative (ZMod p)) (x : Metric.sphere (0 : E4) 1)
    (hfix : lensAction p q k (x : E4) = x) : k = 1 := by
  apply lensAction_free_nonzero p q hq k x _ hfix
  intro hx
  have hxnorm := x.property
  rw [Metric.mem_sphere, hx, dist_self] at hxnorm
  norm_num at hxnorm

/-- The oriented real matrix of the standard torus action. -/
noncomputable def torusMatrix (z w : Circle) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(z : ℂ).re, -(z : ℂ).im, 0, 0;
     (z : ℂ).im, (z : ℂ).re, 0, 0;
     0, 0, (w : ℂ).re, -(w : ℂ).im;
     0, 0, (w : ℂ).im, (w : ℂ).re]

theorem standardMatrix_torusIsometry (z w : Circle) :
    standardMatrix (torusIsometry z w).toLinearEquiv.toLinearMap = torusMatrix z w := by
  ext i j
  rw [standardMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [torusIsometry, torusApply, torusMatrix]

/-- Each complex rotation preserves the standard real orientation. -/
theorem det_torusIsometry (z w : Circle) :
    LinearMap.det (torusIsometry z w).toLinearEquiv.toLinearMap = 1 := by
  rw [← det_standardMatrix, standardMatrix_torusIsometry]
  calc
    (torusMatrix z w).det = Complex.normSq (z : ℂ) * Complex.normSq (w : ℂ) := by
      rw [det_fin_four]
      simp [torusMatrix, Complex.normSq_apply]
      ring
    _ = 1 := by simp

/-- Orientation preservation in exactly the form required by the quotient API. -/
theorem det_lensAction (p : ℕ) [NeZero p] (q : ZMod p)
    (k : Multiplicative (ZMod p)) :
    LinearMap.det (lensAction p q k).toLinearEquiv.toLinearMap = 1 :=
  det_torusIsometry _ _

/-- The representative rotation angle in `[0, 2π)`. -/
noncomputable def lensAngle {p : ℕ} (k : ZMod p) : ℝ := 2 * Real.pi * k.val / p

theorem toCircle_re {p : ℕ} [NeZero p] (k : ZMod p) :
    (ZMod.toCircle k : ℂ).re = Real.cos (lensAngle k) := by
  rw [ZMod.toCircle_apply]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) / (p : ℂ) =
      (lensAngle k : ℂ) * Complex.I := by
    simp only [lensAngle, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_natCast]
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

theorem toCircle_im {p : ℕ} [NeZero p] (k : ZMod p) :
    (ZMod.toCircle k : ℂ).im = Real.sin (lensAngle k) := by
  rw [ZMod.toCircle_apply]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) / (p : ℂ) =
      (lensAngle k : ℂ) * Complex.I := by
    simp only [lensAngle, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_natCast]
    ring
  rw [h, Complex.exp_ofReal_mul_I_im]

/-- The actual action matrix is the oriented block rotation with weights `1,q`. -/
theorem standardMatrix_lensAction (p : ℕ) [NeZero p] (q : ZMod p)
    (k : Multiplicative (ZMod p)) :
    standardMatrix (lensAction p q k).toLinearEquiv.toLinearMap =
      blockRotation (lensAngle k.toAdd) (lensAngle (q * k.toAdd)) := by
  change standardMatrix (torusIsometry _ _).toLinearEquiv.toLinearMap = _
  rw [standardMatrix_torusIsometry]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusMatrix, blockRotation, toCircle_re, toCircle_im]

@[simp] theorem lensAngle_half {p : ℕ} (k : ZMod p) :
    lensAngle k / 2 = Real.pi * k.val / p := by unfold lensAngle; ring

/-- Every nonidentity residue has a nonsingular half-angle. -/
theorem sin_lensAngle_half_ne_zero {p : ℕ} [NeZero p] (k : ZMod p) (hk : k ≠ 0) :
    Real.sin (lensAngle k / 2) ≠ 0 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hkval : (0 : ℝ) < k.val := by
    exact_mod_cast Nat.pos_of_ne_zero (by simpa using hk : k.val ≠ 0)
  have hklt : (k.val : ℝ) < p := by exact_mod_cast ZMod.val_lt k
  rw [lensAngle_half]
  apply ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  apply (div_lt_iff₀ hp).2
  exact mul_lt_mul_of_pos_left hklt Real.pi_pos

/-- The intrinsic matrix expression equals the oriented cotangent product for each
nonidentity element. Unit weights make both half-angle denominators nonzero. -/
theorem rotationCotProduct_lensAction (p : ℕ) [NeZero p] (q : ZMod p) (hq : IsUnit q)
    (k : Multiplicative (ZMod p)) (hk : k ≠ 1) :
    rotationCotProduct (standardMatrix (lensAction p q k).toLinearEquiv.toLinearMap) =
      Real.cot (Real.pi * k.toAdd.val / p) *
      Real.cot (Real.pi * (q * k.toAdd).val / p) := by
  have hk₀ : k.toAdd ≠ 0 := fun h => hk (Multiplicative.toAdd.injective h)
  have hqk : q * k.toAdd ≠ 0 := by
    intro h
    exact hk₀ (hq.mul_left_cancel (by simpa using h))
  rw [standardMatrix_lensAction, rotationCotProduct_blockRotation _ _
    (sin_lensAngle_half_ne_zero _ hk₀) (sin_lensAngle_half_ne_zero _ hqk),
    lensAngle_half, lensAngle_half]

/-- The finite cotangent calculation for the oriented lens action. This is an
arithmetic expression, not a definition of the spectral eta invariant. -/
noncomputable def lensCotangentSum (p : ℕ) [NeZero p] (q : ZMod p) : ℝ :=
  -((p : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase (0 : ZMod p),
    Real.cot (Real.pi * k.val / p) * Real.cot (Real.pi * (q * k).val / p))

/-- The matrix invariant of the actual free action equals the lens cotangent sum. -/
theorem cotangentDefect_lensAction (p : ℕ) [NeZero p] (q : ZMod p) (hq : IsUnit q) :
    cotangentDefect (lensAction p q) = lensCotangentSum p q := by
  unfold cotangentDefect lensCotangentSum
  simp only [Fintype.card_multiplicative, ZMod.card]
  congr 2
  apply Finset.sum_bij (fun k _ => k.toAdd)
  · intro k hk
    simpa using hk
  · intro k hk l hl hkl
    exact Multiplicative.toAdd.injective hkl
  · intro k hk
    refine ⟨Multiplicative.ofAdd k, ?_, rfl⟩
    simpa using hk
  · intro k hk
    exact rotationCotProduct_lensAction p q hq k (Finset.ne_of_mem_erase hk)

/-- The coprimality criterion supplies the genuine geometric freeness witness. -/
theorem lensAction_free_of_coprime (p q : ℕ) [NeZero p] (hq : q.Coprime p)
    (k : Multiplicative (ZMod p)) (x : Metric.sphere (0 : E4) 1)
    (hfix : lensAction p (q : ZMod p) k (x : E4) = x) : k = 1 :=
  lensAction_free p q ((ZMod.isUnit_iff_coprime q p).2 hq) k x hfix

/-- At `p=1` the acting group is trivial, including the unique zero weight. -/
@[simp] theorem lensAction_one (q : ZMod 1) (k : Multiplicative (ZMod 1)) :
    lensAction 1 q k = 1 := by
  rw [Subsingleton.elim k 1, map_one]

/-- The empty sum gives zero for the sphere case, without a nontrivial-angle hypothesis. -/
@[simp] theorem cotangentDefect_lensAction_one (q : ZMod 1) :
    cotangentDefect (lensAction 1 q) = 0 := cotangentDefect_of_subsingleton _

end RicciFlow.EtaSignature

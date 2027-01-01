import IndexTheory.Index.SpinCRotor4

/-!
# Constructive local lifts of positive four-frames

Three genuine Clifford rotors align the first three frame vectors. The
positive determinant fixes the final vector. The resulting local spin lift
has smooth canonical matrix and tangent representations; no abstract quotient
manifold structure or global spin structure is assumed.
-/

namespace IndexTheory.Index.Spin4
noncomputable section
open scoped Matrix ComplexConjugate
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "O4" => E4 ≃ₗᵢ[ℝ] E4
local notation "e₄" => fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)

/-- A frame isometry regarded as its actual continuous linear map. -/
def orthogonalCLM (R : O4) : E4 →L[ℝ] E4 :=
  R.toContinuousLinearEquiv.toContinuousLinearMap

/-- The genuine bisector rotor for one column of an orthogonal four-frame. -/
def spinFrameRotor (R : O4) (i : Fin 4) : CliffordSpin4 :=
  spinRotorOrOne (e₄ i) (R (e₄ i)) (by simp)

/-- Remove one actual rotor from the left of the frame transformation. -/
def spinFrameRemainder (R : O4) (i : Fin 4) : O4 :=
  (spinTangentIsometry (spinFrameRotor R i))⁻¹ * R

@[simp] theorem spinFrameRotor_one (i : Fin 4) : spinFrameRotor 1 i = 1 := by
  change spinRotorOrOne (e₄ i) (e₄ i) _ = 1
  exact spinRotorOrOne_self _ _

@[simp] theorem spinFrameRemainder_one (i : Fin 4) : spinFrameRemainder 1 i = 1 := by
  simp [spinFrameRemainder]

private theorem spinFrameRotor_maps_column (R : O4) (i : Fin 4)
    (h : e₄ i + R (e₄ i) ≠ 0) :
    spinTangentIsometry (spinFrameRotor R i) (e₄ i) = R (e₄ i) := by
  rw [spinFrameRotor, spinRotorOrOne_eq _ _ _ h]
  exact spinRotor_maps_unit _ _ (by simp) (by simp) h

/-- Removing a rotor fixes its current column and preserves all earlier fixed columns. -/
theorem spinFrameRemainder_fixes (R : O4) (i : Fin 4)
    (h : e₄ i + R (e₄ i) ≠ 0)
    (hprev : ∀ j : Fin 4, j < i → R (e₄ j) = e₄ j)
    (j : Fin 4) (hj : j ≤ i) : spinFrameRemainder R i (e₄ j) = e₄ j := by
  change (spinTangentIsometry (spinFrameRotor R i))⁻¹ (R (e₄ j)) = e₄ j
  by_cases hji : j = i
  · subst j
    rw [← spinFrameRotor_maps_column R i h]
    exact (spinTangentIsometry (spinFrameRotor R i)).symm_apply_apply _
  · have hlt : j < i := lt_of_le_of_ne hj hji
    have hr := hprev j hlt
    have horth : inner ℝ (R (e₄ i)) (e₄ j) = 0 := by
      rw [← hr, R.inner_map_map]
      simp [EuclideanSpace.inner_single_left, hji]
    have hs : spinTangentIsometry (spinFrameRotor R i) (e₄ j) = e₄ j := by
      rw [spinFrameRotor, spinRotorOrOne_eq _ _ _ h]
      exact spinRotor_fixes_orthogonal _ _ _ (by simp) h (by simp [EuclideanSpace.inner_single_left, hji]) horth
    rw [hr]
    calc
      _ = (spinTangentIsometry (spinFrameRotor R i))⁻¹
          (spinTangentIsometry (spinFrameRotor R i) (e₄ j)) := by rw [hs]
      _ = _ := (spinTangentIsometry (spinFrameRotor R i)).symm_apply_apply _

private theorem orthogonal_det_mul (R S : O4) :
    LinearMap.det (R * S).toLinearMap =
      LinearMap.det R.toLinearMap * LinearMap.det S.toLinearMap :=
  LinearMap.det_comp R.toLinearMap S.toLinearMap

/-- Removing a genuine spin rotor preserves the actual tangent determinant. -/
theorem spinFrameRemainder_det (R : O4) (i : Fin 4) :
    LinearMap.det (spinFrameRemainder R i).toLinearMap = LinearMap.det R.toLinearMap := by
  have heq : spinTangentIsometry (spinFrameRotor R i) * spinFrameRemainder R i = R := by
    simp [spinFrameRemainder]
  have hd := orthogonal_det_mul (spinTangentIsometry (spinFrameRotor R i)) (spinFrameRemainder R i)
  rw [heq, spinTangentIsometry_linearDet, one_mul] at hd
  exact hd.symm

/-- The three-rotor local spin lift, defined everywhere by the total rotor choice. -/
def spinLocalLift (R : O4) : CliffordSpin4 :=
  spinFrameRotor R 0 * spinFrameRotor (spinFrameRemainder R 0) 1 *
    spinFrameRotor (spinFrameRemainder (spinFrameRemainder R 0) 1) 2

/-- The nonzero-bisector region on which the three-rotor construction lifts the frame. -/
def spinLocalLiftDomain (R : O4) : Prop :=
  (e₄ 0 + R (e₄ 0) ≠ 0) ∧
  (e₄ 1 + spinFrameRemainder R 0 (e₄ 1) ≠ 0) ∧
  (e₄ 2 + spinFrameRemainder (spinFrameRemainder R 0) 1 (e₄ 2) ≠ 0)

@[simp] theorem spinLocalLift_one : spinLocalLift 1 = 1 := by simp [spinLocalLift]

@[simp] theorem spinLocalLiftDomain_one : spinLocalLiftDomain 1 := by
  simp only [spinLocalLiftDomain, spinFrameRemainder_one]
  constructor
  · intro h
    have h0 := congrArg (fun v : E4 => v 0) h
    norm_num at h0
  · constructor
    · intro h
      have h1 := congrArg (fun v : E4 => v 1) h
      norm_num at h1
    · intro h
      have h2 := congrArg (fun v : E4 => v 2) h
      norm_num at h2

/-- A positive orthogonal map fixing the first three standard axes is the identity. -/
theorem positive_orthogonal_fix_first_three (R : O4)
    (hdet : LinearMap.det R.toLinearMap = 1)
    (hfix : ∀ j : Fin 4, j < 3 → R (e₄ j) = e₄ j) : R = 1 := by
  have hc (j : Fin 4) (hj : j < 3) : R (e₄ 3) j = 0 := by
    have hn : j ≠ 3 := ne_of_lt hj
    have h := R.inner_map_map (e₄ j) (e₄ 3)
    rw [hfix j hj] at h
    simpa [EuclideanSpace.inner_single_left, hn] using h
  let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j => R (e₄ j) i
  have hM : M = Matrix.diagonal (fun i : Fin 4 => if i = 3 then R (e₄ 3) 3 else 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.diagonal, hfix 0 (by decide), hfix 1 (by decide),
        hfix 2 (by decide), hc 0 (by decide), hc 1 (by decide), hc 2 (by decide)]
  have hd : Matrix.det M = R (e₄ 3) 3 := by
    rw [hM, Matrix.det_diagonal]
    norm_num [Fin.prod_univ_succ]
  have hb : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis R.toLinearMap = M := by
    ext i j
    simp [M, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  have hlast : R (e₄ 3) 3 = 1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, hb, hd] at hdet
    exact hdet
  have hall (j : Fin 4) : R (e₄ j) = e₄ j := by
    by_cases hj : j < 3
    · exact hfix j hj
    · have hj3 : j = 3 := by omega
      subst j
      ext i
      fin_cases i <;> simp [hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hlast]
  have hlin : R.toLinearMap = (1 : O4).toLinearMap := by
    apply (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext
    intro j
    simpa [EuclideanSpace.basisFun_apply] using hall j
  apply LinearIsometryEquiv.ext
  intro v
  exact congrArg (fun T : E4 →ₗ[ℝ] E4 => T v) hlin

/-- The three genuine rotors lift every positive frame in the nonzero-bisector domain. -/
theorem spinLocalLift_tangent (R : O4)
    (hdet : LinearMap.det R.toLinearMap = 1) (hD : spinLocalLiftDomain R) :
    spinTangentIsometry (spinLocalLift R) = R := by
  obtain ⟨h0, h1, h2⟩ := hD
  let R1 := spinFrameRemainder R 0
  let R2 := spinFrameRemainder R1 1
  let R3 := spinFrameRemainder R2 2
  have hR1 : ∀ j : Fin 4, j ≤ 0 → R1 (e₄ j) = e₄ j := by
    intro j hj
    exact spinFrameRemainder_fixes R 0 h0 (by intro k hk; omega) j hj
  have hR2 : ∀ j : Fin 4, j ≤ 1 → R2 (e₄ j) = e₄ j := by
    intro j hj
    exact spinFrameRemainder_fixes R1 1 h1 (fun k hk => hR1 k (by omega)) j hj
  have hR3 : ∀ j : Fin 4, j < 3 → R3 (e₄ j) = e₄ j := by
    intro j hj
    exact spinFrameRemainder_fixes R2 2 h2 (fun k hk => hR2 k (by omega)) j (by omega)
  have hR3det : LinearMap.det R3.toLinearMap = 1 := by
    dsimp [R3, R2, R1]
    rw [spinFrameRemainder_det, spinFrameRemainder_det, spinFrameRemainder_det]
    exact hdet
  have hR3one := positive_orthogonal_fix_first_three R3 hR3det hR3
  have hprod : spinTangentIsometry (spinLocalLift R) * R3 = R := by
    simp only [spinLocalLift, map_mul, R3, R2, R1, spinFrameRemainder]
    group
  simpa only [hR3one, mul_one] using hprod

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem spinMatrixRepresentation_inverse (s : CliffordSpin4) :
    (spinMatrixRepresentation s⁻¹ : SpinMatrix) = (spinMatrixRepresentation s : SpinMatrix)ᴴ := by
  rw [map_inv, ← Unitary.star_eq_inv]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem contDiffAt_spin_matrix_mul {n : WithTop ℕ∞}
    {s t : V → CliffordSpin4} {x : V}
    (hs : ContDiffAt ℝ n (fun y => (spinMatrixRepresentation (s y) : SpinMatrix)) x)
    (ht : ContDiffAt ℝ n (fun y => (spinMatrixRepresentation (t y) : SpinMatrix)) x) :
    ContDiffAt ℝ n (fun y => (spinMatrixRepresentation (s y * t y) : SpinMatrix)) x := by
  have h : ContDiffAt ℝ n (fun y =>
      (spinMatrixRepresentation (s y) : SpinMatrix) * (spinMatrixRepresentation (t y) : SpinMatrix)) x :=
    ((complexMatrixMulCLM 4).contDiff.comp_contDiffAt x hs).clm_apply ht
  simpa only [map_mul, Submonoid.coe_mul] using h

/-- One-column rotor matrices are smooth wherever their bisector is nonzero. -/
theorem contDiffAt_spinFrameRotor_matrix {n : WithTop ℕ∞}
    {R : V → O4} {x : V} (i : Fin 4)
    (hR : ContDiffAt ℝ n (fun y => orthogonalCLM (R y)) x)
    (h : e₄ i + R x (e₄ i) ≠ 0) :
    ContDiffAt ℝ n (fun y => (spinMatrixRepresentation (spinFrameRotor (R y) i) : SpinMatrix)) x :=
  contDiffAt_spinRotorOrOne_matrix _ _ (hR.clm_apply contDiffAt_const) h

private theorem spinFrameRemainder_clm (R : O4) (i : Fin 4) :
    orthogonalCLM (spinFrameRemainder R i) =
      (spinTangentCLM (spinFrameRotor R i)⁻¹).comp (orthogonalCLM R) := by
  apply ContinuousLinearMap.ext
  intro v
  change (spinTangentIsometry (spinFrameRotor R i))⁻¹ (R v) =
    spinTangentIsometry (spinFrameRotor R i)⁻¹ (R v)
  rw [map_inv]

set_option backward.isDefEq.respectTransparency false in
/-- Removing a non-antipodal rotor preserves smoothness of the actual frame map. -/
theorem contDiffAt_spinFrameRemainder {n : WithTop ℕ∞}
    {R : V → O4} {x : V} (i : Fin 4)
    (hR : ContDiffAt ℝ n (fun y => orthogonalCLM (R y)) x)
    (h : e₄ i + R x (e₄ i) ≠ 0) :
    ContDiffAt ℝ n (fun y => orthogonalCLM (spinFrameRemainder (R y) i)) x := by
  have hs := contDiffAt_spinFrameRotor_matrix i hR h
  have hi : ContDiffAt ℝ n (fun y =>
      (spinMatrixRepresentation (spinFrameRotor (R y) i)⁻¹ : SpinMatrix)) x := by
    have hh : ContDiffAt ℝ n (fun y =>
        (spinMatrixRepresentation (spinFrameRotor (R y) i) : SpinMatrix)ᴴ) x :=
      spinAdjointCLM.contDiff.comp_contDiffAt x hs
    simpa only [spinMatrixRepresentation_inverse] using hh
  have ht := contDiffAt_spinTangentCLM_of_matrix hi
  simpa only [spinFrameRemainder_clm] using ht.clm_comp hR

/-- The actual three-rotor lift has smooth canonical matrices on its bisector domain. -/
theorem contDiffAt_spinLocalLift_matrix {n : WithTop ℕ∞}
    {R : V → O4} {x : V}
    (hR : ContDiffAt ℝ n (fun y => orthogonalCLM (R y)) x)
    (hD : spinLocalLiftDomain (R x)) :
    ContDiffAt ℝ n (fun y => (spinMatrixRepresentation (spinLocalLift (R y)) : SpinMatrix)) x := by
  obtain ⟨h0, h1, h2⟩ := hD
  have hR1 := contDiffAt_spinFrameRemainder 0 hR h0
  have hR2 := contDiffAt_spinFrameRemainder 1 hR1 h1
  exact contDiffAt_spin_matrix_mul
    (contDiffAt_spin_matrix_mul (contDiffAt_spinFrameRotor_matrix 0 hR h0)
      (contDiffAt_spinFrameRotor_matrix 1 hR1 h1))
    (contDiffAt_spinFrameRotor_matrix 2 hR2 h2)

/-- Every point in the bisector domain has a neighborhood remaining in it,
for a smooth actual orthogonal-frame field. -/
theorem eventually_spinLocalLiftDomain {n : WithTop ℕ∞}
    {R : V → O4} {x : V}
    (hR : ContDiffAt ℝ n (fun y => orthogonalCLM (R y)) x)
    (hD : spinLocalLiftDomain (R x)) : ∀ᶠ y in nhds x, spinLocalLiftDomain (R y) := by
  obtain ⟨h0, h1, h2⟩ := hD
  have hR1 := contDiffAt_spinFrameRemainder 0 hR h0
  have hR2 := contDiffAt_spinFrameRemainder 1 hR1 h1
  have he0 : ∀ᶠ y in nhds x, e₄ 0 + R y (e₄ 0) ≠ 0 :=
    (contDiffAt_const.add (hR.clm_apply contDiffAt_const)).continuousAt.eventually_ne h0
  have he1 : ∀ᶠ y in nhds x, e₄ 1 + spinFrameRemainder (R y) 0 (e₄ 1) ≠ 0 :=
    (contDiffAt_const.add (hR1.clm_apply contDiffAt_const)).continuousAt.eventually_ne h1
  have he2 : ∀ᶠ y in nhds x, e₄ 2 +
      spinFrameRemainder (spinFrameRemainder (R y) 0) 1 (e₄ 2) ≠ 0 :=
    (contDiffAt_const.add (hR2.clm_apply contDiffAt_const)).continuousAt.eventually_ne h2
  filter_upwards [he0, he1, he2] with y hy0 hy1 hy2
  exact ⟨hy0, hy1, hy2⟩

/-- The bisector domain is open relative to any open region carrying a smooth frame field. -/
theorem isOpen_spinLocalLiftDomain {n : WithTop ℕ∞} {R : V → O4} {U : Set V}
    (hU : IsOpen U) (hR : ContDiffOn ℝ n (fun y => orthogonalCLM (R y)) U) :
    IsOpen (U ∩ {y | spinLocalLiftDomain (R y)}) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact Filter.inter_mem (hU.mem_nhds hx.1)
    (eventually_spinLocalLiftDomain ((hR x hx.1).contDiffAt (hU.mem_nhds hx.1)) hx.2)

/-- Near the identity frame, the explicit three-rotor formula is an actual
local lift with smooth canonical spinor matrices. -/
theorem spinLocalLift_near_one {n : WithTop ℕ∞} {R : V → O4} {U : Set V}
    (hU : IsOpen U) (hR : ContDiffOn ℝ n (fun y => orthogonalCLM (R y)) U)
    (hdet : ∀ y ∈ U, LinearMap.det (R y).toLinearMap = 1)
    (x : V) (hx : x ∈ U) (hRx : R x = 1) :
    ∃ W : Set V, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      (∀ y ∈ W, spinTangentIsometry (spinLocalLift (R y)) = R y) ∧
      ContDiffOn ℝ n (fun y => (spinMatrixRepresentation (spinLocalLift (R y)) : SpinMatrix)) W := by
  refine ⟨U ∩ {y | spinLocalLiftDomain (R y)}, isOpen_spinLocalLiftDomain hU hR,
    ⟨hx, by change spinLocalLiftDomain (R x); rw [hRx]; exact spinLocalLiftDomain_one⟩, Set.inter_subset_left, ?_, ?_⟩
  · intro y hy
    exact spinLocalLift_tangent (R y) (hdet y hy.1) hy.2
  · intro y hy
    exact (contDiffAt_spinLocalLift_matrix
      ((hR y hy.1).contDiffAt (hU.mem_nhds hy.1)) hy.2).contDiffWithinAt

/-- Local smooth lifting around an arbitrary positive frame, with a prescribed
actual spin lift at the center. Smoothness means the canonical matrix representation. -/
theorem exists_local_spin_lift_with_value {n : WithTop ℕ∞} {R : V → O4} {U : Set V}
    (hU : IsOpen U) (hR : ContDiffOn ℝ n (fun y => orthogonalCLM (R y)) U)
    (hdet : ∀ y ∈ U, LinearMap.det (R y).toLinearMap = 1)
    (x : V) (hx : x ∈ U) (s0 : CliffordSpin4) (hs0 : spinTangentIsometry s0 = R x) :
    ∃ (W : Set V) (s : V → CliffordSpin4), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      s x = s0 ∧ (∀ y ∈ W, spinTangentIsometry (s y) = R y) ∧
      ContDiffOn ℝ n (fun y => (spinMatrixRepresentation (s y) : SpinMatrix)) W := by
  let T : V → O4 := fun y => (spinTangentIsometry s0)⁻¹ * R y
  have hT : ContDiffOn ℝ n (fun y => orthogonalCLM (T y)) U := by
    intro y hy
    change ContDiffWithinAt ℝ n (fun z =>
      (orthogonalCLM (spinTangentIsometry s0)⁻¹).comp (orthogonalCLM (R z))) U y
    exact contDiffWithinAt_const.clm_comp (hR y hy)
  have hd0 : LinearMap.det ((spinTangentIsometry s0)⁻¹).toLinearMap = 1 := by
    rw [← map_inv]
    exact spinTangentIsometry_linearDet s0⁻¹
  have hTd : ∀ y ∈ U, LinearMap.det (T y).toLinearMap = 1 := by
    intro y hy
    change LinearMap.det ((spinTangentIsometry s0)⁻¹ * R y).toLinearMap = 1
    rw [orthogonal_det_mul, hd0, hdet y hy, one_mul]
  have hTx : T x = 1 := by simp [T, hs0]
  obtain ⟨W, hW, hxW, hWU, hWT, hWs⟩ := spinLocalLift_near_one hU hT hTd x hx hTx
  refine ⟨W, fun y => s0 * spinLocalLift (T y), hW, hxW, hWU, ?_, ?_, ?_⟩
  · simp [hTx]
  · intro y hy
    rw [map_mul, hWT y hy]
    change spinTangentIsometry s0 * ((spinTangentIsometry s0)⁻¹ * R y) = R y
    simp
  · intro y hy
    exact (contDiffAt_spin_matrix_mul contDiffAt_const
      ((hWs y hy).contDiffAt (hW.mem_nhds hy))).contDiffWithinAt

/-- Every smooth positive four-frame field has a genuine local spin lift around
each point. This is a constructive local statement, not global spin existence. -/
theorem exists_local_spin_lift {n : WithTop ℕ∞} {R : V → O4} {U : Set V}
    (hU : IsOpen U) (hR : ContDiffOn ℝ n (fun y => orthogonalCLM (R y)) U)
    (hdet : ∀ y ∈ U, LinearMap.det (R y).toLinearMap = 1)
    (x : V) (hx : x ∈ U) :
    ∃ (W : Set V) (s : V → CliffordSpin4), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      (∀ y ∈ W, spinTangentIsometry (s y) = R y) ∧
      ContDiffOn ℝ n (fun y => (spinMatrixRepresentation (s y) : SpinMatrix)) W := by
  obtain ⟨s0, hs0⟩ := spinTangentIsometry_surjective_positive (R x) (hdet x hx)
  obtain ⟨W, s, hW, hxW, hWU, _, hs, hsm⟩ :=
    exists_local_spin_lift_with_value hU hR hdet x hx s0 hs0
  exact ⟨W, s, hW, hxW, hWU, hs, hsm⟩

/-- A genuine local spin-c lift supplies both canonical regularity hypotheses
consumed by the proved moving-frame connection and Dirac covariance theorems. -/
theorem exists_local_spinC_lift {n : WithTop ℕ∞} {R : V → O4} {U : Set V}
    (hU : IsOpen U) (hR : ContDiffOn ℝ n (fun y => orthogonalCLM (R y)) U)
    (hdet : ∀ y ∈ U, LinearMap.det (R y).toLinearMap = 1)
    (x : V) (hx : x ∈ U) :
    ∃ (W : Set V) (g : V → CliffordSpinC4), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      (∀ y ∈ W, spinCTangentIsometry (g y) = R y) ∧
      (∀ y, spinCDeterminant (g y) = 1) ∧
      ContDiffOn ℝ n (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) W ∧
      ContDiffOn ℝ n (fun y => spinCTangentCLM (g y)) W := by
  obtain ⟨W, s, hW, hxW, hWU, hs, hsm⟩ := exists_local_spin_lift hU hR hdet x hx
  let g : V → CliffordSpinC4 := fun y => QuotientGroup.mk (s y, (1 : Circle))
  have hgm : ContDiffOn ℝ n (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) W := by
    simpa only [g, spinCMatrixRepresentation_mk, Circle.coe_one, one_smul] using hsm
  refine ⟨W, g, hW, hxW, hWU, ?_, ?_, hgm, ?_⟩
  · intro y hy
    simpa only [g, spinCTangentIsometry_mk] using hs y hy
  · intro y
    simp [g]
  · intro y hy
    exact (contDiffAt_spinCTangentCLM_of_matrix
      ((hgm y hy).contDiffAt (hW.mem_nhds hy))).contDiffWithinAt

end
end IndexTheory.Index.Spin4

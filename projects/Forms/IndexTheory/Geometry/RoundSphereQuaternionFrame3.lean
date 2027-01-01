import IndexTheory.Geometry.EtaEvenSpaceForms3
import IndexTheory.Tensor.ModelForms

/-!
# The quaternionic frame of the round three-sphere

Identify `ℝ⁴` with the quaternions. The vectors `e_i x` (`e_i = i, j, k`) at a point `x` of the
unit sphere are tangent and orthonormal; they are invariant under the right action
`x ↦ x u⁻¹` of the unit quaternions. The dual coframe `θ^i` is the pullback of the ambient
linear one-forms `Θ^i_y(v) = ⟪e_i y, v⟫`.
-/

noncomputable section

open Set Metric Bundle Manifold Module DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff Topology RealInnerProductSpace Quaternion

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance etaFrameFact : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- The quaternion units `i, j, k`. -/
def quatUnit : Fin 3 → ℍ := ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- Left multiplication by `e_i` on `E4 ≅ ℍ`, as a continuous linear map. -/
def quatUnitMul (i : Fin 3) : E4 →L[ℝ] E4 :=
  (Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv : ℍ →L[ℝ] E4).comp
    ((ContinuousLinearMap.mul ℝ ℍ (quatUnit i)).comp
      (Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv : E4 →L[ℝ] ℍ))

theorem quatUnitMul_apply (i : Fin 3) (y : E4) :
    quatUnitMul i y = Quaternion.linearIsometryEquivTuple
      (quatUnit i * Quaternion.linearIsometryEquivTuple.symm y) := rfl

private theorem inner_tuple (a b : ℍ) :
    ⟪Quaternion.linearIsometryEquivTuple a, Quaternion.linearIsometryEquivTuple b⟫ =
      (a * star b).re := by
  rw [LinearIsometryEquiv.inner_map_map, Quaternion.inner_def]

/-- The frame vectors are orthonormal (up to `|y|²`). -/
theorem inner_quatUnitMul (i j : Fin 3) (y : E4) :
    ⟪quatUnitMul i y, quatUnitMul j y⟫ = if i = j then ⟪y, y⟫ else 0 := by
  rw [quatUnitMul_apply, quatUnitMul_apply, inner_tuple]
  conv_rhs => rw [← Quaternion.linearIsometryEquivTuple.apply_symm_apply y, inner_tuple]
  set q := Quaternion.linearIsometryEquivTuple.symm y
  fin_cases i <;> fin_cases j <;>
    simp [quatUnit] <;> ring

/-- The frame vectors are orthogonal to the position vector. -/
theorem inner_self_quatUnitMul (i : Fin 3) (y : E4) : ⟪y, quatUnitMul i y⟫ = 0 := by
  rw [quatUnitMul_apply]
  conv_lhs => rw [← Quaternion.linearIsometryEquivTuple.apply_symm_apply y]
  rw [inner_tuple]
  set q := Quaternion.linearIsometryEquivTuple.symm y
  fin_cases i <;> simp [quatUnit] <;> ring

/-- Products of the frame vectors: `⟪e_i e_j y, e_k y⟫ = ε`-type structure constants times
`|y|²`. -/
theorem inner_quatUnitMul_mul (i j k : Fin 3) (y : E4) :
    ⟪quatUnitMul i (quatUnitMul j y), quatUnitMul k y⟫ =
      (quatUnit i * quatUnit j * star (quatUnit k)).re * ⟪y, y⟫ := by
  rw [quatUnitMul_apply, quatUnitMul_apply, quatUnitMul_apply,
    LinearIsometryEquiv.symm_apply_apply, inner_tuple]
  conv_rhs => rw [← Quaternion.linearIsometryEquivTuple.apply_symm_apply y, inner_tuple]
  set q := Quaternion.linearIsometryEquivTuple.symm y
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [quatUnit] <;> ring

theorem quatUnitMul_mem_range (i : Fin 3) (x : S3) :
    quatUnitMul i x ∈ (mvfderiv (𝓡 3) ((↑) : S3 → E4) x).range := by
  rw [range_mvfderiv_subtypeVal]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_self_quatUnitMul i x)

/-- The frame vector `e_i x` as a tangent vector of the sphere. -/
def sphereFrame (i : Fin 3) (x : S3) : TangentSpace (𝓡 3) x :=
  (quatUnitMul_mem_range i x).choose

theorem mvfderiv_sphereFrame (i : Fin 3) (x : S3) :
    mvfderiv (𝓡 3) ((↑) : S3 → E4) x (sphereFrame i x) = quatUnitMul i x :=
  (quatUnitMul_mem_range i x).choose_spec

private theorem inner_coe_sphere (x : S3) : ⟪(x : E4), (x : E4)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]

/-- The frame is orthonormal for the round metric. -/
theorem roundMetric_sphereFrame (x : S3) (i j : Fin 3) :
    (roundMetric (E := E4) (n := 3)).inner x (sphereFrame i x) (sphereFrame j x) =
      if i = j then 1 else 0 := by
  change roundInner (n := 3) x (sphereFrame i x) (sphereFrame j x) = _
  rw [roundInner_apply]
  change ⟪mvfderiv (𝓡 3) ((↑) : S3 → E4) x (sphereFrame i x),
    mvfderiv (𝓡 3) ((↑) : S3 → E4) x (sphereFrame j x)⟫ = _
  rw [mvfderiv_sphereFrame, mvfderiv_sphereFrame, inner_quatUnitMul, inner_coe_sphere]

theorem linearIndependent_sphereFrame (x : S3) :
    LinearIndependent ℝ (fun i => sphereFrame i x) := by
  have h : LinearIndependent ℝ (fun i => quatUnitMul i (x : E4)) := by
    refine (Orthonormal.linearIndependent ?_)
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_quatUnitMul, inner_coe_sphere]
  have h' : (fun i => quatUnitMul i (x : E4)) =
      ((mvfderiv (𝓡 3) ((↑) : S3 → E4) x : TangentSpace (𝓡 3) x →L[ℝ] E4) :
        TangentSpace (𝓡 3) x →ₗ[ℝ] E4) ∘ (fun i => sphereFrame i x) := by
    funext i
    exact (mvfderiv_sphereFrame i x).symm
  rw [h'] at h
  exact h.of_comp _

/-- The quaternionic frame as a basis of the tangent space. -/
def sphereFrameBasis (x : S3) : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_sphereFrame x)
    (by
      change Fintype.card (Fin 3) = finrank ℝ (EuclideanSpace ℝ (Fin 3))
      simp)

@[simp] theorem sphereFrameBasis_apply (x : S3) (i : Fin 3) :
    sphereFrameBasis x i = sphereFrame i x := by
  simp [sphereFrameBasis]


/-! ### Orientation -/

private theorem fromTangentSpace_mfderiv_coe (x : S3) (v : TangentSpace (𝓡 3) x) :
    NormedSpace.fromTangentSpace (x : E4)
      (mfderiv (𝓡 3) (𝓡 4) (fun y : S3 => (y : E4)) x v) =
      mvfderiv (𝓡 3) ((↑) : S3 → E4) x v := rfl

private theorem tuple_ofLp (a : ℍ) :
    (Quaternion.linearIsometryEquivTuple a).ofLp = ![a.re, a.imI, a.imJ, a.imK] := rfl

/-- The quaternionic frame is positively oriented: with the outward normal first, the frame
`(x, e₁x, e₂x, e₃x)` has determinant `|x|⁴ = 1`. -/
theorem sphereOutwardDeterminant_sphereFrameBasis (x : S3) :
    sphereOutwardDeterminant 3 x (sphereFrameBasis x) = 1 := by
  unfold sphereOutwardDeterminant
  have hcol : (fun k => NormedSpace.fromTangentSpace (x : E4)
      (mfderiv (𝓡 3) (𝓡 4) (fun y : S3 => (y : E4)) x (sphereFrameBasis x k))) =
      fun k => quatUnitMul k (x : E4) := by
    funext k
    rw [sphereFrameBasis_apply, fromTangentSpace_mfderiv_coe]
    exact mvfderiv_sphereFrame k x
  rw [hcol]
  have hfun : (fun j : Fin (3 + 1) => Fin.cases (motive := fun _ => E4) (x : E4)
      (fun k => quatUnitMul k (x : E4)) j) =
      ![(x : E4), quatUnitMul 0 x, quatUnitMul 1 x, quatUnitMul 2 x] := by
    funext j
    fin_cases j <;> rfl
  set q := Quaternion.linearIsometryEquivTuple.symm (x : E4) with hq
  have hx : (x : E4) = Quaternion.linearIsometryEquivTuple q :=
    (Quaternion.linearIsometryEquivTuple.apply_symm_apply _).symm
  have hM : (fun i j : Fin (3 + 1) => (Fin.cases (motive := fun _ => E4) (x : E4)
      (fun k => quatUnitMul k (x : E4)) j).ofLp i) =
      SphericalCotangentDefect.rightConjMulMatrix (star q) := by
    ext i j
    have hj := congrFun hfun j
    rw [hj]
    fin_cases i <;> fin_cases j <;>
      simp [SphericalCotangentDefect.rightConjMulMatrix, quatUnitMul_apply,
        quatUnit, hx]
  have hn : Quaternion.normSq q = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hq, LinearIsometryEquiv.norm_map,
      norm_eq_of_mem_sphere x, one_mul]
  erw [hM]
  rw [SphericalCotangentDefect.det_rightConjMulMatrix, Quaternion.normSq_star, hn, one_pow]

theorem sphereFrameBasis_orientation (x : S3) :
    (sphereFrameBasis x).orientation = (sphereOrientation 3 (by decide)).orientation x :=
  (sphereOrientation_characterization 3 (by decide) x _).mpr
    (by rw [sphereOutwardDeterminant_sphereFrameBasis]; exact one_pos)

/-! ### The coframe -/

/-- The coefficients of the ambient one-form `Θ^i_y = ⟪e_i y, ·⟫`, as a linear map. -/
def quatCoformCoeff (i : Fin 3) : E4 →ₗ[ℝ] (E4 [⋀^Fin 1]→L[ℝ] ℝ) where
  toFun y := ContinuousAlternatingMap.ofSubsingleton ℝ E4 ℝ (0 : Fin 1)
    (innerSL ℝ (quatUnitMul i y))
  map_add' a b := by
    ext v
    simp
  map_smul' c a := by
    ext v
    simp

/-- The coefficients of `Θ^i` as a continuous linear map. -/
def quatCoformCLM (i : Fin 3) : E4 →L[ℝ] (E4 [⋀^Fin 1]→L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap (quatCoformCoeff i)

/-- The ambient one-form `Θ^i_y(v) = ⟪e_i y, v⟫` on `ℝ⁴`. -/
def quatCoform (i : Fin 3) : DifferentialForm 𝓘(ℝ, E4) E4 1 :=
  DifferentialForm.ofContDiff (quatCoformCLM i) (quatCoformCLM i).contDiff

theorem quatCoform_apply (i : Fin 3) (y : E4) (v : Fin 1 → E4) :
    quatCoform i y v = ⟪quatUnitMul i y, v 0⟫ := rfl

/-- The coframe `θ^i` of the sphere dual to the quaternionic frame. -/
def sphereCoframe (i : Fin 3) : DifferentialForm (𝓡 3) S3 1 :=
  DifferentialForm.pullback ((↑) : S3 → E4) contMDiff_coe_sphere (quatCoform i)

theorem sphereCoframe_apply (i : Fin 3) (x : S3) (v : Fin 1 → TangentSpace (𝓡 3) x) :
    sphereCoframe i x v = ⟪quatUnitMul i x, mvfderiv (𝓡 3) ((↑) : S3 → E4) x (v 0)⟫ := rfl

theorem sphereCoframe_sphereFrame (i j : Fin 3) (x : S3) :
    sphereCoframe i x ![sphereFrame j x] = if i = j then 1 else 0 := by
  rw [sphereCoframe_apply]
  simp only [Matrix.cons_val_zero]
  rw [mvfderiv_sphereFrame, inner_quatUnitMul, inner_coe_sphere]

/-! ### The structure equation -/

private theorem fderiv_inner_quatUnitMul (i : Fin 3) (c y : E4) :
    fderiv ℝ (fun z : E4 => ⟪quatUnitMul i z, c⟫) y =
      (innerSL ℝ c).comp (quatUnitMul i) := by
  have h : (fun z : E4 => ⟪quatUnitMul i z, c⟫) = (innerSL ℝ c).comp (quatUnitMul i) := by
    funext z
    simp [real_inner_comm]
  rw [h]
  exact ContinuousLinearMap.fderiv _

private theorem extDeriv_quatCoformCLM (i : Fin 3) (y : E4) (v : Fin 2 → E4) :
    extDeriv (⇑(quatCoformCLM i)) y v =
      ⟪quatUnitMul i (v 0), v 1⟫ - ⟪quatUnitMul i (v 1), v 0⟫ := by
  rw [extDeriv_apply ((quatCoformCLM i).differentiableAt)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  have h : ∀ w : Fin 1 → E4, (fun z => (quatCoformCLM i z) w) =
      fun z : E4 => ⟪quatUnitMul i z, w 0⟫ := fun w => rfl
  rw [h, h, fderiv_inner_quatUnitMul, fderiv_inner_quatUnitMul,
    show Fin.removeNth 0 v 0 = v 1 from rfl,
    show (Fin.succ 0 : Fin 2).removeNth v 0 = v 0 from rfl]
  simp [real_inner_comm, sub_eq_add_neg]

/-- `dΘ^i_y(v₀, v₁) = ⟪e_i v₀, v₁⟫ - ⟪e_i v₁, v₀⟫`. -/
theorem exteriorDerivative_quatCoform_apply (i : Fin 3) (y : E4) (v : Fin 2 → E4) :
    exteriorDerivative (quatCoform i) y v =
      ⟪quatUnitMul i (v 0), v 1⟫ - ⟪quatUnitMul i (v 1), v 0⟫ := by
  rw [quatCoform, DifferentialForm.exteriorDerivative_ofContDiff_apply]
  exact extDeriv_quatCoformCLM i y v

/-- **Structure equation** of the quaternionic coframe: `dθ^r(e_{s+1}, e_{s+2}) = 2 δ_{rs}`,
i.e. `dθ^r = 2 θ^{r+1} ∧ θ^{r+2}`. -/
theorem exteriorDerivative_sphereCoframe_frame (r s : Fin 3) (x : S3) :
    exteriorDerivative (sphereCoframe r) x ![sphereFrame (s + 1) x, sphereFrame (s + 2) x] =
      if r = s then 2 else 0 := by
  rw [sphereCoframe, ← DifferentialForm.exteriorDerivative_pullback,
    DifferentialForm.pullback_apply]
  change exteriorDerivative (quatCoform r) (x : E4)
    (fun m => mvfderiv (𝓡 3) ((↑) : S3 → E4) x
      (![sphereFrame (s + 1) x, sphereFrame (s + 2) x] m)) = _
  rw [exteriorDerivative_quatCoform_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mvfderiv_sphereFrame]
  rw [inner_quatUnitMul_mul, inner_quatUnitMul_mul, inner_coe_sphere]
  fin_cases r <;> fin_cases s <;> simp [quatUnit] <;> norm_num


/-! ### The star of `dθ` and the first eigenforms of `B` -/

/-- A one-covector is determined by its values on a basis. -/
theorem oneCovector_ext_basis {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {ι : Type*} (b : Module.Basis ι ℝ V) {A B : V [⋀^Fin 1]→L[ℝ] ℝ}
    (h : ∀ s, A ![b s] = B ![b s]) : A = B := by
  rw [← (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)).apply_symm_apply A,
    ← (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)).apply_symm_apply B]
  congr 1
  apply ContinuousLinearMap.coe_injective
  refine b.ext fun s => ?_
  change A (fun _ => b s) = B (fun _ => b s)
  have hs : (fun _ : Fin 1 => b s) = ![b s] := by
    funext m
    fin_cases m
    rfl
  rw [hs]
  exact h s

/-- `⋆ dθ^r = 2 θ^r` on the round sphere (outward orientation). -/
theorem metricHodgeStar3Two_exteriorDerivative_sphereCoframe (r : Fin 3) :
    metricHodgeStar3Two (roundMetric (E := E4) (n := 3)) (sphereOrientation 3 (by decide))
      (exteriorDerivative (sphereCoframe r)) = (2 : ℝ) • sphereCoframe r := by
  apply ContMDiffSection.ext
  intro x
  rw [metricHodgeStar3Two_apply]
  refine oneCovector_ext_basis (sphereFrameBasis x) fun s => ?_
  have hb : ∀ i j, (roundMetric (E := E4) (n := 3)).inner x (sphereFrameBasis x i)
      (sphereFrameBasis x j) = if i = j then 1 else 0 := by
    intro i j
    rw [sphereFrameBasis_apply, sphereFrameBasis_apply, roundMetric_sphereFrame]
  rw [metricHodgeStarAt_two_basis _ _ x _ (sphereFrameBasis x) hb
    (sphereFrameBasis_orientation x) s]
  simp only [sphereFrameBasis_apply]
  rw [exteriorDerivative_sphereCoframe_frame, DifferentialForm.smul_apply,
    ContinuousAlternatingMap.smul_apply, sphereCoframe_sphereFrame]
  split_ifs <;> norm_num

/-- **First eigenforms of `B` on the round `S³`.** `B(0, dθ^r) = 2 (0, dθ^r)`. -/
theorem evenSignatureOperator3_exteriorDerivative_sphereCoframe (r : Fin 3) :
    evenSignatureOperator3 (roundMetric (E := E4) (n := 3)) (sphereOrientation 3 (by decide))
      (0, exteriorDerivative (sphereCoframe r)) =
      (2 : ℝ) • ((0 : DifferentialForm (𝓡 3) S3 0), exteriorDerivative (sphereCoframe r)) := by
  rw [evenSignatureOperator3_apply, exteriorDerivative_sq,
    metricHodgeStar3Two_exteriorDerivative_sphereCoframe]
  have h0 : exteriorDerivative (0 : DifferentialForm (𝓡 3) S3 0) = 0 :=
    (exteriorDerivativeLinearMap (IM := 𝓡 3) (M := S3) 0).map_zero
  have hs : exteriorDerivative ((2 : ℝ) • sphereCoframe r) =
      (2 : ℝ) • exteriorDerivative (sphereCoframe r) :=
    (exteriorDerivativeLinearMap (IM := 𝓡 3) (M := S3) 1).map_smul 2 _
  rw [h0, hs, _root_.map_zero, _root_.map_zero, neg_zero, zero_add, Prod.smul_mk, smul_zero]


/-! ### Invariance under the right action -/

/-- The coframe is invariant under every linear isometry commuting with the left
multiplications by `i, j, k` (e.g. the right action `x ↦ x u⁻¹`). -/
theorem pullback_sphereCoframe_of_commute (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR : ∀ r y, quatUnitMul r (R y) = R (quatUnitMul r y)) (r : Fin 3) :
    DifferentialForm.pullback (sphereDiffeo (n := 3) R) (sphereDiffeo (n := 3) R).contMDiff
      (sphereCoframe r) = sphereCoframe r := by
  apply ContMDiffSection.ext
  intro x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [DifferentialForm.pullback_apply]
  change sphereCoframe r (sphereDiffeo (n := 3) R x)
    (fun m => mfderiv (𝓡 3) (𝓡 3) (sphereDiffeo (n := 3) R) x (v m)) = sphereCoframe r x v
  rw [sphereCoframe_apply, sphereCoframe_apply]
  have hd : mvfderiv (𝓡 3) ((↑) : S3 → E4) (sphereDiffeo (n := 3) R x)
      (mfderiv (𝓡 3) (𝓡 3) (sphereDiffeo (n := 3) R) x (v 0)) =
      R (mvfderiv (𝓡 3) ((↑) : S3 → E4) x (v 0)) :=
    mfderiv_incl_sphereDiffeo R x (v 0)
  rw [hd, sphereDiffeo_coe, hR, LinearIsometryEquiv.inner_map_map]

/-- Left multiplication by `e_r` commutes with the right action of the unit quaternions. -/
theorem quatUnitMul_quaternionRightAction (u : unitary ℍ) (r : Fin 3) (y : E4) :
    quatUnitMul r (SphericalCotangentDefect.quaternionRightAction u y) =
      SphericalCotangentDefect.quaternionRightAction u (quatUnitMul r y) := by
  change Quaternion.linearIsometryEquivTuple (quatUnit r * Quaternion.linearIsometryEquivTuple.symm
      (Quaternion.linearIsometryEquivTuple (Quaternion.linearIsometryEquivTuple.symm y *
        star (u : ℍ)))) =
    Quaternion.linearIsometryEquivTuple (Quaternion.linearIsometryEquivTuple.symm
      (Quaternion.linearIsometryEquivTuple (quatUnit r * Quaternion.linearIsometryEquivTuple.symm y))
        * star (u : ℍ))
  rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, mul_assoc]

/-- **The coframe is invariant under the right action** `x ↦ x u⁻¹` of the unit quaternions
(the chiral action of the CFSZ space forms). -/
theorem pullback_sphereCoframe_quaternionRightAction (u : unitary ℍ) (r : Fin 3) :
    DifferentialForm.pullback (sphereDiffeo (n := 3) (SphericalCotangentDefect.quaternionRightAction u))
      (sphereDiffeo (n := 3) (SphericalCotangentDefect.quaternionRightAction u)).contMDiff
      (sphereCoframe r) = sphereCoframe r :=
  pullback_sphereCoframe_of_commute _ (fun r y => quatUnitMul_quaternionRightAction u r y) r

/-- The eigenforms `dθ^r` are invariant under the right action. -/
theorem pullback_exteriorDerivative_sphereCoframe_quaternionRightAction (u : unitary ℍ)
    (r : Fin 3) :
    DifferentialForm.pullback (sphereDiffeo (n := 3) (SphericalCotangentDefect.quaternionRightAction u))
      (sphereDiffeo (n := 3) (SphericalCotangentDefect.quaternionRightAction u)).contMDiff
      (exteriorDerivative (sphereCoframe r)) = exteriorDerivative (sphereCoframe r) := by
  rw [DifferentialForm.exteriorDerivative_pullback,
    pullback_sphereCoframe_quaternionRightAction]


/-! ### `B` in quaternionic frame coordinates -/

/-- Right multiplication by a frame unit is skew: `⟪e_r a, b⟫ = -⟪a, e_r b⟫`. -/
theorem inner_quatUnitMul_left (r : Fin 3) (a b : E4) :
    ⟪quatUnitMul r a, b⟫ = -⟪a, quatUnitMul r b⟫ := by
  rw [quatUnitMul_apply, quatUnitMul_apply]
  conv_lhs => rw [← Quaternion.linearIsometryEquivTuple.apply_symm_apply b]
  conv_rhs => rw [← Quaternion.linearIsometryEquivTuple.apply_symm_apply a]
  rw [inner_tuple, inner_tuple]
  set p := Quaternion.linearIsometryEquivTuple.symm a
  set q := Quaternion.linearIsometryEquivTuple.symm b
  fin_cases r <;> simp [quatUnit] <;> ring

/-- The constant ambient two-covector `Ψ^r(v₀, v₁) = ⟪e_r v₀, v₁⟫ = ½ dΘ^r`. -/
def quatTwoCovector (r : Fin 3) : E4 [⋀^Fin 2]→L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (exteriorDerivative (quatCoform r) 0 : E4 [⋀^Fin 2]→L[ℝ] ℝ)

theorem quatTwoCovector_apply (r : Fin 3) (v : Fin 2 → E4) :
    quatTwoCovector r v = ⟪quatUnitMul r (v 0), v 1⟫ := by
  change (1 / 2 : ℝ) • (exteriorDerivative (quatCoform r) 0 v) = _
  rw [exteriorDerivative_quatCoform_apply, inner_quatUnitMul_left r (v 1), real_inner_comm (v 1)]
  rw [smul_eq_mul]
  ring

/-- The derivative of an ambient function along the frame field `y ↦ e_r y`. -/
def quatDeriv (r : Fin 3) (H : E4 → ℝ) (y : E4) : ℝ :=
  fderiv ℝ H y (quatUnitMul r y)

theorem contDiff_quatDeriv (r : Fin 3) {H : E4 → ℝ} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (quatDeriv r H) :=
  (hH.fderiv_right (m := ∞) le_rfl).clm_apply (quatUnitMul r).contDiff

/-- Ambient `0`-form with coefficient `F`. -/
def ambZeroForm (F : E4 → ℝ) (hF : ContDiff ℝ ∞ F) : DifferentialForm 𝓘(ℝ, E4) E4 0 :=
  DifferentialForm.ofContDiff
    (fun y => F y • ContinuousAlternatingMap.constOfIsEmpty ℝ E4 (Fin 0) (1 : ℝ))
    (hF.smul contDiff_const)

/-- Ambient `1`-form `Σ_r G_r Θ^r`. -/
def ambOneForm (G : Fin 3 → E4 → ℝ) (hG : ∀ r, ContDiff ℝ ∞ (G r)) :
    DifferentialForm 𝓘(ℝ, E4) E4 1 :=
  DifferentialForm.ofContDiff (fun y => ∑ r, G r y • quatCoformCLM r y)
    (ContDiff.sum fun r _ => (hG r).smul (quatCoformCLM r).contDiff)

/-- Ambient `2`-form `Σ_r G_r Ψ^r`. -/
def ambTwoForm (G : Fin 3 → E4 → ℝ) (hG : ∀ r, ContDiff ℝ ∞ (G r)) :
    DifferentialForm 𝓘(ℝ, E4) E4 2 :=
  DifferentialForm.ofContDiff (fun y => ∑ r, G r y • quatTwoCovector r)
    (ContDiff.sum fun r _ => (hG r).smul contDiff_const)

/-- The even form `(F, Σ_r G_r θ^{r+1} ∧ θ^{r+2})` on the round sphere, from ambient
coefficients `F, G_r`. -/
def sphereEvenForm (F : E4 → ℝ) (hF : ContDiff ℝ ∞ F) (G : Fin 3 → E4 → ℝ)
    (hG : ∀ r, ContDiff ℝ ∞ (G r)) : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2 :=
  (DifferentialForm.pullback ((↑) : S3 → E4) contMDiff_coe_sphere (ambZeroForm F hF),
    DifferentialForm.pullback ((↑) : S3 → E4) contMDiff_coe_sphere (ambTwoForm G hG))

private theorem pullback_coe_apply {k : ℕ} (α : DifferentialForm 𝓘(ℝ, E4) E4 k) (x : S3)
    (v : Fin k → TangentSpace (𝓡 3) x) :
    DifferentialForm.pullback ((↑) : S3 → E4) contMDiff_coe_sphere α x v =
      α x (fun m => mvfderiv (𝓡 3) ((↑) : S3 → E4) x (v m)) := rfl

private theorem frame_two (x : S3) (a b : Fin 3) :
    (fun m => mvfderiv (𝓡 3) ((↑) : S3 → E4) x (![sphereFrame a x, sphereFrame b x] m)) =
      ![quatUnitMul a x, quatUnitMul b x] := by
  funext m
  fin_cases m <;> simp [mvfderiv_sphereFrame]

private theorem frame_one (x : S3) (a : Fin 3) :
    (fun m => mvfderiv (𝓡 3) ((↑) : S3 → E4) x (![sphereFrame a x] m)) =
      ![quatUnitMul a x] := by
  funext m
  fin_cases m
  simp [mvfderiv_sphereFrame]

private theorem frame_three (x : S3) :
    (fun m => mvfderiv (𝓡 3) ((↑) : S3 → E4) x
      (![sphereFrame 0 x, sphereFrame 1 x, sphereFrame 2 x] m)) =
      ![quatUnitMul 0 x, quatUnitMul 1 x, quatUnitMul 2 x] := by
  funext m
  fin_cases m <;> simp [mvfderiv_sphereFrame]

/-- Frame constants: `⟪e_r x, e_a x⟫ = δ_{ra}` on the sphere. -/
theorem inner_frame (r a : Fin 3) (x : S3) :
    ⟪quatUnitMul r (x : E4), quatUnitMul a x⟫ = if r = a then 1 else 0 := by
  rw [inner_quatUnitMul, inner_coe_sphere]

/-- Frame constants: `⟪e_r e_a x, e_b x⟫ = Re(e_r e_a ē_b)` on the sphere. -/
theorem inner_frame2 (r a b : Fin 3) (x : S3) :
    ⟪quatUnitMul r (quatUnitMul a (x : E4)), quatUnitMul b x⟫ =
      (quatUnit r * quatUnit a * star (quatUnit b)).re := by
  rw [inner_quatUnitMul_mul, inner_coe_sphere, mul_one]


/-! #### Two-covectors in dimension three -/

theorem twoCovector_swap {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (A : V [⋀^Fin 2]→L[ℝ] ℝ) (u w : V) : A ![u, w] = -A ![w, u] := by
  have h := A.toAlternatingMap.map_swap ![w, u] (i := (0 : Fin 2)) (j := 1) (by decide)
  have he : (![w, u] ∘ Equiv.swap (0 : Fin 2) 1) = ![u, w] := by
    funext m
    fin_cases m <;> rfl
  rw [he] at h
  exact h

/-- A two-covector on a three-dimensional space is determined by its values on the cyclic
pairs `(b (s+1), b (s+2))` of a basis. -/
theorem twoCovector_ext_cyclic {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (b : Module.Basis (Fin 3) ℝ V) {A B : V [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ s : Fin 3, A ![b (s + 1), b (s + 2)] = B ![b (s + 1), b (s + 2)]) : A = B := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Fin.isValue, Fin.reduceAdd] at h0 h1 h2
  have key : ∀ a c : Fin 3, a ≠ c → A ![b a, b c] = B ![b a, b c] := by
    intro a c hac
    fin_cases a <;> fin_cases c <;> simp at hac
    · exact h2
    · rw [twoCovector_swap A, twoCovector_swap B]
      exact congrArg _ h1
    · rw [twoCovector_swap A, twoCovector_swap B]
      exact congrArg _ h2
    · exact h0
    · exact h1
    · rw [twoCovector_swap A, twoCovector_swap B]
      exact congrArg _ h0
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine b.ext_alternating fun v hv => ?_
  have hv' : (fun i => b (v i)) = ![b (v 0), b (v 1)] := by
    funext i
    fin_cases i <;> rfl
  change A (fun i => b (v i)) = B (fun i => b (v i))
  rw [hv']
  exact key _ _ (fun he => absurd (hv he) (by decide))

/-! #### Pointwise values of the frame-coordinate forms -/

theorem pullback_ambZeroForm_apply (F : E4 → ℝ) (hF : ContDiff ℝ ∞ F) (x : S3)
    (v : Fin 0 → TangentSpace (𝓡 3) x) :
    DifferentialForm.pullback ((↑) : S3 → E4) contMDiff_coe_sphere (ambZeroForm F hF) x v =
      F x := by
  rw [pullback_coe_apply]
  change (F x • ContinuousAlternatingMap.constOfIsEmpty ℝ E4 (Fin 0) (1 : ℝ)) _ = F x
  simp

theorem pullback_ambTwoForm_frame (G : Fin 3 → E4 → ℝ) (hG : ∀ r, ContDiff ℝ ∞ (G r))
    (x : S3) (a c : Fin 3) :
    DifferentialForm.pullback ((↑) : S3 → E4) contMDiff_coe_sphere (ambTwoForm G hG) x
      ![sphereFrame a x, sphereFrame c x] =
      ∑ r, G r x * (quatUnit r * quatUnit a * star (quatUnit c)).re := by
  rw [pullback_coe_apply, frame_two]
  change (∑ r, G r x • quatTwoCovector r) ![quatUnitMul a x, quatUnitMul c x] = _
  rw [ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ContinuousAlternatingMap.smul_apply, quatTwoCovector_apply, smul_eq_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [inner_frame2]

theorem pullback_ambOneForm_frame (G : Fin 3 → E4 → ℝ) (hG : ∀ r, ContDiff ℝ ∞ (G r))
    (x : S3) (a : Fin 3) :
    DifferentialForm.pullback ((↑) : S3 → E4) contMDiff_coe_sphere (ambOneForm G hG) x
      ![sphereFrame a x] = G a x := by
  rw [pullback_coe_apply, frame_one]
  change (∑ r, G r x • quatCoformCLM r x) ![quatUnitMul a x] = _
  rw [ContinuousAlternatingMap.sum_apply]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  change ∑ r, G r x * ⟪quatUnitMul r (x : E4), ![quatUnitMul a (x : E4)] 0⟫ = _
  simp only [Matrix.cons_val_zero, inner_frame, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]


/-! #### Exterior derivatives of the ambient forms -/

private theorem hasFDerivAt_inner_quatUnitMul (r : Fin 3) (c y : E4) :
    HasFDerivAt (fun z : E4 => ⟪quatUnitMul r z, c⟫) ((innerSL ℝ c).comp (quatUnitMul r)) y := by
  have h : (fun z : E4 => ⟪quatUnitMul r z, c⟫) = (innerSL ℝ c).comp (quatUnitMul r) := by
    funext z
    simp [real_inner_comm]
  rw [h]
  exact ContinuousLinearMap.hasFDerivAt _

private theorem extDeriv_ambZero (F : E4 → ℝ) (hF : ContDiff ℝ ∞ F) (y : E4) (v : Fin 1 → E4) :
    extDeriv (fun y => F y • ContinuousAlternatingMap.constOfIsEmpty ℝ E4 (Fin 0) (1 : ℝ)) y v =
      fderiv ℝ F y (v 0) := by
  rw [extDeriv_apply ((hF.smul contDiff_const).differentiable (by simp)).differentiableAt]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  have h : (fun z => (F z • ContinuousAlternatingMap.constOfIsEmpty ℝ E4 (Fin 0) (1 : ℝ))
      (Fin.removeNth 0 v)) = F := by
    funext z
    simp
  rw [h]
  simp

private theorem extDeriv_ambOne (G : Fin 3 → E4 → ℝ) (hG : ∀ r, ContDiff ℝ ∞ (G r)) (y : E4)
    (v : Fin 2 → E4) :
    extDeriv (fun y => ∑ r, G r y • quatCoformCLM r y) y v =
      (∑ r, (G r y * ⟪quatUnitMul r (v 0), v 1⟫ + ⟪quatUnitMul r y, v 1⟫ * fderiv ℝ (G r) y (v 0)))
      - ∑ r, (G r y * ⟪quatUnitMul r (v 1), v 0⟫ +
          ⟪quatUnitMul r y, v 0⟫ * fderiv ℝ (G r) y (v 1)) := by
  have hdiff : DifferentiableAt ℝ (fun y => ∑ r, G r y • quatCoformCLM r y) y :=
    DifferentiableAt.fun_sum fun r _ =>
      ((hG r).differentiable (by simp) y).smul (quatCoformCLM r).differentiableAt
  rw [extDeriv_apply hdiff, Fin.sum_univ_two]
  have h : ∀ w : Fin 1 → E4, (fun z => (∑ r, G r z • quatCoformCLM r z) w) =
      fun z => ∑ r, G r z * ⟪quatUnitMul r z, w 0⟫ := by
    intro w
    funext z
    rw [ContinuousAlternatingMap.sum_apply]
    rfl
  have hd : ∀ c : E4, HasFDerivAt (fun z => ∑ r, G r z * ⟪quatUnitMul r z, c⟫)
      (∑ r, (G r y • (innerSL ℝ c).comp (quatUnitMul r) +
        ⟪quatUnitMul r y, c⟫ • fderiv ℝ (G r) y)) y := by
    intro c
    refine HasFDerivAt.fun_sum fun r _ => ?_
    exact (((hG r).differentiable (by simp)) y).hasFDerivAt.mul
      (hasFDerivAt_inner_quatUnitMul r c y)
  rw [h, h, (hd _).fderiv, (hd _).fderiv,
    show Fin.removeNth 0 v 0 = v 1 from rfl,
    show (1 : Fin 2).removeNth v 0 = v 0 from rfl]
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply, smul_eq_mul,
    Fin.val_zero, pow_zero]
  rw [show ((1 : Fin 2) : ℕ) = 1 from rfl, pow_one]
  simp only [real_inner_comm (v 1), real_inner_comm (v 0)]
  ring

private theorem extDeriv_ambTwo (G : Fin 3 → E4 → ℝ) (hG : ∀ r, ContDiff ℝ ∞ (G r)) (y : E4)
    (v : Fin 3 → E4) :
    extDeriv (fun y => ∑ r, G r y • quatTwoCovector r) y v =
      ∑ m : Fin 3, (-1 : ℝ) ^ m.val *
        ∑ r, fderiv ℝ (G r) y (v m) * quatTwoCovector r (m.removeNth v) := by
  rw [extDeriv_apply ((ContDiff.sum fun r _ => (hG r).smul contDiff_const).differentiable
    (by simp)).differentiableAt]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : (fun z => (∑ r, G r z • quatTwoCovector r) (m.removeNth v)) =
      fun z => ∑ r, G r z * quatTwoCovector r (m.removeNth v) := by
    funext z
    rw [ContinuousAlternatingMap.sum_apply]
    rfl
  have hd : HasFDerivAt (fun z => ∑ r, G r z * quatTwoCovector r (m.removeNth v))
      (∑ r, quatTwoCovector r (m.removeNth v) • fderiv ℝ (G r) y) y := by
    refine HasFDerivAt.fun_sum fun r _ => ?_
    exact (((hG r).differentiable (by simp)) y).hasFDerivAt.mul_const _
  rw [h, hd.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
    smul_eq_mul]
  rw [zsmul_eq_mul]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  ring


/-! #### `B` on frame-coordinate forms -/

theorem sphereFrameBasis_orthonormal (x : S3) (i j : Fin 3) :
    (roundMetric (E := E4) (n := 3)).inner x (sphereFrameBasis x i) (sphereFrameBasis x j) =
      if i = j then 1 else 0 := by
  rw [sphereFrameBasis_apply, sphereFrameBasis_apply, roundMetric_sphereFrame]

/-- `⋆(Σ_r G_r Ψ^r) = Σ_r G_r θ^r` on the sphere. -/
theorem metricHodgeStar3Two_pullback_ambTwoForm (G : Fin 3 → E4 → ℝ)
    (hG : ∀ r, ContDiff ℝ ∞ (G r)) :
    metricHodgeStar3Two (roundMetric (E := E4) (n := 3)) (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback ((↑) : S3 → E4) contMDiff_coe_sphere (ambTwoForm G hG)) =
      DifferentialForm.pullback ((↑) : S3 → E4) contMDiff_coe_sphere (ambOneForm G hG) := by
  apply ContMDiffSection.ext
  intro x
  rw [metricHodgeStar3Two_apply]
  refine oneCovector_ext_basis (sphereFrameBasis x) fun s => ?_
  rw [metricHodgeStarAt_two_basis _ _ x _ (sphereFrameBasis x) (sphereFrameBasis_orthonormal x)
    (sphereFrameBasis_orientation x) s]
  simp only [sphereFrameBasis_apply]
  rw [pullback_ambTwoForm_frame, pullback_ambOneForm_frame]
  fin_cases s <;> simp [Fin.sum_univ_three, quatUnit]

theorem exteriorDerivative_pullback_ambZeroForm_frame (F : E4 → ℝ) (hF : ContDiff ℝ ∞ F)
    (x : S3) (a : Fin 3) :
    exteriorDerivative (DifferentialForm.pullback ((↑) : S3 → E4) contMDiff_coe_sphere
      (ambZeroForm F hF)) x ![sphereFrame a x] = quatDeriv a F x := by
  rw [← DifferentialForm.exteriorDerivative_pullback, pullback_coe_apply, frame_one, ambZeroForm,
    DifferentialForm.exteriorDerivative_ofContDiff_apply]
  exact extDeriv_ambZero F hF x _

theorem exteriorDerivative_pullback_ambOneForm_frame (G : Fin 3 → E4 → ℝ)
    (hG : ∀ r, ContDiff ℝ ∞ (G r)) (x : S3) (a c : Fin 3) :
    exteriorDerivative (DifferentialForm.pullback ((↑) : S3 → E4) contMDiff_coe_sphere
      (ambOneForm G hG)) x ![sphereFrame a x, sphereFrame c x] =
      (∑ r, (G r x * (quatUnit r * quatUnit a * star (quatUnit c)).re +
          (if r = c then 1 else 0) * quatDeriv a (G r) x)) -
        ∑ r, (G r x * (quatUnit r * quatUnit c * star (quatUnit a)).re +
          (if r = a then 1 else 0) * quatDeriv c (G r) x) := by
  rw [← DifferentialForm.exteriorDerivative_pullback, pullback_coe_apply, frame_two, ambOneForm,
    DifferentialForm.exteriorDerivative_ofContDiff_apply]
  refine (extDeriv_ambOne G hG x _).trans ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_frame2, inner_frame]
  rfl

theorem exteriorDerivative_pullback_ambTwoForm_frame (G : Fin 3 → E4 → ℝ)
    (hG : ∀ r, ContDiff ℝ ∞ (G r)) (x : S3) :
    exteriorDerivative (DifferentialForm.pullback ((↑) : S3 → E4) contMDiff_coe_sphere
      (ambTwoForm G hG)) x ![sphereFrame 0 x, sphereFrame 1 x, sphereFrame 2 x] =
      ∑ r, quatDeriv r (G r) x := by
  rw [← DifferentialForm.exteriorDerivative_pullback, pullback_coe_apply, frame_three, ambTwoForm,
    DifferentialForm.exteriorDerivative_ofContDiff_apply]
  refine (extDeriv_ambTwo G hG x
    ![quatUnitMul 0 (x : E4), quatUnitMul 1 (x : E4), quatUnitMul 2 (x : E4)]).trans ?_
  simp only [Fin.sum_univ_three, quatTwoCovector_apply]
  have e0 : ∀ v : Fin 3 → E4, (Fin.removeNth 0 v) 0 = v 1 := fun v => rfl
  have e1 : ∀ v : Fin 3 → E4, (Fin.removeNth 0 v) 1 = v 2 := fun v => rfl
  have e2 : ∀ v : Fin 3 → E4, (Fin.removeNth 1 v) 0 = v 0 := fun v => rfl
  have e3 : ∀ v : Fin 3 → E4, (Fin.removeNth 1 v) 1 = v 2 := fun v => rfl
  have e4 : ∀ v : Fin 3 → E4, (Fin.removeNth 2 v) 0 = v 0 := fun v => rfl
  have e5 : ∀ v : Fin 3 → E4, (Fin.removeNth 2 v) 1 = v 1 := fun v => rfl
  simp only [e0, e1, e2, e3, e4, e5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  simp [quatDeriv]
  have c1 := inner_frame2 0 1 2 x
  have c2 := inner_frame2 1 1 2 x
  have c3 := inner_frame2 2 1 2 x
  have c4 := inner_frame2 2 0 2 x
  have c5 := inner_frame2 1 0 2 x
  have c6 := inner_frame2 0 0 2 x
  have c7 := inner_frame2 0 0 1 x
  have c8 := inner_frame2 1 0 1 x
  have c9 := inner_frame2 2 0 1 x
  simp [quatUnit] at c1 c2 c3 c4 c5 c6 c7 c8 c9
  linear_combination (fderiv ℝ (G 0) (x : E4) (quatUnitMul 0 (x : E4))) * c1 +
    (fderiv ℝ (G 1) (x : E4) (quatUnitMul 0 (x : E4))) * c2 +
    (fderiv ℝ (G 2) (x : E4) (quatUnitMul 0 (x : E4))) * c3 -
    (fderiv ℝ (G 2) (x : E4) (quatUnitMul 1 (x : E4))) * c4 -
    (fderiv ℝ (G 1) (x : E4) (quatUnitMul 1 (x : E4))) * c5 -
    (fderiv ℝ (G 0) (x : E4) (quatUnitMul 1 (x : E4))) * c6 +
    (fderiv ℝ (G 0) (x : E4) (quatUnitMul 2 (x : E4))) * c7 +
    (fderiv ℝ (G 1) (x : E4) (quatUnitMul 2 (x : E4))) * c8 +
    (fderiv ℝ (G 2) (x : E4) (quatUnitMul 2 (x : E4))) * c9


/-- The coefficient field of the first component of `B` in frame coordinates. -/
theorem contDiff_frameB_zero (G : Fin 3 → E4 → ℝ) (hG : ∀ r, ContDiff ℝ ∞ (G r)) :
    ContDiff ℝ ∞ (fun y => -∑ r, quatDeriv r (G r) y) :=
  (ContDiff.sum fun r _ => contDiff_quatDeriv r (hG r)).neg

/-- The coefficient fields of the second component of `B` in frame coordinates. -/
theorem contDiff_frameB_two (F : E4 → ℝ) (hF : ContDiff ℝ ∞ F) (G : Fin 3 → E4 → ℝ)
    (hG : ∀ r, ContDiff ℝ ∞ (G r)) (s : Fin 3) :
    ContDiff ℝ ∞ (fun y => quatDeriv s F y + 2 * G s y + quatDeriv (s + 1) (G (s + 2)) y -
      quatDeriv (s + 2) (G (s + 1)) y) :=
  (((contDiff_quatDeriv s hF).add (contDiff_const.mul (hG s))).add
    (contDiff_quatDeriv _ (hG _))).sub (contDiff_quatDeriv _ (hG _))

/-- **The odd signature operator of the round `S³` in quaternionic frame coordinates.** For an
even form `(F, Σ_r G_r θ^{r+1} ∧ θ^{r+2})` with ambient coefficients, writing `X_r` for the
derivative along `y ↦ e_r y`,
`B(F, G) = (-Σ_r X_r G_r, (X_s F + 2 G_s + X_{s+1} G_{s+2} - X_{s+2} G_{s+1})_s)`. -/
theorem evenSignatureOperator3_sphereEvenForm (F : E4 → ℝ) (hF : ContDiff ℝ ∞ F)
    (G : Fin 3 → E4 → ℝ) (hG : ∀ r, ContDiff ℝ ∞ (G r)) :
    evenSignatureOperator3 (roundMetric (E := E4) (n := 3)) (sphereOrientation 3 (by decide))
      (sphereEvenForm F hF G hG) =
      sphereEvenForm (fun y => -∑ r, quatDeriv r (G r) y) (contDiff_frameB_zero G hG)
        (fun s y => quatDeriv s F y + 2 * G s y + quatDeriv (s + 1) (G (s + 2)) y -
          quatDeriv (s + 2) (G (s + 1)) y) (contDiff_frameB_two F hF G hG) := by
  rw [sphereEvenForm, sphereEvenForm, evenSignatureOperator3_apply,
    metricHodgeStar3Two_pullback_ambTwoForm]
  refine Prod.ext ?_ ?_
  · apply ContMDiffSection.ext
    intro x
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![] := Subsingleton.elim _ _
    rw [hv]
    change (-metricHodgeStar3Three (roundMetric (E := E4) (n := 3))
      (sphereOrientation 3 (by decide)) _) x ![] = _
    rw [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply,
      metricHodgeStar3Three_apply, metricHodgeStarAt_three_basis _ _ x _ (sphereFrameBasis x)
        (sphereFrameBasis_orthonormal x) (sphereFrameBasis_orientation x)]
    simp only [sphereFrameBasis_apply]
    rw [exteriorDerivative_pullback_ambTwoForm_frame, pullback_ambZeroForm_apply]
    ring
  · apply ContMDiffSection.ext
    intro x
    refine twoCovector_ext_cyclic (sphereFrameBasis x) fun s => ?_
    rw [DifferentialForm.add_apply, ContinuousAlternatingMap.add_apply, metricHodgeStar3One_apply,
      metricHodgeStarAt_one_basis _ _ x _ (sphereFrameBasis x) (sphereFrameBasis_orthonormal x)
        (sphereFrameBasis_orientation x) s]
    simp only [sphereFrameBasis_apply]
    rw [exteriorDerivative_pullback_ambZeroForm_frame, exteriorDerivative_pullback_ambOneForm_frame,
      pullback_ambTwoForm_frame]
    fin_cases s <;> simp [Fin.sum_univ_three, quatUnit] <;> ring

end IndexTheory

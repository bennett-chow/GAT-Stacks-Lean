import IndexTheory.Algebra.HarmonicFrame
import IndexTheory.Geometry.RoundSphereQuaternionFrame3
import IndexTheory.Geometry.SpaceFormSpectrumAverage3

/-!
# Eigenforms of `B` on the round three-sphere from harmonic polynomials

Polynomial functions on `ℝ⁴` give smooth even forms `(F, Σ_r G_r θ^{r+1} ∧ θ^{r+2})` on the round
`S³` (`polyForm`). On harmonic polynomials of degree `j` this is an injective linear map
`bridge j : H_j × H_j³ → Ω⁰(S³) × Ω²(S³)` which turns the frame form `frameB` into the even
odd signature operator `B` and the substitution `P ↦ P(x · ū)` into the pullback by the right
action. Polynomial forms are dense (Stone–Weierstrass and the Fischer decomposition), so every
eigenspace of `B` on `S³` is the image of the frame eigenspace in the unique harmonic degree where
the eigenvalue occurs (`sphereEvenEigenspace_eq_map`), or zero (`sphereEvenEigenspace_eq_bot`).
-/


/-! ## Harmonic polynomial even forms on the round three-sphere -/

noncomputable section

open Set Metric Bundle Manifold Module DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff Topology RealInnerProductSpace Quaternion

namespace IndexTheory

namespace SphereHarmonic

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance qspFact : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

open MvPolynomial HarmonicFrame SphericalCotangentDefect

/-- A real polynomial in four variables as a function on `ℝ⁴`. -/
def polyFun (P : MvPolynomial (Fin 4) ℝ) (y : E4) : ℝ := eval (fun i => y i) P

@[simp] theorem polyFun_add (P Q : MvPolynomial (Fin 4) ℝ) (y : E4) :
    polyFun (P + Q) y = polyFun P y + polyFun Q y := by simp [polyFun]

@[simp] theorem polyFun_smul (c : ℝ) (P : MvPolynomial (Fin 4) ℝ) (y : E4) :
    polyFun (c • P) y = c * polyFun P y := by simp [polyFun]

@[simp] theorem polyFun_sub (P Q : MvPolynomial (Fin 4) ℝ) (y : E4) :
    polyFun (P - Q) y = polyFun P y - polyFun Q y := by simp [polyFun]

@[simp] theorem polyFun_neg (P : MvPolynomial (Fin 4) ℝ) (y : E4) :
    polyFun (-P) y = -polyFun P y := by simp [polyFun]

@[simp] theorem polyFun_zero (y : E4) : polyFun 0 y = 0 := by simp [polyFun]

theorem hasFDerivAt_polyFun (P : MvPolynomial (Fin 4) ℝ) (y : E4) :
    HasFDerivAt (polyFun P)
      (∑ i, polyFun (pderiv i P) y • (EuclideanSpace.proj i : E4 →L[ℝ] ℝ)) y := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : polyFun (C a) = fun _ => a := by funext z; simp [polyFun]
    rw [h]
    convert hasFDerivAt_const a y using 1
    simp [polyFun]
  | add p q hp hq =>
    have h : polyFun (p + q) = fun z => polyFun p z + polyFun q z := by funext z; simp
    rw [h]
    convert hp.add hq using 1
    simp only [map_add, polyFun_add, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h : polyFun (p * X i) = fun z => polyFun p z * z i := by funext z; simp [polyFun]
    rw [h]
    have hi : HasFDerivAt (fun z : E4 => z i) (EuclideanSpace.proj i : E4 →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).hasFDerivAt
    convert hp.mul hi using 1
    ext v
    fin_cases i <;>
      simp [polyFun, Derivation.leibniz, pderiv_X, Fin.sum_univ_four, Pi.single_apply] <;> ring

theorem contDiff_polyFun (P : MvPolynomial (Fin 4) ℝ) : ContDiff ℝ ∞ (polyFun P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : polyFun (C a) = fun _ => a := by funext z; simp [polyFun]
    rw [h]
    exact contDiff_const
  | add p q hp hq =>
    have h : polyFun (p + q) = fun z => polyFun p z + polyFun q z := by funext z; simp
    rw [h]
    exact hp.add hq
  | mul_X p i hp =>
    have h : polyFun (p * X i) = fun z => polyFun p z * z i := by funext z; simp [polyFun]
    rw [h]
    exact hp.mul (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).contDiff

theorem quatUnit_eq_unitQ : quatUnit = unitQ := by
  funext r
  fin_cases r <;> rfl

/-- Coordinates of `e_r y`. -/
theorem quatUnitMul_coord (r : Fin 3) (y : E4) (i : Fin 4) :
    quatUnitMul r y i = ∑ m, frameMat r i m * y m := by
  rw [quatUnitMul_apply]
  fin_cases r <;> fin_cases i <;>
    simp [quatUnit, frameMat, unitQ, leftMulMatrix, Fin.sum_univ_four]

theorem polyFun_linVF (A : Matrix (Fin 4) (Fin 4) ℝ) (P : MvPolynomial (Fin 4) ℝ) (y : E4) :
    polyFun (linVF A P) y = ∑ i, (∑ m, A i m * y m) * polyFun (pderiv i P) y := by
  rw [linVF_apply]
  simp [polyFun, smul_eq_C_mul]

/-- **The frame derivatives of polynomial functions** are the polynomial frame fields. -/
theorem quatDeriv_polyFun (r : Fin 3) (P : MvPolynomial (Fin 4) ℝ) :
    quatDeriv r (polyFun P) = polyFun (linVF (frameMat r) P) := by
  funext y
  rw [quatDeriv, (hasFDerivAt_polyFun P y).fderiv, polyFun_linVF]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (EuclideanSpace.proj i : E4 →L[ℝ] ℝ) (quatUnitMul r y) = quatUnitMul r y i from rfl,
    quatUnitMul_coord]
  ring

/-- Polynomial functions under linear substitution. -/
theorem polyFun_linSubst (M : Matrix (Fin 4) (Fin 4) ℝ) (P : MvPolynomial (Fin 4) ℝ) (y : E4) :
    polyFun (Fischer.linSubst M P) y = eval (fun i => ∑ k, M i k * y k) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [polyFun, Fischer.linSubst, MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, polyFun_add, hp, hq, eval_add]
  | mul_X p i hp =>
    rw [map_mul, Fischer.linSubst_X]
    simp only [polyFun] at hp ⊢
    rw [eval_mul, eval_mul, hp, eval_X]
    simp [smul_eq_C_mul]

/-- Coordinates of the right action `x ↦ x * star u`. -/
theorem quaternionRightAction_coord (u : unitary ℍ) (y : E4) (i : Fin 4) :
    SphericalCotangentDefect.quaternionRightAction u y i =
      ∑ k, SphericalCotangentDefect.rightConjMulMatrix (u : ℍ) i k * y k := by
  change Quaternion.linearIsometryEquivTuple
      (Quaternion.linearIsometryEquivTuple.symm y * star (u : ℍ)) i = _
  fin_cases i <;>
    simp [SphericalCotangentDefect.rightConjMulMatrix, Fin.sum_univ_four] <;> ring

theorem polyFun_linSubst_rightConj (u : unitary ℍ) (P : MvPolynomial (Fin 4) ℝ) (y : E4) :
    polyFun (Fischer.linSubst (SphericalCotangentDefect.rightConjMulMatrix (u : ℍ)) P) y =
      polyFun P (SphericalCotangentDefect.quaternionRightAction u y) := by
  rw [polyFun_linSubst, polyFun]
  simp only [quaternionRightAction_coord]

/-! ### Even forms on `S³` from ambient coefficients -/

/-- Extensionality for even forms on `S³` through the quaternionic frame. -/
theorem evenForm_ext {u v : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2}
    (h0 : ∀ x : S3, u.1 x (![] : Fin 0 → TangentSpace (𝓡 3) x) = v.1 x ![])
    (h2 : ∀ (x : S3) (s : Fin 3), u.2 x ![sphereFrame (s + 1) x, sphereFrame (s + 2) x] =
      v.2 x ![sphereFrame (s + 1) x, sphereFrame (s + 2) x]) : u = v := by
  refine Prod.ext ?_ ?_
  · apply ContMDiffSection.ext
    intro x
    refine ContinuousAlternatingMap.ext fun w => ?_
    rw [Subsingleton.elim w ![]]
    exact h0 x
  · apply ContMDiffSection.ext
    intro x
    exact twoCovector_ext_cyclic (sphereFrameBasis x) fun s => by
      simpa only [sphereFrameBasis_apply] using h2 x s

theorem sphereEvenForm_fst_apply (F : E4 → ℝ) (hF : ContDiff ℝ ∞ F) (G : Fin 3 → E4 → ℝ)
    (hG : ∀ r, ContDiff ℝ ∞ (G r)) (x : S3) :
    (sphereEvenForm F hF G hG).1 x (![] : Fin 0 → TangentSpace (𝓡 3) x) = F x :=
  pullback_ambZeroForm_apply F hF x _

theorem sphereEvenForm_snd_frame (F : E4 → ℝ) (hF : ContDiff ℝ ∞ F) (G : Fin 3 → E4 → ℝ)
    (hG : ∀ r, ContDiff ℝ ∞ (G r)) (x : S3) (s : Fin 3) :
    (sphereEvenForm F hF G hG).2 x ![sphereFrame (s + 1) x, sphereFrame (s + 2) x] = G s x := by
  change DifferentialForm.pullback ((↑) : S3 → E4) contMDiff_coe_sphere (ambTwoForm G hG) x
    ![sphereFrame (s + 1) x, sphereFrame (s + 2) x] = G s x
  rw [pullback_ambTwoForm_frame]
  fin_cases s <;> simp [Fin.sum_univ_three, quatUnit]

/-- Two frame-coefficient even forms agree when their coefficients agree on `S³`. -/
theorem sphereEvenForm_eq_iff (F : E4 → ℝ) (hF : ContDiff ℝ ∞ F) (G : Fin 3 → E4 → ℝ)
    (hG : ∀ r, ContDiff ℝ ∞ (G r)) (F' : E4 → ℝ) (hF' : ContDiff ℝ ∞ F')
    (G' : Fin 3 → E4 → ℝ) (hG' : ∀ r, ContDiff ℝ ∞ (G' r)) :
    sphereEvenForm F hF G hG = sphereEvenForm F' hF' G' hG' ↔
      (∀ x : S3, F x = F' x) ∧ ∀ (s : Fin 3) (x : S3), G s x = G' s x := by
  constructor
  · intro h
    refine ⟨fun x => ?_, fun s x => ?_⟩
    · rw [← sphereEvenForm_fst_apply F hF G hG x, ← sphereEvenForm_fst_apply F' hF' G' hG' x, h]
    · rw [← sphereEvenForm_snd_frame F hF G hG x s, ← sphereEvenForm_snd_frame F' hF' G' hG' x s,
        h]
  · rintro ⟨h1, h2⟩
    refine evenForm_ext (fun x => ?_) (fun x s => ?_)
    · rw [sphereEvenForm_fst_apply, sphereEvenForm_fst_apply, h1]
    · rw [sphereEvenForm_snd_frame, sphereEvenForm_snd_frame, h2]

theorem sphereEvenForm_add (F : E4 → ℝ) (hF : ContDiff ℝ ∞ F) (G : Fin 3 → E4 → ℝ)
    (hG : ∀ r, ContDiff ℝ ∞ (G r)) (F' : E4 → ℝ) (hF' : ContDiff ℝ ∞ F')
    (G' : Fin 3 → E4 → ℝ) (hG' : ∀ r, ContDiff ℝ ∞ (G' r)) :
    sphereEvenForm F hF G hG + sphereEvenForm F' hF' G' hG' =
      sphereEvenForm (fun y => F y + F' y) (hF.add hF') (fun r y => G r y + G' r y)
        (fun r => (hG r).add (hG' r)) := by
  refine evenForm_ext (fun x => ?_) (fun x s => ?_)
  · rw [Prod.fst_add, DifferentialForm.add_apply, ContinuousAlternatingMap.add_apply,
      sphereEvenForm_fst_apply, sphereEvenForm_fst_apply, sphereEvenForm_fst_apply]
  · rw [Prod.snd_add, DifferentialForm.add_apply, ContinuousAlternatingMap.add_apply,
      sphereEvenForm_snd_frame, sphereEvenForm_snd_frame, sphereEvenForm_snd_frame]

theorem sphereEvenForm_smul (c : ℝ) (F : E4 → ℝ) (hF : ContDiff ℝ ∞ F) (G : Fin 3 → E4 → ℝ)
    (hG : ∀ r, ContDiff ℝ ∞ (G r)) :
    c • sphereEvenForm F hF G hG =
      sphereEvenForm (fun y => c * F y) (contDiff_const.mul hF) (fun r y => c * G r y)
        (fun r => contDiff_const.mul (hG r)) := by
  refine evenForm_ext (fun x => ?_) (fun x s => ?_)
  · rw [Prod.smul_fst, DifferentialForm.smul_apply, ContinuousAlternatingMap.smul_apply,
      sphereEvenForm_fst_apply, sphereEvenForm_fst_apply, smul_eq_mul]
  · rw [Prod.smul_snd, DifferentialForm.smul_apply, ContinuousAlternatingMap.smul_apply,
      sphereEvenForm_snd_frame, sphereEvenForm_snd_frame, smul_eq_mul]

/-- The ambient two-covectors `Ψ^r` are invariant under isometries commuting with `e_r`. -/
theorem quatTwoCovector_map (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR : ∀ r y, quatUnitMul r (R y) = R (quatUnitMul r y)) (r : Fin 3) (a b : E4) :
    quatTwoCovector r ![R a, R b] = quatTwoCovector r ![a, b] := by
  rw [quatTwoCovector_apply, quatTwoCovector_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hR, LinearIsometryEquiv.inner_map_map]

/-- **Pullback of frame-coefficient even forms** by an isometry commuting with the frame. -/
theorem evenPullback_sphereEvenForm (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR : ∀ r y, quatUnitMul r (R y) = R (quatUnitMul r y))
    (F : E4 → ℝ) (hF : ContDiff ℝ ∞ F) (G : Fin 3 → E4 → ℝ) (hG : ∀ r, ContDiff ℝ ∞ (G r)) :
    evenPullback (sphereDiffeo (n := 3) R).contMDiff (sphereEvenForm F hF G hG) =
      sphereEvenForm (fun y => F (R y)) (hF.comp R.contDiff) (fun r y => G r (R y))
        (fun r => (hG r).comp R.contDiff) := by
  rw [evenPullback_apply]
  refine Prod.ext ?_ ?_
  · apply ContMDiffSection.ext
    intro x
    refine ContinuousAlternatingMap.ext fun w => ?_
    rw [Subsingleton.elim w ![]]
    rw [DifferentialForm.pullback_apply]
    change (sphereEvenForm F hF G hG).1 (sphereDiffeo (n := 3) R x) ![] = _
    rw [sphereEvenForm_fst_apply]
    exact (sphereEvenForm_fst_apply (fun y => F (R y)) (hF.comp R.contDiff) _ _ x).symm
  · apply ContMDiffSection.ext
    intro x
    refine ContinuousAlternatingMap.ext fun w => ?_
    rw [DifferentialForm.pullback_apply]
    change (ambTwoForm G hG) (sphereDiffeo (n := 3) R x)
        (fun m => mvfderiv (𝓡 3) ((↑) : S3 → E4) (sphereDiffeo (n := 3) R x)
          (mfderiv (𝓡 3) (𝓡 3) (sphereDiffeo (n := 3) R) x (w m))) =
      (ambTwoForm (fun r y => G r (R y)) fun r => (hG r).comp R.contDiff) x
        (fun m => mvfderiv (𝓡 3) ((↑) : S3 → E4) x (w m))
    have hd : ∀ m, mvfderiv (𝓡 3) ((↑) : S3 → E4) (sphereDiffeo (n := 3) R x)
        (mfderiv (𝓡 3) (𝓡 3) (sphereDiffeo (n := 3) R) x (w m)) =
        R (mvfderiv (𝓡 3) ((↑) : S3 → E4) x (w m)) := fun m =>
      mfderiv_incl_sphereDiffeo R x (w m)
    simp only [hd]
    change (∑ r, G r (R x) • quatTwoCovector r) _ = (∑ r, G r (R x) • quatTwoCovector r) _
    rw [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply]
    congr 1
    have e1 : (fun m => R (mvfderiv (𝓡 3) ((↑) : S3 → E4) x (w m))) =
        ![R (mvfderiv (𝓡 3) ((↑) : S3 → E4) x (w 0)),
          R (mvfderiv (𝓡 3) ((↑) : S3 → E4) x (w 1))] := by
      funext m; fin_cases m <;> rfl
    have e2 : (fun m => mvfderiv (𝓡 3) ((↑) : S3 → E4) x (w m)) =
        ![mvfderiv (𝓡 3) ((↑) : S3 → E4) x (w 0), mvfderiv (𝓡 3) ((↑) : S3 → E4) x (w 1)] := by
      funext m; fin_cases m <;> rfl
    rw [e1, e2, quatTwoCovector_map R hR]

end SphereHarmonic

end IndexTheory

end

/-! ## The bridge from harmonic polynomials to eigenforms of `B` on `S³` -/

noncomputable section

open Set Metric Bundle Manifold Module DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff Topology RealInnerProductSpace Quaternion

namespace IndexTheory

namespace SphereHarmonic

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance qspFact2 : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

open MvPolynomial HarmonicFrame SphericalCotangentDefect FrameAlgebra

/-- The even form `(F, Σ_r G_r θ^{r+1} ∧ θ^{r+2})` on `S³` with polynomial coefficients. -/
def polyForm (F : MvPolynomial (Fin 4) ℝ) (G : Fin 3 → MvPolynomial (Fin 4) ℝ) :
    DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2 :=
  sphereEvenForm (polyFun F) (contDiff_polyFun F) (fun r => polyFun (G r))
    (fun r => contDiff_polyFun (G r))

theorem polyForm_eq_iff (F F' : MvPolynomial (Fin 4) ℝ) (G G' : Fin 3 → MvPolynomial (Fin 4) ℝ) :
    polyForm F G = polyForm F' G' ↔
      (∀ x : S3, polyFun F x = polyFun F' x) ∧ ∀ (s : Fin 3) (x : S3),
        polyFun (G s) x = polyFun (G' s) x :=
  sphereEvenForm_eq_iff _ _ _ _ _ _ _ _

theorem polyForm_add (F F' : MvPolynomial (Fin 4) ℝ) (G G' : Fin 3 → MvPolynomial (Fin 4) ℝ) :
    polyForm (F + F') (G + G') = polyForm F G + polyForm F' G' := by
  rw [polyForm, polyForm, polyForm, sphereEvenForm_add]
  refine (sphereEvenForm_eq_iff _ _ _ _ _ _ _ _).mpr ⟨fun x => ?_, fun s x => ?_⟩
  · exact polyFun_add F F' x
  · exact polyFun_add (G s) (G' s) x

theorem polyForm_smul (c : ℝ) (F : MvPolynomial (Fin 4) ℝ) (G : Fin 3 → MvPolynomial (Fin 4) ℝ) :
    polyForm (c • F) (c • G) = c • polyForm F G := by
  rw [polyForm, polyForm, sphereEvenForm_smul]
  refine (sphereEvenForm_eq_iff _ _ _ _ _ _ _ _).mpr ⟨fun x => ?_, fun s x => ?_⟩
  · exact polyFun_smul c F x
  · exact polyFun_smul c (G s) x

/-- **The bridge** `H_j × H_j³ → Ω⁰(S³) × Ω²(S³)`, `(F, G) ↦ (F, Σ_r G_r θ^{r+1} ∧ θ^{r+2})`. -/
def bridge (j : ℕ) :
    (Fischer.harmonic (σ := Fin 4) j × (Fin 3 → Fischer.harmonic (σ := Fin 4) j)) →ₗ[ℝ]
      (DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) where
  toFun w := polyForm w.1 (fun r => w.2 r)
  map_add' w w' := by
    rw [← polyForm_add]
    rfl
  map_smul' c w := by
    rw [RingHom.id_apply, ← polyForm_smul]
    rfl

theorem bridge_apply (j : ℕ)
    (w : Fischer.harmonic (σ := Fin 4) j × (Fin 3 → Fischer.harmonic (σ := Fin 4) j)) :
    bridge j w = polyForm w.1 (fun r => w.2 r) := rfl

/-- **The bridge intertwines `B` with its frame form.** -/
theorem evenSignatureOperator3_bridge (j : ℕ)
    (w : Fischer.harmonic (σ := Fin 4) j × (Fin 3 → Fischer.harmonic (σ := Fin 4) j)) :
    evenSignatureOperator3 (roundMetric (E := E4) (n := 3)) (sphereOrientation 3 (by decide))
        (bridge j w) = bridge j (frameB (frameOp j) w) := by
  rw [bridge_apply, bridge_apply, polyForm, polyForm, evenSignatureOperator3_sphereEvenForm]
  refine (sphereEvenForm_eq_iff _ _ _ _ _ _ _ _).mpr ⟨fun x => ?_, fun s x => ?_⟩
  · obtain ⟨F, G⟩ := w
    simp only [quatDeriv_polyFun, frameB_apply, div_apply, Submodule.coe_neg, Submodule.coe_add,
      frameOp_apply, polyFun_neg, polyFun_add, Fin.sum_univ_three]
  · obtain ⟨F, G⟩ := w
    simp only [quatDeriv_polyFun, frameB_apply, Pi.add_apply, grad_apply, Pi.smul_apply,
      curl_apply, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub, frameOp_apply,
      polyFun_add, polyFun_smul, polyFun_sub]
    ring

/-- **The bridge intertwines the right action with the substitution.** -/
theorem evenPullback_bridge (j : ℕ) (u : unitary ℍ)
    (w : Fischer.harmonic (σ := Fin 4) j × (Fin 3 → Fischer.harmonic (σ := Fin 4) j)) :
    evenPullback (sphereDiffeo (n := 3) (quaternionRightAction u)).contMDiff (bridge j w) =
      bridge j (liftW (Fischer.substHarm (rightConjMulMatrix (u : ℍ))
        (SU2Character.rightConjMulMatrix_transpose_mul (normSq_eq_one_of_mem_unitary u.2)) j)
        w) := by
  rw [bridge_apply, bridge_apply, polyForm, polyForm,
    evenPullback_sphereEvenForm _ (fun r y => quatUnitMul_quaternionRightAction u r y)]
  refine (sphereEvenForm_eq_iff _ _ _ _ _ _ _ _).mpr ⟨fun x => ?_, fun s x => ?_⟩
  · obtain ⟨F, G⟩ := w
    simp only [liftW_apply, Fischer.substHarm_apply, polyFun_linSubst_rightConj]
  · obtain ⟨F, G⟩ := w
    simp only [liftW_apply, lift3_apply, Fischer.substHarm_apply, polyFun_linSubst_rightConj]

/-- Homogeneous polynomials scale: `P(c y) = c^j P(y)`. -/
theorem eval_smul_of_isHomogeneous {P : MvPolynomial (Fin 4) ℝ} {j : ℕ} (hP : P.IsHomogeneous j)
    (c : ℝ) (y : Fin 4 → ℝ) : eval (c • y) P = c ^ j * eval y P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = j := by
    have h := hP (MvPolynomial.mem_support_iff.mp hd)
    have h' : d.degree = j := by
      rw [Finsupp.degree_eq_weight_one]
      exact h
    rw [← Finsupp.degree_eq_sum]
    exact h'
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- A homogeneous polynomial vanishing on `S³` is zero. -/
theorem eq_zero_of_hom_of_sphere {P : MvPolynomial (Fin 4) ℝ} {j : ℕ}
    (hP : P.IsHomogeneous j) (h : ∀ x : S3, polyFun P x = 0) : P = 0 := by
  apply MvPolynomial.funext
  intro y
  rw [map_zero]
  by_cases hz0 : (WithLp.toLp 2 y : E4) = 0
  · have hy : y = 0 := by
      have := congrArg (WithLp.ofLp (p := 2)) hz0
      simpa using this
    subst hy
    have e0 : (EuclideanSpace.single 0 1 : E4) ∈ S3 := by simp
    have h0 := h ⟨_, e0⟩
    rcases j with _ | j
    · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hP
      rw [hP] at h0 ⊢
      simpa [polyFun] using h0
    · rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
      exact hP.coeff_eq_zero (by simp)
  · have hn : ‖(WithLp.toLp 2 y : E4)‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    have hmem : (‖(WithLp.toLp 2 y : E4)‖⁻¹ • (WithLp.toLp 2 y : E4)) ∈ S3 := by
      simp [norm_smul, inv_mul_cancel₀ hn]
    have h1 := h ⟨_, hmem⟩
    have hy : y = ‖(WithLp.toLp 2 y : E4)‖ • (fun i =>
        (‖(WithLp.toLp 2 y : E4)‖⁻¹ • (WithLp.toLp 2 y : E4)) i) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, PiLp.smul_apply]
      rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    rw [hy, eval_smul_of_isHomogeneous hP]
    simp only [polyFun] at h1
    rw [h1, mul_zero]

/-- **The bridge is injective.** -/
theorem bridge_injective (j : ℕ) : Function.Injective (bridge j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have h0 : bridge j w = bridge j 0 := by rw [hw, map_zero]
  rw [bridge_apply, bridge_apply, polyForm_eq_iff] at h0
  obtain ⟨hF, hG⟩ := h0
  obtain ⟨F, G⟩ := w
  refine Prod.ext (Subtype.ext ?_) (funext fun s => Subtype.ext ?_)
  · exact eq_zero_of_hom_of_sphere F.2.1 fun x => by simpa using hF x
  · exact eq_zero_of_hom_of_sphere (G s).2.1 fun x => by simpa using hG s x

end SphereHarmonic

end IndexTheory

end

/-! ## Completeness: polynomial even forms are dense on `S³` -/

noncomputable section

open Set Metric Bundle Manifold Module DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology RealInnerProductSpace Quaternion

namespace IndexTheory

namespace SphereHarmonic

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A uniform bound for the integrated exterior pairing by pointwise bounds. -/
theorem exists_metricFormL2Inner_bound (g : SmoothRiemannianMetric I M) :
    ∃ V : ℝ, And (0 ≤ V) (∀ {k : ℕ} (α β : DifferentialForm I M k) (C : ℝ),
      (∀ x, |metricExteriorInnerAt g x (α x) (β x)| ≤ C) →
        |metricFormL2Inner g α β| ≤ C * V) := by
  refine ⟨(riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ, measureReal_nonneg, ?_⟩
  intro k α β C hC
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  unfold metricFormL2Inner
  have h := norm_integral_le_of_norm_le_const
    (μ := riemannianVolumeMeasure (I := I) (M := M) g)
    (f := fun x => metricExteriorInnerAt g x (α x) (β x)) (C := C)
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hC x)
  rwa [Real.norm_eq_abs] at h

end Generic

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance qspFact3 : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

open MvPolynomial HarmonicFrame SphericalCotangentDefect FrameAlgebra

local notation "gS" => roundMetric (E := E4) (n := 3)

/-- The `L²` pairing of even forms on the round sphere. -/
def evenPair (u v : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) : ℝ :=
  metricFormL2Inner gS u.1 v.1 + metricFormL2Inner gS u.2 v.2

theorem evenPair_sub_right (u v w : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) :
    evenPair u (v - w) = evenPair u v - evenPair u w := by
  have h1 : ∀ {k : ℕ} (α β γ : DifferentialForm (𝓡 3) S3 k),
      metricFormL2Inner gS α (β - γ) = metricFormL2Inner gS α β - metricFormL2Inner gS α γ := by
    intro k α β γ
    rw [sub_eq_add_neg, metricFormL2Inner_add_right, ← neg_one_smul ℝ γ,
      metricFormL2Inner_smul_right]
    ring
  simp only [evenPair, Prod.fst_sub, Prod.snd_sub, h1]
  ring

/-- Values of an alternating two-covector summed over all ordered pairs of a frame. -/
theorem sum_pairs_twoCovector {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (b : Fin 3 → V) (α β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    ∑ j : Fin 2 → Fin 3, α (fun i => b (j i)) * β (fun i => b (j i)) =
      2 * ∑ s : Fin 3, α ![b (s + 1), b (s + 2)] * β ![b (s + 1), b (s + 2)] := by
  rw [← (finTwoArrowEquiv (Fin 3)).symm.sum_comp, Fintype.sum_prod_type]
  have hv : ∀ a c : Fin 3, (fun i => b (((finTwoArrowEquiv (Fin 3)).symm (a, c)) i)) =
      ![b a, b c] := by
    intro a c
    funext i
    fin_cases i <;> rfl
  simp only [hv]
  have hd : ∀ (γ : V [⋀^Fin 2]→L[ℝ] ℝ) (a : Fin 3), γ ![b a, b a] = 0 := fun γ a =>
    γ.map_eq_zero_of_eq ![b a, b a] (i := 0) (j := 1) rfl (by decide)
  have hsw : ∀ (γ : V [⋀^Fin 2]→L[ℝ] ℝ) (a c : Fin 3), γ ![b c, b a] = -γ ![b a, b c] :=
    fun γ a c => twoCovector_swap γ (b c) (b a)
  simp only [Fin.sum_univ_three, hd, Fin.isValue, Fin.reduceAdd]
  rw [hsw α 0 1, hsw β 0 1, hsw α 0 2, hsw β 0 2, hsw α 1 2, hsw β 1 2]
  ring

/-- The pointwise pairing of two-forms in the quaternionic frame. -/
theorem exteriorInner_two_frame (x : S3) (α β : TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    metricExteriorInnerAt gS x α β =
      ∑ s : Fin 3, α ![sphereFrame (s + 1) x, sphereFrame (s + 2) x] *
        β ![sphereFrame (s + 1) x, sphereFrame (s + 2) x] := by
  have h := factorial_mul_metricExteriorInnerAt gS x (sphereFrameBasis x)
    (sphereFrameBasis_orthonormal x) α β
  rw [sum_pairs_twoCovector (fun i => sphereFrameBasis x i) α β] at h
  simp only [sphereFrameBasis_apply, Nat.factorial_two, Nat.cast_ofNat] at h
  linarith

/-- The pointwise pairing of zero-forms. -/
theorem exteriorInner_zero_frame (x : S3) (α β : TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] ℝ) :
    metricExteriorInnerAt gS x α β = α ![] * β ![] := by
  have h := factorial_mul_metricExteriorInnerAt gS x (sphereFrameBasis x)
    (sphereFrameBasis_orthonormal x) α β
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul] at h
  rw [h, Fintype.sum_unique]
  congr 1 <;> congr 1 <;> exact Subsingleton.elim _ _

/-- The zero-form coefficient of an even form. -/
def coeff0 (u : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) (x : S3) : ℝ :=
  u.1 x ![]

/-- The frame coefficients `u.2(e_{s+1}, e_{s+2})` of an even form. -/
def coeff2 (u : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) (s : Fin 3) (x : S3) :
    ℝ :=
  u.2 x ![sphereFrame (s + 1) x, sphereFrame (s + 2) x]

theorem coeff0_polyForm (F : MvPolynomial (Fin 4) ℝ) (G : Fin 3 → MvPolynomial (Fin 4) ℝ)
    (x : S3) : coeff0 (polyForm F G) x = polyFun F x :=
  sphereEvenForm_fst_apply _ _ _ _ x

theorem coeff2_polyForm (F : MvPolynomial (Fin 4) ℝ) (G : Fin 3 → MvPolynomial (Fin 4) ℝ)
    (s : Fin 3) (x : S3) : coeff2 (polyForm F G) s x = polyFun (G s) x :=
  sphereEvenForm_snd_frame _ _ _ _ x s

theorem coeff0_sub (u v : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) (x : S3) :
    coeff0 (u - v) x = coeff0 u x - coeff0 v x := by
  simp [coeff0, sub_eq_add_neg, DifferentialForm.neg_apply]

theorem coeff2_sub (u v : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) (s : Fin 3)
    (x : S3) : coeff2 (u - v) s x = coeff2 u s x - coeff2 v s x := by
  simp [coeff2, sub_eq_add_neg, DifferentialForm.neg_apply]

theorem polyFun_one (y : E4) : polyFun 1 y = 1 := by simp [polyFun]

theorem continuous_coeff0 (u : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) :
    Continuous (coeff0 u) := by
  have h := (contMDiff_metricExteriorInnerAt gS u.1 (polyForm 1 0).1).continuous
  convert h using 1
  funext x
  rw [exteriorInner_zero_frame]
  change coeff0 u x = coeff0 u x * coeff0 (polyForm 1 0) x
  rw [coeff0_polyForm, polyFun_one, mul_one]

theorem continuous_coeff2 (u : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2)
    (s : Fin 3) : Continuous (coeff2 u s) := by
  have h := (contMDiff_metricExteriorInnerAt gS u.2 (polyForm 0 (Pi.single s 1)).2).continuous
  convert h using 1
  funext x
  rw [exteriorInner_two_frame]
  change coeff2 u s x = ∑ t, coeff2 u t x * coeff2 (polyForm 0 (Pi.single s 1)) t x
  simp only [coeff2_polyForm]
  rw [Finset.sum_eq_single s]
  · rw [Pi.single_eq_same, polyFun_one, mul_one]
  · intro t _ hts
    rw [Pi.single_eq_of_ne hts, polyFun_zero, mul_zero]
  · simp

/-- **Stone–Weierstrass on `S³`:** polynomial functions are uniformly dense. -/
theorem exists_polyFun_near (f : S3 → ℝ) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin 4) ℝ, ∀ x : S3, |polyFun P x - f x| < ε := by
  let c : Fin 4 → C(S3, ℝ) := fun i =>
    ⟨fun y => (y : E4) i,
      ((EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous.comp continuous_subtype_val)⟩
  have hev : ∀ (P : MvPolynomial (Fin 4) ℝ) (y : S3),
      (aeval c P : C(S3, ℝ)) y = polyFun P y := by
    intro P y
    induction P using MvPolynomial.induction_on with
    | C a => simp [polyFun]
    | add p q hp hq => rw [map_add, ContinuousMap.add_apply, hp, hq, polyFun_add]
    | mul_X p i hp =>
      rw [map_mul, ContinuousMap.mul_apply, hp, aeval_X]
      show polyFun p y * (y : E4) i = polyFun (p * X i) y
      simp [polyFun]
  let A : Subalgebra ℝ C(S3, ℝ) := (aeval c).range
  have hsep : A.SeparatesPoints := by
    intro y z hyz
    have : ∃ i, (y : E4) i ≠ (z : E4) i := by
      by_contra hcon
      apply hyz
      apply Subtype.ext
      apply PiLp.ext
      intro i
      by_contra hne
      exact hcon ⟨i, hne⟩
    obtain ⟨i, hi⟩ := this
    exact ⟨c i, ⟨c i, ⟨X i, by simp⟩, rfl⟩, hi⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A
    hsep f hf ε hε
  obtain ⟨P, hP⟩ := g.2
  refine ⟨P, fun x => ?_⟩
  have h := hg x
  rw [Real.norm_eq_abs] at h
  have hPg : (aeval c P : C(S3, ℝ)) = g := hP
  rw [← hev, hPg]
  exact h

end SphereHarmonic

end IndexTheory

end

/-! ## Orthogonality to all harmonic polynomial forms forces vanishing -/

noncomputable section

open Set Metric Bundle Manifold Module DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology RealInnerProductSpace Quaternion

namespace IndexTheory

namespace SphereHarmonic

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance qspFact4 : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

open MvPolynomial HarmonicFrame SphericalCotangentDefect FrameAlgebra

local notation "gS" => roundMetric (E := E4) (n := 3)

theorem evenPair_add_right (u v w : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) :
    evenPair u (v + w) = evenPair u v + evenPair u w := by
  simp only [evenPair, Prod.fst_add, Prod.snd_add, metricFormL2Inner_add_right]
  ring

theorem evenPair_smul_right (c : ℝ)
    (u v : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) :
    evenPair u (c • v) = c * evenPair u v := by
  simp only [evenPair, Prod.smul_fst, Prod.smul_snd, metricFormL2Inner_smul_right]
  ring

theorem evenPair_zero_right (u : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) :
    evenPair u 0 = 0 := by
  simp [evenPair]

theorem evenPair_comm (u v : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) :
    evenPair u v = evenPair v u := by
  simp only [evenPair, metricFormL2Inner_symm gS u.1, metricFormL2Inner_symm gS u.2]

theorem eq_zero_of_evenPair_self (u : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2)
    (h : evenPair u u ≤ 0) : u = 0 := by
  have h1 := metricFormL2Inner_self_nonneg gS u.1
  have h2 := metricFormL2Inner_self_nonneg gS u.2
  unfold evenPair at h
  exact Prod.ext ((metricFormL2Inner_self_eq_zero gS _).mp (by linarith))
    ((metricFormL2Inner_self_eq_zero gS _).mp (by linarith))

/-- `B` is symmetric for `evenPair`. -/
theorem evenPair_evenSigOp
    (u v : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) :
    evenPair (evenSignatureOperator3 gS (sphereOrientation 3 (by decide)) u) v =
      evenPair u (evenSignatureOperator3 gS (sphereOrientation 3 (by decide)) v) :=
  evenSignatureOperator3_symmetric _ _ u v

/-- Uniform bounds for the frame coefficients of an even form on the compact sphere. -/
theorem exists_bound_coeff (v : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) :
    ∃ K : ℝ, (0 ≤ K) ∧ (∀ x, |coeff0 v x| ≤ K) ∧ ∀ s x, |coeff2 v s x| ≤ K := by
  obtain ⟨C0, hC0⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_coeff0 v).continuousOn
  choose C hC using fun s => isCompact_univ.exists_bound_of_continuousOn
    (continuous_coeff2 v s).continuousOn
  refine ⟨|C0| + ∑ s, |C s|, by positivity, fun x => ?_, fun s x => ?_⟩
  · have h1 := hC0 x (Set.mem_univ _)
    rw [Real.norm_eq_abs] at h1
    have h2 : 0 ≤ ∑ s, |C s| := by positivity
    have h3 := le_abs_self C0
    linarith
  · have h1 := hC s x (Set.mem_univ _)
    rw [Real.norm_eq_abs] at h1
    have h2 : |C s| ≤ ∑ t, |C t| :=
      Finset.single_le_sum (f := fun t => |C t|) (fun t _ => abs_nonneg _) (Finset.mem_univ s)
    have h3 := le_abs_self (C s)
    have h4 := abs_nonneg C0
    linarith

/-- **Density.** A smooth even form on `S³` orthogonal to every polynomial even form is zero. -/
theorem eq_zero_of_evenPair_polyForm
    (v : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2)
    (h : ∀ F G, evenPair v (polyForm F G) = 0) : v = 0 := by
  obtain ⟨V, hV0, hV⟩ := exists_metricFormL2Inner_bound gS
  obtain ⟨K, hK0, hb0, hb2⟩ := exists_bound_coeff v
  have key : ∀ ε > 0, evenPair v v ≤ 4 * K * V * ε := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polyFun_near (coeff0 v) (continuous_coeff0 v) hε
    choose q hq using fun s => exists_polyFun_near (coeff2 v s) (continuous_coeff2 v s) hε
    have hvw : evenPair v v = evenPair v (v - polyForm p q) := by
      rw [evenPair_sub_right, h, sub_zero]
    rw [hvw]
    have h1 : |metricFormL2Inner gS v.1 (v - polyForm p q).1| ≤ (K * ε) * V := by
      refine hV _ _ _ fun x => ?_
      rw [exteriorInner_zero_frame]
      change |coeff0 v x * coeff0 (v - polyForm p q) x| ≤ K * ε
      rw [coeff0_sub, coeff0_polyForm, abs_mul]
      have := hp x
      rw [abs_sub_comm] at this
      exact mul_le_mul (hb0 x) this.le (abs_nonneg _) hK0
    have h2 : |metricFormL2Inner gS v.2 (v - polyForm p q).2| ≤ (3 * (K * ε)) * V := by
      refine hV _ _ _ fun x => ?_
      rw [exteriorInner_two_frame]
      change |∑ s, coeff2 v s x * coeff2 (v - polyForm p q) s x| ≤ 3 * (K * ε)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ s ∈ (Finset.univ : Finset (Fin 3)),
          |coeff2 v s x * coeff2 (v - polyForm p q) s x| ≤ K * ε := by
        intro s _
        rw [coeff2_sub, coeff2_polyForm, abs_mul]
        have := hq s x
        rw [abs_sub_comm] at this
        exact mul_le_mul (hb2 s x) this.le (abs_nonneg _) hK0
      refine (Finset.sum_le_sum this).trans ?_
      simp
    unfold evenPair
    have := abs_le.mp h1
    have := abs_le.mp h2
    nlinarith
  apply eq_zero_of_evenPair_self
  by_contra hpos
  push Not at hpos
  have hC : 0 ≤ 4 * K * V := by positivity
  have hε : 0 < evenPair v v / (4 * K * V + 1) := div_pos hpos (by linarith)
  have h1 := key _ hε
  have h2 : 4 * K * V * (evenPair v v / (4 * K * V + 1)) < evenPair v v := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- Restriction of polynomials to `S³` as a linear map. -/
def restrictLin : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] (S3 → ℝ) where
  toFun P x := polyFun P x
  map_add' P Q := by funext x; simp
  map_smul' c P := by funext x; simp

theorem polyFun_quadric (x : S3) : polyFun Fischer.quadric x = 1 := by
  have hx : ‖(x : E4)‖ = 1 := by simp
  have h := EuclideanSpace.norm_sq_eq (x : E4)
  rw [hx, one_pow] at h
  simp only [Fischer.quadric, polyFun, map_sum, map_mul, eval_X]
  have h2 : ∑ i, (x : E4) i * (x : E4) i = ∑ i, ‖(x : E4) i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [h2]
  exact h.symm

/-- **Every polynomial agrees on `S³` with a sum of harmonic polynomials.** -/
theorem mem_iSup_harmonic_sup_ker (P : MvPolynomial (Fin 4) ℝ) :
    P ∈ (⨆ j, Fischer.harmonic (σ := Fin 4) j) ⊔ LinearMap.ker restrictLin := by
  set S := (⨆ j, Fischer.harmonic (σ := Fin 4) j) ⊔ LinearMap.ker restrictLin with hS
  have hhom : ∀ d (Q : MvPolynomial (Fin 4) ℝ), Q.IsHomogeneous d → Q ∈ S := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro Q hQ
      rcases Nat.lt_or_ge d 2 with hd | hd
      · have hQh : Q ∈ Fischer.harmonic (σ := Fin 4) d := by
          rw [harmonic_eq_of_lt_two hd]
          exact hQ
        exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem d hQh)
      · obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
        obtain ⟨h, R, hh, hR, hQeq⟩ := Fischer.exists_harmonic_add_quadric_mul e hQ
        have hRS := ih e (by omega) R hR
        have hZ : (Fischer.quadric - 1) * R ∈ LinearMap.ker restrictLin := by
          rw [LinearMap.mem_ker]
          funext x
          change polyFun ((Fischer.quadric - 1) * R) x = 0
          have hq := polyFun_quadric x
          rw [polyFun] at hq ⊢
          rw [map_mul, map_sub, map_one, hq, sub_self, zero_mul]
        have : Q = h + R + (Fischer.quadric - 1) * R := by rw [hQeq]; ring
        rw [this]
        refine S.add_mem (S.add_mem ?_ hRS) (Submodule.mem_sup_right hZ)
        exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (e + 2) hh)
  rw [← sum_homogeneousComponent P]
  exact S.sum_mem fun d _ => hhom d _ (homogeneousComponent_isHomogeneous d P)

theorem polyForm_zero : polyForm 0 0 = 0 := by
  have h := polyForm_smul 0 0 0
  rwa [zero_smul, zero_smul, zero_smul] at h

/-- Orthogonality to all `bridge j (H_j × H_j³)` gives orthogonality to all polynomial forms. -/
theorem evenPair_polyForm_eq_zero
    (v : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2)
    (h : ∀ j w, evenPair v (bridge j w) = 0) (F : MvPolynomial (Fin 4) ℝ)
    (G : Fin 3 → MvPolynomial (Fin 4) ℝ) : evenPair v (polyForm F G) = 0 := by
  let φ : (MvPolynomial (Fin 4) ℝ × (Fin 3 → MvPolynomial (Fin 4) ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun w => evenPair v (polyForm w.1 w.2)
      map_add' := fun w w' => by
        rw [Prod.fst_add, Prod.snd_add, polyForm_add, evenPair_add_right]
      map_smul' := fun c w => by
        rw [Prod.smul_fst, Prod.smul_snd, polyForm_smul, evenPair_smul_right, RingHom.id_apply,
          smul_eq_mul] }
  have hφ : ∀ w, φ w = evenPair v (polyForm w.1 w.2) := fun w => rfl
  have hker : ∀ w : MvPolynomial (Fin 4) ℝ × (Fin 3 → MvPolynomial (Fin 4) ℝ),
      (∀ x : S3, polyFun w.1 x = 0) → (∀ s (x : S3), polyFun (w.2 s) x = 0) → φ w = 0 := by
    intro w h1 h2
    rw [hφ]
    have : polyForm w.1 w.2 = polyForm 0 0 :=
      (polyForm_eq_iff _ _ _ _).mpr ⟨fun x => by simpa using h1 x, fun s x => by simpa using h2 s x⟩
    rw [this, polyForm_zero, evenPair_zero_right]
  have hmemker : ∀ Q ∈ LinearMap.ker restrictLin, ∀ x : S3, polyFun Q x = 0 := by
    intro Q hQ x
    exact congrFun (LinearMap.mem_ker.mp hQ) x
  -- the scalar slot
  have hF : ∀ P, φ (P, 0) = 0 := by
    intro P
    have hle : (⨆ j, Fischer.harmonic (σ := Fin 4) j) ⊔ LinearMap.ker restrictLin ≤
        LinearMap.ker (φ ∘ₗ LinearMap.inl ℝ _ _) := by
      refine sup_le (iSup_le fun j => ?_) ?_
      · intro Q hQ
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.inl_apply, hφ]
        have e : polyForm Q 0 = bridge j (⟨Q, hQ⟩, 0) := by
          rw [bridge_apply]
          rfl
        rw [e, h]
      · intro Q hQ
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.inl_apply]
        exact hker _ (hmemker Q hQ) fun s x => by simp
    exact hle (mem_iSup_harmonic_sup_ker P)
  -- the two-form slots
  have hG : ∀ s P, φ (0, Pi.single s P) = 0 := by
    intro s P
    have hle : (⨆ j, Fischer.harmonic (σ := Fin 4) j) ⊔ LinearMap.ker restrictLin ≤
        LinearMap.ker (φ ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ LinearMap.single ℝ
          (fun _ : Fin 3 => MvPolynomial (Fin 4) ℝ) s) := by
      refine sup_le (iSup_le fun j => ?_) ?_
      · intro Q hQ
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.inr_apply,
          LinearMap.coe_single, hφ]
        have e : polyForm 0 (Pi.single s Q) =
            bridge j (0, Pi.single s (⟨Q, hQ⟩ : Fischer.harmonic (σ := Fin 4) j)) := by
          rw [bridge_apply]
          congr 1
          funext r
          by_cases hr : r = s
          · subst hr
            simp
          · simp [hr]
        rw [e, h]
      · intro Q hQ
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.inr_apply,
          LinearMap.coe_single]
        refine hker _ (fun x => by simp) fun t x => ?_
        by_cases ht : t = s
        · subst ht
          simpa using hmemker Q hQ x
        · simp [ht]
    exact hle (mem_iSup_harmonic_sup_ker P)
  have hdec : ((F, G) : MvPolynomial (Fin 4) ℝ × (Fin 3 → MvPolynomial (Fin 4) ℝ)) =
      (F, 0) + ∑ s, (0, Pi.single s (G s)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_add, Prod.snd_sum]
      rw [zero_add]
      exact (Finset.univ_sum_single G).symm
  have := congrArg φ hdec
  rw [map_add, map_sum, hF, Finset.sum_eq_zero fun s _ => hG s (G s), add_zero] at this
  rw [← hφ (F, G)]
  exact this

end SphereHarmonic

end IndexTheory

end

/-! ## The eigenspaces of `B` on the round `S³` are spanned by harmonic polynomial forms -/

noncomputable section

open Set Metric Bundle Manifold Module DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology RealInnerProductSpace Quaternion

namespace IndexTheory

namespace SphereHarmonic

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance qspFact5 : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

open MvPolynomial HarmonicFrame SphericalCotangentDefect FrameAlgebra

local notation "gS" => roundMetric (E := E4) (n := 3)
local notation "BS" => evenSignatureOperator3 gS (sphereOrientation 3 (by decide))

/-- The frame operator `B - μ` on `H_j × H_j³`. -/
abbrev frameBSub (j : ℕ) (μ : ℝ) :
    Module.End ℝ (Fischer.harmonic (σ := Fin 4) j × (Fin 3 → Fischer.harmonic (σ := Fin 4) j)) :=
  frameB (frameOp j) - μ • LinearMap.id

theorem bridge_frameBSub (j : ℕ) (μ : ℝ)
    (w : Fischer.harmonic (σ := Fin 4) j × (Fin 3 → Fischer.harmonic (σ := Fin 4) j)) :
    bridge j (frameBSub j μ w) = BS (bridge j w) - μ • bridge j w := by
  rw [LinearMap.sub_apply, map_sub, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    evenSignatureOperator3_bridge]

theorem evenPair_sub_smul_symm (μ : ℝ)
    (u v : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) :
    evenPair u (BS v - μ • v) = evenPair (BS u - μ • u) v := by
  rw [evenPair_sub_right, evenPair_smul_right, evenPair_comm (BS u - μ • u), evenPair_sub_right,
    evenPair_smul_right, evenPair_comm v (BS u), evenPair_evenSigOp,
    evenPair_comm v u]

/-- Harmonic polynomial eigenvectors of the frame form give eigenforms of `B`. -/
theorem bridge_mem_eigenspace (j : ℕ) (μ : ℝ)
    {w : Fischer.harmonic (σ := Fin 4) j × (Fin 3 → Fischer.harmonic (σ := Fin 4) j)}
    (hw : w ∈ LinearMap.ker (frameBSub j μ)) : bridge j w ∈ sphereEvenEigenspace μ := by
  rw [sphereEvenEigenspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, ← bridge_frameBSub, LinearMap.mem_ker.mp hw, map_zero]

/-- `H_j × H_j³ = ker (B - μ) ⊕ range (B - μ)` for the frame form. -/
theorem ker_sup_range_frameBSub (j : ℕ) (μ : ℝ) :
    LinearMap.ker (frameBSub j μ) ⊔ LinearMap.range (frameBSub j μ) = ⊤ := by
  have hinf : LinearMap.ker (frameBSub j μ) ⊓ LinearMap.range (frameBSub j μ) = ⊥ := by
    rw [eq_bot_iff]
    rintro k ⟨hk, ⟨w, rfl⟩⟩
    rw [Submodule.mem_bot]
    apply bridge_injective j
    rw [map_zero]
    have ha : bridge j (frameBSub j μ w) = BS (bridge j w) - μ • bridge j w :=
      bridge_frameBSub j μ w
    have hka : BS (bridge j (frameBSub j μ w)) - μ • bridge j (frameBSub j μ w) = 0 := by
      rw [← bridge_frameBSub, LinearMap.mem_ker.mp hk, map_zero]
    have h0 : evenPair (bridge j (frameBSub j μ w)) (bridge j (frameBSub j μ w)) = 0 := by
      conv_lhs => arg 2; rw [ha]
      rw [evenPair_sub_smul_symm, hka, evenPair_comm, evenPair_zero_right]
    exact eq_zero_of_evenPair_self _ h0.le
  have hdim := LinearMap.finrank_range_add_finrank_ker (frameBSub j μ)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (frameBSub j μ))
    (LinearMap.range (frameBSub j μ))
  rw [hinf, finrank_bot, add_zero] at hsup
  apply Submodule.eq_top_of_finrank_eq
  rw [hsup]
  omega

theorem exists_ker_add_frameBSub (j : ℕ) (μ : ℝ)
    (w : Fischer.harmonic (σ := Fin 4) j × (Fin 3 → Fischer.harmonic (σ := Fin 4) j)) :
    ∃ k ∈ LinearMap.ker (frameBSub j μ), ∃ w', w = k + frameBSub j μ w' := by
  have hw : w ∈ LinearMap.ker (frameBSub j μ) ⊔ LinearMap.range (frameBSub j μ) := by
    rw [ker_sup_range_frameBSub]
    trivial
  obtain ⟨k, hk, r, ⟨w', rfl⟩, hsum⟩ := Submodule.mem_sup.mp hw
  exact ⟨k, hk, w', hsum.symm⟩

/-- Against an eigenform, only the kernel part of a harmonic polynomial form contributes. -/
theorem evenPair_bridge_of_eigen {μ : ℝ}
    {u : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2} (hu : BS u = μ • u) (j : ℕ)
    (w : Fischer.harmonic (σ := Fin 4) j × (Fin 3 → Fischer.harmonic (σ := Fin 4) j)) :
    ∃ k ∈ LinearMap.ker (frameBSub j μ), evenPair u (bridge j w) = evenPair u (bridge j k) := by
  obtain ⟨k, hk, w', rfl⟩ := exists_ker_add_frameBSub j μ w
  refine ⟨k, hk, ?_⟩
  rw [map_add, evenPair_add_right, bridge_frameBSub, evenPair_sub_smul_symm, hu, sub_self,
    evenPair_comm 0, evenPair_zero_right, add_zero]

/-- **Completeness.** An eigenform of `B` orthogonal to the harmonic polynomial eigenforms of the
same eigenvalue vanishes. -/
theorem eq_zero_of_eigen_of_orthogonal {μ : ℝ}
    {u : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2} (hu : BS u = μ • u)
    (h : ∀ j, ∀ k ∈ LinearMap.ker (frameBSub j μ), evenPair u (bridge j k) = 0) : u = 0 :=
  eq_zero_of_evenPair_polyForm u fun F G =>
    evenPair_polyForm_eq_zero u (fun j w => by
      obtain ⟨k, hk, e⟩ := evenPair_bridge_of_eigen hu j w
      rw [e]
      exact h j k hk) F G

theorem eigen_of_mem_eigenspace {μ : ℝ}
    {u : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2}
    (hu : u ∈ sphereEvenEigenspace μ) : BS u = μ • u := by
  rw [sphereEvenEigenspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero] at hu
  exact hu

/-- If no harmonic degree has the eigenvalue `μ`, then `μ` is not an eigenvalue of `B` on `S³`. -/
theorem sphereEvenEigenspace_eq_bot {μ : ℝ}
    (h : ∀ j, LinearMap.ker (frameBSub j μ) = ⊥) : sphereEvenEigenspace μ = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [Submodule.mem_bot]
  refine eq_zero_of_eigen_of_orthogonal (eigen_of_mem_eigenspace hu) fun j k hk => ?_
  rw [h j, Submodule.mem_bot] at hk
  rw [hk, map_zero, evenPair_zero_right]

/-- **The eigenspaces of `B` on the round `S³`.** If the eigenvalue `μ` occurs (in the frame
form) only in harmonic degree `j₀`, the `μ`-eigenspace of `B` is the image of the frame
eigenspace on `H_{j₀} × H_{j₀}³`. -/
theorem sphereEvenEigenspace_eq_map {μ : ℝ} (j₀ : ℕ)
    (h : ∀ j ≠ j₀, LinearMap.ker (frameBSub j μ) = ⊥) :
    sphereEvenEigenspace μ = (LinearMap.ker (frameBSub j₀ μ)).map (bridge j₀) := by
  refine le_antisymm (fun u hu => ?_) ?_
  · have hyL := Submodule.starProjection_apply_mem
      (((LinearMap.ker (frameBSub j₀ μ)).map (bridge j₀)).map (evenFormToL2 gS))
      (evenFormToL2 gS u)
    obtain ⟨p, hpK, hpy⟩ := Submodule.mem_map.mp hyL
    obtain ⟨k₀, hk₀, rfl⟩ := Submodule.mem_map.mp hpK
    have hpE := bridge_mem_eigenspace j₀ μ hk₀
    have hdiff : u - bridge j₀ k₀ = 0 := by
      refine eq_zero_of_eigen_of_orthogonal (μ := μ) ?_ fun j k hk => ?_
      · rw [map_sub, eigen_of_mem_eigenspace hu,
          eigen_of_mem_eigenspace hpE, smul_sub]
      · by_cases hj : j = j₀
        · subst hj
          have hmem : evenFormToL2 gS (bridge j k) ∈
              ((LinearMap.ker (frameBSub j μ)).map (bridge j)).map (evenFormToL2 gS) :=
            Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hk)
          have h0 := Submodule.starProjection_inner_eq_zero
            (K := ((LinearMap.ker (frameBSub j μ)).map (bridge j)).map (evenFormToL2 gS))
            (evenFormToL2 gS u) _ hmem
          rw [← hpy, ← map_sub, inner_evenFormToL2] at h0
          exact h0
        · rw [h j hj, Submodule.mem_bot] at hk
          rw [hk, map_zero, evenPair_zero_right]
    rw [sub_eq_zero] at hdiff
    rw [hdiff]
    exact hpK
  · rw [Submodule.map_le_iff_le_comap]
    intro k hk
    exact bridge_mem_eigenspace j₀ μ hk

end SphereHarmonic

end IndexTheory

end

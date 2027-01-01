import IndexTheory.Geometry.TwoSidedSphereBridge
import IndexTheory.Geometry.SpaceFormEtaCotangent

/-!
# Traces of two-sided isometries on the eigenspaces of `B` on the round `S³`

For unit quaternions `a, b` and the isometry `R(x) = a x b̄`, the traces of `R^*` on the
eigenspaces of the odd signature operator `B` on the round three-sphere are
* `tr(R^* | E_{n+2}) = U_{n+2}(Re a) U_n(Re b)` (`trace_twoSided_A`),
* `tr(R^* | E_{-(n+2)}) = U_n(Re a) U_{n+2}(Re b)` (`trace_twoSided_B`), `tr(R^* | E_{-1}) = 0`,
* `tr(R^* | E_{±√((n+1)(n+3))}) = U_{n+1}(Re a) U_{n+1}(Re b)` (`trace_twoSided_P`, `_N`).

The factorization `(j + 1) tr(R^*) = tr(L_a^*) U_j(Re b)` comes from `trace_ker_rotW_factor`; the
left traces `tr(L_a^* | E_μ) = tr(R_a^* | E_{-μ})` come from conjugation `x ↦ x̄`, which reverses
the orientation and turns left into right multiplication (`trace_eigenPull_left`); the right
traces are those of the right action (`trace_eigenPull_right`).
-/

noncomputable section

open Set Metric Bundle Manifold Module DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff Topology RealInnerProductSpace Quaternion

namespace IndexTheory

namespace TwoSidedBridge

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance qspFactT2 : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

open MvPolynomial HarmonicFrame SphericalCotangentDefect FrameAlgebra SphereHarmonic TwoSidedChar
open SpaceFormEta

/-! ### Quaternion conjugation -/

/-- Quaternion conjugation as a linear isometry of `ℍ`. -/
def starIso : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun := star
  invFun := star
  map_add' := star_add
  map_smul' c x := by ext <;> simp
  left_inv := star_star
  right_inv := star_star
  norm_map' x := by
    have h := Quaternion.normSq_star x
    rw [Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self] at h
    exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp h

/-- Quaternion conjugation `x ↦ x̄` on `ℝ⁴`. -/
def conjIso : E4 ≃ₗᵢ[ℝ] E4 :=
  (Quaternion.linearIsometryEquivTuple.symm.trans starIso).trans
    Quaternion.linearIsometryEquivTuple

theorem conjIso_apply (y : E4) :
    conjIso y = Quaternion.linearIsometryEquivTuple
      (star (Quaternion.linearIsometryEquivTuple.symm y)) := rfl

theorem conjIso_conjIso (y : E4) : conjIso (conjIso y) = y := by
  rw [conjIso_apply, conjIso_apply, LinearIsometryEquiv.symm_apply_apply, star_star,
    LinearIsometryEquiv.apply_symm_apply]

theorem det_conjIso : LinearMap.det (conjIso.toLinearEquiv : E4 →ₗ[ℝ] E4) = -1 := by
  have hM : standardMatrix (conjIso.toLinearEquiv : E4 →ₗ[ℝ] E4) =
      Matrix.diagonal ![1, -1, -1, -1] := by
    ext i k
    rw [standardMatrix_apply]
    change conjIso (EuclideanSpace.single k 1) i = _
    fin_cases i <;> fin_cases k <;> simp [conjIso_apply]
  rw [← det_standardMatrix, hM, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

theorem isTwoSided_right (u : unitary ℍ) : IsTwoSided (quaternionRightAction u) 1 u := by
  intro y
  change Quaternion.linearIsometryEquivTuple
      (Quaternion.linearIsometryEquivTuple.symm y * star (u : ℍ)) = _
  rw [one_mul]

theorem isTwoSided_left (u : unitary ℍ) : IsTwoSided (quaternionLeftAction u) u 1 := by
  intro y
  change Quaternion.linearIsometryEquivTuple
      ((u : ℍ) * Quaternion.linearIsometryEquivTuple.symm y) = _
  rw [star_one, mul_one]

/-- Conjugation turns left multiplication into right multiplication: `conj(u x) = x̄ ū`. -/
theorem conjIso_left (u : unitary ℍ) (y : E4) :
    conjIso (quaternionLeftAction u y) = quaternionRightAction u (conjIso y) := by
  change Quaternion.linearIsometryEquivTuple (star (Quaternion.linearIsometryEquivTuple.symm
      (Quaternion.linearIsometryEquivTuple ((u : ℍ) * Quaternion.linearIsometryEquivTuple.symm y))))
    = Quaternion.linearIsometryEquivTuple (Quaternion.linearIsometryEquivTuple.symm
      (Quaternion.linearIsometryEquivTuple (star (Quaternion.linearIsometryEquivTuple.symm y))) *
        star (u : ℍ))
  rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, star_mul]

/-! ### Pullbacks by compositions -/

theorem pullback_congr_fun' {k : ℕ} {f f' : S3 → S3} (hff : f = f')
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hf' : ContMDiff (𝓡 3) (𝓡 3) ∞ f')
    (α : DifferentialForm (𝓡 3) S3 k) :
    DifferentialForm.pullback f hf α = DifferentialForm.pullback f' hf' α := by
  subst hff
  rfl

theorem evenPullback_comm {f g f' g' : S3 → S3} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) (hf' : ContMDiff (𝓡 3) (𝓡 3) ∞ f')
    (hg' : ContMDiff (𝓡 3) (𝓡 3) ∞ g') (hcomp : g ∘ f = g' ∘ f')
    (u : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) :
    evenPullback hf (evenPullback hg u) = evenPullback hf' (evenPullback hg' u) := by
  obtain ⟨u1, u2⟩ := u
  have e : ∀ (k : ℕ) (α : DifferentialForm (𝓡 3) S3 k),
      DifferentialForm.pullback f hf (DifferentialForm.pullback g hg α) =
        DifferentialForm.pullback f' hf' (DifferentialForm.pullback g' hg' α) := fun k α => by
    rw [← DifferentialForm.pullback_comp, ← DifferentialForm.pullback_comp]
    exact pullback_congr_fun' hcomp (hg.comp hf) (hg'.comp hf') α
  exact Prod.ext (e 0 u1) (e 2 u2)

theorem evenPullback_conj_conj (u : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) :
    evenPullback (sphereDiffeo (n := 3) conjIso).contMDiff
      (evenPullback (sphereDiffeo (n := 3) conjIso).contMDiff u) = u := by
  have hinv : (sphereDiffeo (n := 3) conjIso ∘ sphereDiffeo (n := 3) conjIso : S3 → S3) = id := by
    funext x
    apply Subtype.ext
    simp [conjIso_conjIso]
  obtain ⟨u1, u2⟩ := u
  have e : ∀ (k : ℕ) (α : DifferentialForm (𝓡 3) S3 k),
      DifferentialForm.pullback (sphereDiffeo (n := 3) conjIso)
        (sphereDiffeo (n := 3) conjIso).contMDiff
        (DifferentialForm.pullback (sphereDiffeo (n := 3) conjIso)
          (sphereDiffeo (n := 3) conjIso).contMDiff α) = α := fun k α => by
    rw [← DifferentialForm.pullback_comp, pullback_congr_fun' hinv _ contMDiff_id,
      DifferentialForm.pullback_id]
  exact Prod.ext (e 0 u1) (e 2 u2)

/-- Conjugation reverses the orientation, so it anticommutes with `B`. -/
theorem evenSig_conjPull (u : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) :
    evenSignatureOperator3 (roundMetric (E := E4) (n := 3)) (sphereOrientation 3 (by decide))
        (evenPullback (sphereDiffeo (n := 3) conjIso).contMDiff u) =
      -evenPullback (sphereDiffeo (n := 3) conjIso).contMDiff
        (evenSignatureOperator3 (roundMetric (E := E4) (n := 3))
          (sphereOrientation 3 (by decide)) u) := by
  rw [evenPullback_apply, evenPullback_apply]
  exact evenSignatureOperator3_pullback_of_reverses (roundMetric (E := E4) (n := 3))
    (roundMetric (E := E4) (n := 3)) (sphereOrientation 3 (by decide))
    (sphereOrientation 3 (by decide)) (sphereDiffeo (n := 3) conjIso).contMDiff
    (sphereDiffeo (n := 3) conjIso).isLocalDiffeomorph (sphereDiffeo_roundMetric_isometry conjIso)
    (sphereDiffeo_reverses conjIso det_conjIso) u

theorem conjPull_mem {ν : ℝ} {v} (hv : v ∈ sphereEvenEigenspace ν) :
    evenPullback (sphereDiffeo (n := 3) conjIso).contMDiff v ∈ sphereEvenEigenspace (-ν) := by
  simp only [sphereEvenEigenspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero] at hv ⊢
  rw [evenSig_conjPull, hv, map_smul, neg_smul]

/-- **Left traces from right traces.** `tr(L_u^* | E_μ) = tr(R_u^* | E_{-μ})`. -/
theorem trace_eigenPull_left (u : unitary ℍ) (μ : ℝ)
    (hL : LinearMap.det ((quaternionLeftAction u).toLinearEquiv : E4 →ₗ[ℝ] E4) = 1)
    (hR : LinearMap.det ((quaternionRightAction u).toLinearEquiv : E4 →ₗ[ℝ] E4) = 1) :
    LinearMap.trace ℝ (sphereEvenEigenspace μ) (eigenPull (quaternionLeftAction u) hL μ) =
      LinearMap.trace ℝ (sphereEvenEigenspace (-μ))
        (eigenPull (quaternionRightAction u) hR (-μ)) := by
  let P := evenPullback (sphereDiffeo (n := 3) conjIso).contMDiff
  let e1 : sphereEvenEigenspace (-μ) →ₗ[ℝ] sphereEvenEigenspace μ :=
    P.restrict fun v hv => by
      have := conjPull_mem hv
      rwa [neg_neg] at this
  let e2 : sphereEvenEigenspace μ →ₗ[ℝ] sphereEvenEigenspace (-μ) :=
    P.restrict fun v hv => conjPull_mem hv
  have h12 : e1.comp e2 = LinearMap.id :=
    LinearMap.ext fun v => Subtype.ext (evenPullback_conj_conj v.1)
  have h21 : e2.comp e1 = LinearMap.id :=
    LinearMap.ext fun v => Subtype.ext (evenPullback_conj_conj v.1)
  have hcomp : (sphereDiffeo (n := 3) conjIso ∘ sphereDiffeo (n := 3) (quaternionLeftAction u) :
      S3 → S3) = sphereDiffeo (n := 3) (quaternionRightAction u) ∘
        sphereDiffeo (n := 3) conjIso := by
    funext x
    apply Subtype.ext
    simp only [Function.comp_apply, sphereDiffeo_coe]
    exact conjIso_left u x
  refine trace_eq_of_intertwine (LinearEquiv.ofLinearMap e1 e2 h12 h21) _ _ fun m => ?_
  apply Subtype.ext
  exact evenPullback_comm _ _ _ _ hcomp m.1

/-! ### Identifications in the frame model -/

theorem trace_restrict_congr {V : Type*} [AddCommGroup V] [Module ℝ V] {T T' : Module.End ℝ V}
    (hTT : T = T') {p : Submodule ℝ V} (h : ∀ v ∈ p, T v ∈ p) (h' : ∀ v ∈ p, T' v ∈ p) :
    LinearMap.trace ℝ p (T.restrict h) = LinearMap.trace ℝ p (T'.restrict h') := by
  subst hTT
  rfl

theorem adMat_one : adMat 1 = 1 := by
  ext r s
  fin_cases r <;> fin_cases s <;> simp [adMat, imVec, unitQ]

theorem rotW_one {H : Type*} [AddCommGroup H] [Module ℝ H] (L : Module.End ℝ H) :
    rotW 1 L = liftW L := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨F, G⟩ := w
  rw [rotW_apply, liftW_apply]
  refine Prod.ext rfl (funext fun s => ?_)
  simp [Matrix.one_apply]

theorem rightSubst_one (j : ℕ) (h1 : Quaternion.normSq (1 : ℍ) = 1) : rightSubst h1 j = 1 := by
  refine LinearMap.ext fun P => Subtype.ext ?_
  rw [Fischer.substHarm_apply, SU2Character.rightConjMulMatrix_one, Fischer.linSubst_one]
  rfl

/-! ### Traces of the right action -/

theorem trace_eigenPull_right (u : unitary ℍ)
    (hdet : LinearMap.det ((quaternionRightAction u).toLinearEquiv : E4 →ₗ[ℝ] E4) = 1) (μ : ℝ)
    (j₀ : ℕ) (hμ : ∀ j ≠ j₀, LinearMap.ker (frameBSub j μ) = ⊥) :
    LinearMap.trace ℝ (sphereEvenEigenspace μ) (eigenPull (quaternionRightAction u) hdet μ) =
      if j₀ = 0 then
        (if μ = 2 then 3 * (((j₀ : ℝ) + 1) * chU (u : ℍ).re j₀) else
          if μ = 0 then ((j₀ : ℝ) + 1) * chU (u : ℍ).re j₀ else 0)
      else if μ = j₀ + 2 then ((j₀ : ℝ) + 3) / (j₀ + 1) * (((j₀ : ℝ) + 1) * chU (u : ℍ).re j₀)
      else if μ = -j₀ then ((j₀ : ℝ) - 1) / (j₀ + 1) * (((j₀ : ℝ) + 1) * chU (u : ℍ).re j₀)
      else if μ ^ 2 = j₀ * (j₀ + 2) then ((j₀ : ℝ) + 1) * chU (u : ℍ).re j₀ else 0 := by
  have hu := normSq_eq_one_of_mem_unitary u.2
  have h1 : Quaternion.normSq (1 : ℍ) = 1 := by simp
  have hL : ∀ s v, rightSubst hu j₀ (frameOp j₀ s v) = frameOp j₀ s (rightSubst hu j₀ v) :=
    fun s v => substHarm_frameOp hu j₀ s v
  rw [trace_eigenPull_twoSided (isTwoSided_right u) h1 hu μ j₀ hμ,
    trace_restrict_congr (show rotW (adMat 1) (leftSubst j₀ 1 * rightSubst hu j₀) =
      liftW (rightSubst hu j₀) by rw [adMat_one, rotW_one, leftSubst_one, one_mul]) _
      (mapsTo_ker_sub_smul _ _ (liftW_frameB _ hL) μ),
    trace_ker_frameB_harmonic_any _ _ hL, SU2Character.trace_harm_rightConj hu j₀]

theorem trace_right_A (u : unitary ℍ) (hdet) (n : ℕ) :
    LinearMap.trace ℝ (sphereEvenEigenspace ((n : ℝ) + 2))
        (eigenPull (quaternionRightAction u) hdet ((n : ℝ) + 2)) =
      ((n : ℝ) + 3) * chU (u : ℍ).re n := by
  rw [trace_eigenPull_right u hdet _ n
      (fun j hj => ker_frameBSub_eq_bot fun hs => hj (inSpec_A hs))]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : n ≠ 0 := hn.ne'
    rw [ite_eq_right hn0, ite_eq_left rfl]
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

theorem trace_right_B (u : unitary ℍ) (hdet) (n : ℕ) :
    LinearMap.trace ℝ (sphereEvenEigenspace (-((n : ℝ) + 1)))
        (eigenPull (quaternionRightAction u) hdet (-((n : ℝ) + 1))) =
      (n : ℝ) * chU (u : ℍ).re (n + 1) := by
  rw [trace_eigenPull_right u hdet _ (n + 1)
      (fun j hj => ker_frameBSub_eq_bot fun hs => hj (inSpec_B hs))]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (by push_cast; linarith),
    ite_eq_left (by push_cast; ring)]
  have : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  push_cast
  ring

theorem trace_right_P (u : unitary ℍ) (hdet) (n : ℕ) :
    LinearMap.trace ℝ (sphereEvenEigenspace (sqrtEig n))
        (eigenPull (quaternionRightAction u) hdet (sqrtEig n)) =
      ((n : ℝ) + 2) * chU (u : ℍ).re (n + 1) := by
  rw [trace_eigenPull_right u hdet _ (n + 1)
      (fun j hj => ker_frameBSub_eq_bot fun hs => hj (inSpec_P hs))]
  obtain ⟨b1, b2⟩ := sqrtEig_bounds n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (by push_cast; linarith),
    ite_eq_right (by push_cast; linarith), ite_eq_left (by rw [sqrtEig_sq]; push_cast; ring)]
  push_cast
  ring

theorem trace_right_N (u : unitary ℍ) (hdet) (n : ℕ) :
    LinearMap.trace ℝ (sphereEvenEigenspace (-sqrtEig n))
        (eigenPull (quaternionRightAction u) hdet (-sqrtEig n)) =
      ((n : ℝ) + 2) * chU (u : ℍ).re (n + 1) := by
  rw [trace_eigenPull_right u hdet _ (n + 1)
      (fun j hj => ker_frameBSub_eq_bot fun hs => hj (inSpec_N hs))]
  obtain ⟨b1, b2⟩ := sqrtEig_bounds n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (by push_cast; linarith),
    ite_eq_right (by push_cast; linarith),
    ite_eq_left (by rw [neg_sq, sqrtEig_sq]; push_cast; ring)]
  push_cast
  ring

/-! ### Traces of two-sided isometries -/

/-- **Factorization on `S³`.** If `μ` occurs only in degree `j₀`, then
`(j₀ + 1) tr(R^* | E_μ) = tr(L_u^* | E_μ) U_{j₀}(Re v)` for `R(x) = u x v̄`. -/
theorem trace_eigenPull_factor {R : E4 ≃ₗᵢ[ℝ] E4} (u v : unitary ℍ)
    (h : IsTwoSided R u v) (hdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1)
    (hL : LinearMap.det ((quaternionLeftAction u).toLinearEquiv : E4 →ₗ[ℝ] E4) = 1)
    (μ : ℝ) (j₀ : ℕ) (hμ : ∀ j ≠ j₀, LinearMap.ker (frameBSub j μ) = ⊥) :
    ((j₀ : ℝ) + 1) * LinearMap.trace ℝ (sphereEvenEigenspace μ) (eigenPull R hdet μ) =
      LinearMap.trace ℝ (sphereEvenEigenspace μ) (eigenPull (quaternionLeftAction u) hL μ) *
        chU (v : ℍ).re j₀ := by
  have hu := normSq_eq_one_of_mem_unitary u.2
  have hv := normSq_eq_one_of_mem_unitary v.2
  have h1 : Quaternion.normSq (1 : ℍ) = 1 := by simp
  have hT : ∀ w, rotW (adMat u) (leftSubst j₀ u) (frameB (frameOp j₀) w) =
      frameB (frameOp j₀) (rotW (adMat u) (leftSubst j₀ u) w) := fun w => by
    have := rotW_twoSided_frameB j₀ (isTwoSided_left u) hu h1 w
    rwa [rightSubst_one, mul_one] at this
  rw [trace_eigenPull_twoSided h hu hv μ j₀ hμ,
    trace_eigenPull_twoSided (isTwoSided_left u) hu h1 μ j₀ hμ,
    trace_restrict_congr (show rotW (adMat u) (leftSubst j₀ u * rightSubst h1 j₀) =
      rotW (adMat u) (leftSubst j₀ u) by rw [rightSubst_one, mul_one]) _
      (mapsTo_ker_sub_smul _ _ hT μ)]
  exact trace_ker_rotW_factor j₀ μ (adMat u) u hv hT

theorem det_left (u : unitary ℍ) :
    LinearMap.det ((quaternionLeftAction u).toLinearEquiv : E4 →ₗ[ℝ] E4) = 1 :=
  det_twoSided (isTwoSided_left u) (normSq_eq_one_of_mem_unitary u.2) (by simp)

theorem trace_twoSided_A {R : E4 ≃ₗᵢ[ℝ] E4} (u v : unitary ℍ) (h : IsTwoSided R u v)
    (hdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1) (n : ℕ) :
    LinearMap.trace ℝ (sphereEvenEigenspace ((n : ℝ) + 2)) (eigenPull R hdet ((n : ℝ) + 2)) =
      chU (u : ℍ).re (n + 2) * chU (v : ℍ).re n := by
  have hf := trace_eigenPull_factor u v h hdet (det_left u) _ n
    (fun j hj => ker_frameBSub_eq_bot fun hs => hj (inSpec_A hs))
  rw [trace_eigenPull_left u _ (det_left u) (det_quaternionRightAction u),
    show -((n : ℝ) + 2) = -(((n + 1 : ℕ) : ℝ) + 1) by push_cast; ring,
    trace_right_B] at hf
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf' : ((n : ℝ) + 1) * LinearMap.trace ℝ (sphereEvenEigenspace ((n : ℝ) + 2))
      (eigenPull R hdet ((n : ℝ) + 2)) =
      ((n : ℝ) + 1) * (chU (u : ℍ).re (n + 2) * chU (v : ℍ).re n) := by
    rw [hf]
    push_cast
    ring
  exact mul_left_cancel₀ hn hf'

theorem trace_twoSided_B {R : E4 ≃ₗᵢ[ℝ] E4} (u v : unitary ℍ) (h : IsTwoSided R u v)
    (hdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1) (n : ℕ) :
    LinearMap.trace ℝ (sphereEvenEigenspace (-((n : ℝ) + 2)))
        (eigenPull R hdet (-((n : ℝ) + 2))) =
      chU (u : ℍ).re n * chU (v : ℍ).re (n + 2) := by
  have hμe : -((n : ℝ) + 2) = -(((n + 1 : ℕ) : ℝ) + 1) := by
    push_cast
    ring
  have hf := trace_eigenPull_factor u v h hdet (det_left u) (-((n : ℝ) + 2)) (n + 2)
    (fun j hj => ker_frameBSub_eq_bot fun hs => hj (inSpec_B (n := n + 1) (by
      rw [hμe] at hs
      exact hs)))
  rw [trace_eigenPull_left u _ (det_left u) (det_quaternionRightAction u), neg_neg,
    trace_right_A] at hf
  have hn : ((n + 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hf' : (((n + 2 : ℕ) : ℝ) + 1) * LinearMap.trace ℝ (sphereEvenEigenspace (-((n : ℝ) + 2)))
      (eigenPull R hdet (-((n : ℝ) + 2))) =
      (((n + 2 : ℕ) : ℝ) + 1) * (chU (u : ℍ).re n * chU (v : ℍ).re (n + 2)) := by
    rw [hf]
    push_cast
    ring
  exact mul_left_cancel₀ hn hf'

theorem trace_twoSided_B0 {R : E4 ≃ₗᵢ[ℝ] E4} (u v : unitary ℍ) (h : IsTwoSided R u v)
    (hdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1) :
    LinearMap.trace ℝ (sphereEvenEigenspace (-1)) (eigenPull R hdet (-1)) = 0 := by
  have hf := trace_eigenPull_factor u v h hdet (det_left u) (-1) 1
    (fun j hj => ker_frameBSub_eq_bot fun hs => hj (by
      have := inSpec_B (n := 0) (by simpa using hs)
      omega))
  rw [trace_eigenPull_left u _ (det_left u) (det_quaternionRightAction u), neg_neg,
    trace_eigenPull_eq_zero _ 1 (fun j => ker_frameBSub_eq_bot fun hs => by
      unfold InSpec at hs
      split_ifs at hs with hj
      · rcases hs with hs | hs <;> norm_num at hs
      · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
        rcases hs with hs | hs | hs
        · linarith
        · linarith
        · nlinarith), zero_mul] at hf
  have h2 : ((1 : ℕ) : ℝ) + 1 ≠ 0 := by norm_num
  exact (mul_eq_zero.mp hf).resolve_left h2

theorem trace_twoSided_P {R : E4 ≃ₗᵢ[ℝ] E4} (u v : unitary ℍ) (h : IsTwoSided R u v)
    (hdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1) (n : ℕ) :
    LinearMap.trace ℝ (sphereEvenEigenspace (sqrtEig n)) (eigenPull R hdet (sqrtEig n)) =
      chU (u : ℍ).re (n + 1) * chU (v : ℍ).re (n + 1) := by
  have hf := trace_eigenPull_factor u v h hdet (det_left u) _ (n + 1)
    (fun j hj => ker_frameBSub_eq_bot fun hs => hj (inSpec_P hs))
  rw [trace_eigenPull_left u _ (det_left u) (det_quaternionRightAction u), trace_right_N] at hf
  have hn : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hf' : (((n + 1 : ℕ) : ℝ) + 1) * LinearMap.trace ℝ (sphereEvenEigenspace (sqrtEig n))
      (eigenPull R hdet (sqrtEig n)) =
      (((n + 1 : ℕ) : ℝ) + 1) * (chU (u : ℍ).re (n + 1) * chU (v : ℍ).re (n + 1)) := by
    rw [hf]
    push_cast
    ring
  exact mul_left_cancel₀ hn hf'

theorem trace_twoSided_N {R : E4 ≃ₗᵢ[ℝ] E4} (u v : unitary ℍ) (h : IsTwoSided R u v)
    (hdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1) (n : ℕ) :
    LinearMap.trace ℝ (sphereEvenEigenspace (-sqrtEig n)) (eigenPull R hdet (-sqrtEig n)) =
      chU (u : ℍ).re (n + 1) * chU (v : ℍ).re (n + 1) := by
  have hf := trace_eigenPull_factor u v h hdet (det_left u) _ (n + 1)
    (fun j hj => ker_frameBSub_eq_bot fun hs => hj (inSpec_N hs))
  rw [trace_eigenPull_left u _ (det_left u) (det_quaternionRightAction u), neg_neg,
    trace_right_P] at hf
  have hn : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hf' : (((n + 1 : ℕ) : ℝ) + 1) * LinearMap.trace ℝ (sphereEvenEigenspace (-sqrtEig n))
      (eigenPull R hdet (-sqrtEig n)) =
      (((n + 1 : ℕ) : ℝ) + 1) * (chU (u : ℍ).re (n + 1) * chU (v : ℍ).re (n + 1)) := by
    rw [hf]
    push_cast
    ring
  exact mul_left_cancel₀ hn hf'

end TwoSidedBridge

end IndexTheory

end

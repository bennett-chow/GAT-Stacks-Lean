import IndexTheory.Geometry.SphereHarmonic
import IndexTheory.Algebra.TwoSidedFrameTrace

/-!
# Two-sided isometries of the round three-sphere and harmonic polynomial forms

An isometry `R` of `ℝ⁴ = ℍ` of the form `x ↦ a x b̄` (`IsTwoSided R a b`, `a, b` unit quaternions)
pulls the ambient two-covectors `Ψ^r(v, w) = ⟨e_r v, w⟩` back to `Σ_s Ad(ā)_{rs} Ψ^s`
(`quatTwoCovector_twoSided`). On the harmonic polynomial even forms it acts by
`rotW (adMat a) (L_a ∘ R_b)` (`evenPullback_bridge_twoSided`), which therefore commutes with the
frame form of `B` (`rotW_twoSided_frameB`). The trace of the pullback on an eigenspace of `B` on
`S³` is the trace of `rotW (adMat a) (L_a ∘ R_b)` on the frame eigenspace
(`trace_eigenPull_twoSided`).
-/

noncomputable section

open Set Metric Bundle Manifold Module DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff Topology RealInnerProductSpace Quaternion

namespace IndexTheory

namespace TwoSidedBridge

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance qspFactT : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

open MvPolynomial HarmonicFrame SphericalCotangentDefect FrameAlgebra SphereHarmonic TwoSidedChar

/-! ### Two-sided isometries -/

/-- `R` is the isometry `x ↦ a x b̄` of `ℝ⁴ = ℍ`. -/
def IsTwoSided (R : E4 ≃ₗᵢ[ℝ] E4) (a b : ℍ) : Prop :=
  ∀ y, R y = Quaternion.linearIsometryEquivTuple
    (a * Quaternion.linearIsometryEquivTuple.symm y * star b)

/-- The imaginary coordinates of a quaternion. -/
def imVec (q : ℍ) : Fin 3 → ℝ := ![q.imI, q.imJ, q.imK]

/-- The matrix of `Ad(ā)`: `ā e_r a = Σ_s (adMat a)_{rs} e_s` (for `|a| = 1`). -/
def adMat (a : ℍ) : Matrix (Fin 3) (Fin 3) ℝ := fun r s => imVec (star a * unitQ r * a) s

theorem twoSided_coord {R : E4 ≃ₗᵢ[ℝ] E4} {a b : ℍ} (h : IsTwoSided R a b) (y : E4) (i : Fin 4) :
    R y i = ∑ k, twoMat a b i k * y k := by
  rw [h]
  fin_cases i <;>
    simp [twoMat, leftMulMatrix, rightConjMulMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem polyFun_linSubst_twoMat {R : E4 ≃ₗᵢ[ℝ] E4} {a b : ℍ} (h : IsTwoSided R a b)
    (P : MvPolynomial (Fin 4) ℝ) (y : E4) :
    polyFun (Fischer.linSubst (twoMat a b) P) y = polyFun P (R y) := by
  rw [polyFun_linSubst, polyFun]
  simp only [twoSided_coord h]

theorem polyFun_sum (P : Fin 3 → MvPolynomial (Fin 4) ℝ) (y : E4) :
    polyFun (∑ r, P r) y = ∑ r, polyFun (P r) y := by
  simp [polyFun]

theorem standardMatrix_twoSided {R : E4 ≃ₗᵢ[ℝ] E4} {a b : ℍ} (h : IsTwoSided R a b) :
    standardMatrix (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = twoMat a b := by
  ext i k
  rw [standardMatrix_apply]
  change R (EuclideanSpace.single k 1) i = _
  rw [twoSided_coord h]
  simp

theorem det_twoSided {R : E4 ≃ₗᵢ[ℝ] E4} {a b : ℍ} (h : IsTwoSided R a b)
    (ha : Quaternion.normSq a = 1) (hb : Quaternion.normSq b = 1) :
    LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1 := by
  rw [← det_standardMatrix, standardMatrix_twoSided h, twoMat, Matrix.det_mul,
    det_leftMulMatrix, det_rightConjMulMatrix, ha, hb]
  norm_num

/-- The key quaternion identity: `Re(e_r a X ā) = Σ_s Ad(ā)_{rs} Re(e_s X)`. -/
theorem re_unit_mul_adj (r : Fin 3) (a V W : ℍ) :
    (quatUnit r * a * V * star (a * W)).re = ∑ s, adMat a r s * (quatUnit s * V * star W).re := by
  fin_cases r <;>
    simp [quatUnit, adMat, imVec, unitQ, Fin.sum_univ_three] <;> ring

/-- **Pullback of the frame two-covectors** by `x ↦ a x b̄`. -/
theorem quatTwoCovector_twoSided {R : E4 ≃ₗᵢ[ℝ] E4} {a b : ℍ} (h : IsTwoSided R a b)
    (hb : Quaternion.normSq b = 1) (r : Fin 3) (v w : E4) :
    quatTwoCovector r ![R v, R w] = ∑ s, adMat a r s * quatTwoCovector s ![v, w] := by
  obtain ⟨V, rfl⟩ := Quaternion.linearIsometryEquivTuple.surjective v
  obtain ⟨W, rfl⟩ := Quaternion.linearIsometryEquivTuple.surjective w
  have hbb : star b * b = 1 := by
    rw [Quaternion.star_mul_self, hb]
    simp
  have e1 : quatUnit r * (a * V * star b) * star (a * W * star b) =
      quatUnit r * a * V * star (a * W) := by
    rw [star_mul (a * W) (star b), star_star]
    simp only [← mul_assoc]
    rw [mul_assoc _ (star b) b, hbb, mul_one]
  have h' : ∀ y, R y = Quaternion.linearIsometryEquivTuple
      (a * Quaternion.linearIsometryEquivTuple.symm y * star b) := h
  simp only [quatTwoCovector_apply, Matrix.cons_val_zero, Matrix.cons_val_one, quatUnitMul_apply,
    h', LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.inner_map_map,
    Quaternion.inner_def]
  rw [e1, re_unit_mul_adj]

/-! ### Pullback of frame-coefficient forms -/

/-- **Pullback of frame-coefficient even forms** by an isometry rotating the two-covectors. -/
theorem evenPullback_sphereForm_rot (R : E4 ≃ₗᵢ[ℝ] E4) (Mx : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : ∀ r v w, quatTwoCovector r ![R v, R w] = ∑ s, Mx r s * quatTwoCovector s ![v, w])
    (F : E4 → ℝ) (hF : ContDiff ℝ ∞ F) (G : Fin 3 → E4 → ℝ) (hG : ∀ r, ContDiff ℝ ∞ (G r)) :
    evenPullback (sphereDiffeo (n := 3) R).contMDiff (sphereEvenForm F hF G hG) =
      sphereEvenForm (fun y => F (R y)) (hF.comp R.contDiff)
        (fun s y => ∑ r, Mx r s * G r (R y))
        (fun _ => ContDiff.sum fun r _ => contDiff_const.mul ((hG r).comp R.contDiff)) := by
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
      (ambTwoForm (fun s y => ∑ r, Mx r s * G r (R y))
        fun _ => ContDiff.sum fun r _ => contDiff_const.mul ((hG r).comp R.contDiff)) x
        (fun m => mvfderiv (𝓡 3) ((↑) : S3 → E4) x (w m))
    have hd : ∀ m, mvfderiv (𝓡 3) ((↑) : S3 → E4) (sphereDiffeo (n := 3) R x)
        (mfderiv (𝓡 3) (𝓡 3) (sphereDiffeo (n := 3) R) x (w m)) =
        R (mvfderiv (𝓡 3) ((↑) : S3 → E4) x (w m)) := fun m =>
      mfderiv_incl_sphereDiffeo R x (w m)
    simp only [hd]
    change (∑ r, G r (R x) • quatTwoCovector r) _ =
      (∑ s, (∑ r, Mx r s * G r (R x)) • quatTwoCovector s) _
    have e1 : (fun m => R (mvfderiv (𝓡 3) ((↑) : S3 → E4) x (w m))) =
        ![R (mvfderiv (𝓡 3) ((↑) : S3 → E4) x (w 0)),
          R (mvfderiv (𝓡 3) ((↑) : S3 → E4) x (w 1))] := by
      funext m; fin_cases m <;> rfl
    have e2 : (fun m => mvfderiv (𝓡 3) ((↑) : S3 → E4) x (w m)) =
        ![mvfderiv (𝓡 3) ((↑) : S3 → E4) x (w 0), mvfderiv (𝓡 3) ((↑) : S3 → E4) x (w 1)] := by
      funext m; fin_cases m <;> rfl
    rw [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.sum_apply, e1, e2]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hR, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring

/-! ### The bridge and two-sided isometries -/

theorem leftSubst_mul_rightSubst_apply (j : ℕ) (a : ℍ) {b : ℍ} (hb : Quaternion.normSq b = 1)
    (P : Fischer.harmonic (σ := Fin 4) j) :
    ((leftSubst j a * rightSubst hb j) P : MvPolynomial (Fin 4) ℝ) =
      Fischer.linSubst (twoMat a b) P := by
  rw [Module.End.mul_apply, leftSubst_apply, Fischer.substHarm_apply, Fischer.linSubst_linSubst,
    twoMat, leftMul_comm_rightConj]

/-- **The bridge intertwines `x ↦ a x b̄` with `rotW (adMat a) (L_a ∘ R_b)`.** -/
theorem evenPullback_bridge_twoSided (j : ℕ) {R : E4 ≃ₗᵢ[ℝ] E4} {a b : ℍ}
    (h : IsTwoSided R a b) (hb : Quaternion.normSq b = 1)
    (w : Fischer.harmonic (σ := Fin 4) j × (Fin 3 → Fischer.harmonic (σ := Fin 4) j)) :
    evenPullback (sphereDiffeo (n := 3) R).contMDiff (bridge j w) =
      bridge j (rotW (adMat a) (leftSubst j a * rightSubst hb j) w) := by
  obtain ⟨F, G⟩ := w
  rw [bridge_apply, bridge_apply, polyForm, polyForm,
    evenPullback_sphereForm_rot R (adMat a) (quatTwoCovector_twoSided h hb), rotW_apply]
  refine (sphereEvenForm_eq_iff _ _ _ _ _ _ _ _).mpr ⟨fun x => ?_, fun s x => ?_⟩
  · simp only [leftSubst_mul_rightSubst_apply, polyFun_linSubst_twoMat h]
  · simp only [Submodule.coe_sum, Submodule.coe_smul, polyFun_sum, polyFun_smul,
      leftSubst_mul_rightSubst_apply, polyFun_linSubst_twoMat h]

theorem orientation_twoSided {R : E4 ≃ₗᵢ[ℝ] E4}
    (hdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1) (x : S3) :
    Orientation.map (Fin 3)
      (((sphereDiffeo (n := 3) R).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv ((sphereOrientation 3 (by decide)).orientation x) =
      (sphereOrientation 3 (by decide)).orientation (sphereDiffeo (n := 3) R x) := by
  have hL : (((sphereDiffeo (n := 3) R).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv =
      ((sphereDiffeo (n := 3) R).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv :=
    LinearEquiv.ext fun _ => rfl
  rw [hL]
  exact sphereDiffeo_preservesOrientation_of_det_eq_one R hdet x

/-- `B` commutes with the pullback by an orientation-preserving isometry. -/
theorem evenSig_evenPullback {R : E4 ≃ₗᵢ[ℝ] E4}
    (hdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1)
    (u : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) :
    evenSignatureOperator3 (roundMetric (E := E4) (n := 3)) (sphereOrientation 3 (by decide))
        (evenPullback (sphereDiffeo (n := 3) R).contMDiff u) =
      evenPullback (sphereDiffeo (n := 3) R).contMDiff
        (evenSignatureOperator3 (roundMetric (E := E4) (n := 3))
          (sphereOrientation 3 (by decide)) u) := by
  rw [evenPullback_apply, evenPullback_apply]
  exact evenSignatureOperator3_pullback (roundMetric (E := E4) (n := 3))
    (roundMetric (E := E4) (n := 3)) (sphereOrientation 3 (by decide))
    (sphereOrientation 3 (by decide)) (sphereDiffeo (n := 3) R).contMDiff
    (sphereDiffeo (n := 3) R).isLocalDiffeomorph (sphereDiffeo_roundMetric_isometry R)
    (orientation_twoSided hdet) u

/-- **The two-sided operator commutes with the frame form of `B`.** -/
theorem rotW_twoSided_frameB (j : ℕ) {R : E4 ≃ₗᵢ[ℝ] E4} {a b : ℍ} (h : IsTwoSided R a b)
    (ha : Quaternion.normSq a = 1) (hb : Quaternion.normSq b = 1)
    (w : Fischer.harmonic (σ := Fin 4) j × (Fin 3 → Fischer.harmonic (σ := Fin 4) j)) :
    rotW (adMat a) (leftSubst j a * rightSubst hb j) (frameB (frameOp j) w) =
      frameB (frameOp j) (rotW (adMat a) (leftSubst j a * rightSubst hb j) w) := by
  apply bridge_injective j
  rw [← evenPullback_bridge_twoSided j h hb, ← evenSignatureOperator3_bridge,
    ← evenSignatureOperator3_bridge, ← evenPullback_bridge_twoSided j h hb]
  exact (evenSig_evenPullback (det_twoSided h ha hb) _).symm

/-! ### Traces of two-sided pullbacks on the eigenspaces of `B` on `S³` -/

/-- The pullback by an orientation-preserving isometry preserves the eigenspaces of `B`. -/
theorem evenPullback_mem_eigenspace {R : E4 ≃ₗᵢ[ℝ] E4}
    (hdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1) (μ : ℝ) {u}
    (hu : u ∈ sphereEvenEigenspace μ) :
    evenPullback (sphereDiffeo (n := 3) R).contMDiff u ∈ sphereEvenEigenspace μ := by
  simp only [sphereEvenEigenspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero] at hu ⊢
  rw [evenSig_evenPullback hdet, hu, map_smul]

/-- The pullback by an orientation-preserving isometry on the `μ`-eigenspace of `B` on `S³`. -/
def eigenPull (R : E4 ≃ₗᵢ[ℝ] E4) (hdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1)
    (μ : ℝ) : Module.End ℝ (sphereEvenEigenspace μ) :=
  (evenPullback (sphereDiffeo (n := 3) R).contMDiff).restrict
    (fun _ hu => evenPullback_mem_eigenspace hdet μ hu)

/-- **Trace transfer for two-sided isometries.** If `μ` occurs in the frame form only in degree
`j₀`, the trace of the pullback by `x ↦ a x b̄` on the `μ`-eigenspace of `B` on `S³` is the trace
of `rotW (adMat a) (L_a ∘ R_b)` on the frame eigenspace in `H_{j₀} × H_{j₀}³`. -/
theorem trace_eigenPull_twoSided {R : E4 ≃ₗᵢ[ℝ] E4} {a b : ℍ} (h : IsTwoSided R a b)
    (ha : Quaternion.normSq a = 1) (hb : Quaternion.normSq b = 1) (μ : ℝ) (j₀ : ℕ)
    (hμ : ∀ j ≠ j₀, LinearMap.ker (frameBSub j μ) = ⊥) :
    LinearMap.trace ℝ (sphereEvenEigenspace μ) (eigenPull R (det_twoSided h ha hb) μ) =
      LinearMap.trace ℝ _ ((rotW (adMat a) (leftSubst j₀ a * rightSubst hb j₀)).restrict
        (mapsTo_ker_sub_smul (frameB (frameOp j₀)) _
          (rotW_twoSided_frameB j₀ h ha hb) μ)) := by
  have hmap := sphereEvenEigenspace_eq_map j₀ hμ
  let f : LinearMap.ker (frameBSub j₀ μ) →ₗ[ℝ] sphereEvenEigenspace μ :=
    ((bridge j₀).comp (LinearMap.ker (frameBSub j₀ μ)).subtype).codRestrict _
      (fun k => bridge_mem_eigenspace j₀ μ k.2)
  have hinj : Function.Injective f := fun x y hxy =>
    Subtype.ext (bridge_injective j₀ (congrArg Subtype.val hxy))
  have hsurj : Function.Surjective f := by
    rintro ⟨u, hu⟩
    rw [hmap] at hu
    obtain ⟨k, hk, rfl⟩ := Submodule.mem_map.mp hu
    exact ⟨⟨k, hk⟩, rfl⟩
  refine trace_eq_of_intertwine (M := LinearMap.ker (frameBSub j₀ μ))
    (N := sphereEvenEigenspace μ) (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩) _ _ fun m => ?_
  apply Subtype.ext
  exact evenPullback_bridge_twoSided j₀ h hb m

theorem trace_eigenPull_eq_zero {R : E4 ≃ₗᵢ[ℝ] E4}
    (hdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1) (μ : ℝ)
    (hμ : ∀ j, LinearMap.ker (frameBSub j μ) = ⊥) :
    LinearMap.trace ℝ (sphereEvenEigenspace μ) (eigenPull R hdet μ) = 0 := by
  have hbot := sphereEvenEigenspace_eq_bot hμ
  have : Subsingleton (sphereEvenEigenspace μ) := Submodule.subsingleton_iff_eq_bot.mpr hbot
  rw [show eigenPull R hdet μ = 0 from LinearMap.ext fun _ => Subsingleton.elim _ _]
  exact (LinearMap.trace ℝ (sphereEvenEigenspace μ)).map_zero

end TwoSidedBridge

end IndexTheory

end

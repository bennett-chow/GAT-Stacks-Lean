/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedCurvatureEigenline

/-! # The invariant trace-free lower curvature block

The construction uses the actual simple top-line projector and therefore does
not choose either lower eigenline. Its regularization is smooth also at a lower
eigenvalue tie. The diagonal computation fixes the normalization in §4.
-/
noncomputable section
open Matrix
open scoped ContDiff Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- Orthogonal complement of the actual top spectral line. -/
def lowerPlaneProjection (A : Mat) : Mat := 1 - topLineProjection A

/-- Trace-free part of the compression to the lower two-plane. -/
def traceFreeLowerBlock (A : Mat) : Mat :=
  let P := lowerPlaneProjection A
  let B := P * A * P
  B - (Matrix.trace B / 2) • P

/-- Squared lower eigenvalue gap, expressed without lower eigenvectors. -/
def lowerBlockSquaredGap (A : Mat) : ℝ :=
  2 * Matrix.trace (traceFreeLowerBlock A * traceFreeLowerBlock A)

/-- Smooth regularization used in the signed eigenvalue calculation. -/
def regularizedLowerBlockGap (ε : ℝ) (A : Mat) : ℝ :=
  Real.sqrt (lowerBlockSquaredGap A + ε ^ 2)

theorem traceFreeLowerBlock_contDiffAt {A : Mat}
    (hA : ContDiffAt ℝ ω topLineProjection A) :
    ContDiffAt ℝ ω traceFreeLowerBlock A := by
  have hP : ContDiffAt ℝ ω lowerPlaneProjection A := contDiffAt_const.sub hA
  have hB := (hP.mul contDiffAt_id).mul hP
  have htr : ContDiff ℝ ω (fun B : Mat => Matrix.trace B) := by
    exact (LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin 3) ℝ ℝ)).contDiff
  exact hB.sub (((htr.contDiffAt.comp A hB).div_const 2).smul hP)

theorem lowerBlockSquaredGap_contDiffAt {A : Mat}
    (hA : ContDiffAt ℝ ω topLineProjection A) :
    ContDiffAt ℝ ω lowerBlockSquaredGap A := by
  have hC := traceFreeLowerBlock_contDiffAt hA
  have htr : ContDiff ℝ ω (fun B : Mat => Matrix.trace B) := by
    exact (LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin 3) ℝ ℝ)).contDiff
  exact contDiffAt_const.mul (htr.contDiffAt.comp A (hC.mul hC))

theorem topLineProjection_transpose (A : Mat) :
    (topLineProjection A)ᵀ = topLineProjection A := by
  classical
  unfold topLineProjection
  split
  · ext i j
    simp [lineProjectionMatrix, Matrix.transpose_apply, mul_comm]
  · simp

theorem traceFreeLowerBlock_transpose {A : Mat} (hA : Aᵀ = A) :
    (traceFreeLowerBlock A)ᵀ = traceFreeLowerBlock A := by
  have hP : (lowerPlaneProjection A)ᵀ = lowerPlaneProjection A := by
    simp [lowerPlaneProjection, topLineProjection_transpose]
  simp [traceFreeLowerBlock, Matrix.transpose_mul, hP, hA, Matrix.mul_assoc]

/-- Symmetry makes the trace-square a sum of squares. -/
theorem lowerBlockSquaredGap_nonneg {A : Mat} (hA : Aᵀ = A) :
    0 ≤ lowerBlockSquaredGap A := by
  have hC := traceFreeLowerBlock_transpose hA
  have hentry (i j : Fin 3) : traceFreeLowerBlock A j i = traceFreeLowerBlock A i j :=
    congrFun (congrFun hC i) j
  unfold lowerBlockSquaredGap
  apply mul_nonneg (by norm_num)
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_nonneg
  intro i _
  simp only [Matrix.mul_apply]
  apply Finset.sum_nonneg
  intro j _
  rw [hentry j i]
  exact mul_self_nonneg _

theorem epsilon_le_regularizedLowerBlockGap {A : Mat} (hA : Aᵀ = A) (ε : ℝ) :
    ε ≤ regularizedLowerBlockGap ε A := by
  apply Real.le_sqrt_of_sq_le
  linarith [lowerBlockSquaredGap_nonneg hA]

theorem regularizedLowerBlockGap_pos {A : Mat} (hA : Aᵀ = A) {ε : ℝ}
    (hε : 0 < ε) : 0 < regularizedLowerBlockGap ε A :=
  hε.trans_le (epsilon_le_regularizedLowerBlockGap hA ε)

/-- The regularization error in the paragraph after `eq:signed-eigen` of
`VolumeDichotomy02.tex` is bounded by ε, uniformly also at a lower tie. -/
theorem regularizedLowerBlockGap_error {A : Mat} (hA : Aᵀ = A) {ε : ℝ}
    (hε : 0 < ε) :
    0 ≤ regularizedLowerBlockGap ε A -
      lowerBlockSquaredGap A / regularizedLowerBlockGap ε A ∧
    regularizedLowerBlockGap ε A -
      lowerBlockSquaredGap A / regularizedLowerBlockGap ε A ≤ ε := by
  have hr := regularizedLowerBlockGap_pos hA hε
  have hsq : regularizedLowerBlockGap ε A ^ 2 = lowerBlockSquaredGap A + ε ^ 2 :=
    Real.sq_sqrt (add_nonneg (lowerBlockSquaredGap_nonneg hA) (sq_nonneg ε))
  have he : regularizedLowerBlockGap ε A -
      lowerBlockSquaredGap A / regularizedLowerBlockGap ε A =
      ε^2 / regularizedLowerBlockGap ε A := by
    field_simp [hr.ne']
    nlinarith [hsq]
  rw [he]
  refine ⟨div_nonneg (sq_nonneg ε) hr.le, ?_⟩
  rw [div_le_iff₀ hr]
  nlinarith [epsilon_le_regularizedLowerBlockGap hA ε]

/-- Positive radicands give smooth regularizations, without a lower spectral gap. -/
theorem regularizedLowerBlockGap_contDiffAt {ε : ℝ} {A : Mat}
    (hA : ContDiffAt ℝ ω topLineProjection A)
    (hpos : 0 < lowerBlockSquaredGap A + ε ^ 2) :
    ContDiffAt ℝ ω (regularizedLowerBlockGap ε) A := by
  exact ((lowerBlockSquaredGap_contDiffAt hA).add contDiffAt_const).sqrt hpos.ne'

/-- For positive regularization the actual invariant is smooth on the
symmetric locus wherever the actual top projector is smooth, including ties. -/
theorem regularizedLowerBlockGap_contDiffAt_of_pos {ε : ℝ} {A : Mat}
    (hε : 0 < ε) (hs : Aᵀ = A)
    (hA : ContDiffAt ℝ ω topLineProjection A) :
    ContDiffAt ℝ ω (regularizedLowerBlockGap ε) A :=
  regularizedLowerBlockGap_contDiffAt hA
    (add_pos_of_nonneg_of_pos (lowerBlockSquaredGap_nonneg hs) (sq_pos_of_pos hε))

/-- The open actual simple-top domain supplies the projector smoothness;
there is no requirement that the lower eigenvalues be distinct. -/
theorem regularizedLowerBlockGap_contDiffAt_of_mem_domain {ε : ℝ} {A : Mat}
    (hε : 0 < ε) (hs : Aᵀ = A) (hA : A ∈ simpleTopProjectionDomain) :
    ContDiffAt ℝ ω (regularizedLowerBlockGap ε) A := by
  have h := Set.mem_of_mem_of_subset hA
    (interior_subset : simpleTopProjectionDomain ⊆
      {B | ContDiffAt ℝ ω topLineProjection B ∧ ∃ l v, IsSimpleTopLine B l v})
  exact regularizedLowerBlockGap_contDiffAt_of_pos hε hs h.1

/-- Trace-square is independent of the chosen basis. In particular the
principal-frame computation below computes an intrinsic endomorphism invariant. -/
theorem trace_square_conjugation (C U V : Mat) (hVU : V * U = 1) :
    Matrix.trace ((U * C * V) * (U * C * V)) = Matrix.trace (C * C) := by
  calc
    _ = Matrix.trace (U * (C * C) * V) := by
      congr 1
      calc
        _ = U * C * (V * U) * C * V := by simp only [Matrix.mul_assoc]
        _ = U * (C * C) * V := by rw [hVU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = Matrix.trace (V * (U * (C * C))) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (C * C) := by rw [← Matrix.mul_assoc, hVU, Matrix.one_mul]

/-- A strictly isolated top diagonal entry determines the actual top line,
even when the two remaining entries agree. -/
theorem isSimpleTopLine_diagonal_of_lt {w u z : ℝ} (hu : u < w) (hz : z < w) :
    IsSimpleTopLine (Matrix.diagonal ![w, u, z]) w ![1, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    norm_num at this
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro μ hμ y hy he
    have he0 := congrFun he 0
    have he1 := congrFun he 1
    have he2 := congrFun he 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at he0 he1 he2
    have h1 : y 1 = 0 := he1.resolve_left (by linarith)
    have h2 : y 2 = 0 := he2.resolve_left (by linarith)
    have h0 : y 0 ≠ 0 := by
      intro h
      apply hy
      ext i
      fin_cases i <;> simp [h, h1, h2]
    have heq : μ = w := (he0.resolve_right h0).symm
    refine ⟨heq, y 0, ?_⟩
    ext i
    fin_cases i <;> simp [h1, h2]

/-- In a principal frame with first axis the simple top line, the invariant
is exactly the square of the lower gap. No inequality between u and z is used. -/
theorem lowerBlockSquaredGap_diagonal (w u z : ℝ)
    (htop : IsSimpleTopLine (Matrix.diagonal ![w, u, z]) w ![1, 0, 0]) :
    lowerBlockSquaredGap (Matrix.diagonal ![w, u, z]) = (z-u)^2 := by
  have hP := htop.projection_eq
  simp only [lowerBlockSquaredGap, traceFreeLowerBlock, lowerPlaneProjection, hP]
  norm_num [lineProjectionMatrix, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.smul_apply, Fin.sum_univ_three, Matrix.one_apply,
    Matrix.diagonal_apply]
  ring

/-- The lower gap formula requires only strict separation of the top entry. -/
theorem lowerBlockSquaredGap_diagonal_of_lt {w u z : ℝ} (hu : u < w) (hz : z < w) :
    lowerBlockSquaredGap (Matrix.diagonal ![w, u, z]) = (z-u)^2 :=
  lowerBlockSquaredGap_diagonal w u z (isSimpleTopLine_diagonal_of_lt hu hz)

open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- In a genuine principal horizontal frame the regularized invariant agrees
with the manuscript's regularized lower eigenvalue gap. -/
theorem horizontal_regularized_lower_gap_eq
    (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    (ε w u z : ℝ)
    (hdiag : horizontalHodgeSectionalMatrix g Y x = Matrix.diagonal ![w, u, z])
    (hu : u < w) (hz : z < w) :
    regularizedLowerBlockGap ε (horizontalHodgeSectionalMatrix g Y x) =
      Real.sqrt ((z-u)^2 + ε^2) := by
  unfold regularizedLowerBlockGap
  rw [hdiag, lowerBlockSquaredGap_diagonal_of_lt hu hz]

/-- At a lower tie the genuine regularized gap equals ε. -/
theorem horizontal_regularized_lower_gap_eq_at_lower_tie
    (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    {ε w u : ℝ} (hε : 0 ≤ ε)
    (hdiag : horizontalHodgeSectionalMatrix g Y x = Matrix.diagonal ![w, u, u])
    (hu : u < w) :
    regularizedLowerBlockGap ε (horizontalHodgeSectionalMatrix g Y x) = ε := by
  rw [horizontal_regularized_lower_gap_eq g Y x ε w u u hdiag hu hu]
  simpa using Real.sqrt_sq hε

/-- The regularized lower gap of the genuine horizontal curvature operator is
smooth along every smooth curve through the actual simple-top patch. This
includes the rank-one limit, whose lower eigenvalues are both zero. -/
theorem horizontal_regularized_lower_gap_contDiffAt
    (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M))
    (c : ℝ → M) (t : ℝ) (hc : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c t)
    {ε : ℝ} (hε : 0 < ε)
    (hdom : horizontalHodgeSectionalMatrix g Y (c t) ∈ simpleTopProjectionDomain) :
    ContDiffAt ℝ ∞
      (fun s => regularizedLowerBlockGap ε (horizontalHodgeSectionalMatrix g Y (c s))) t := by
  have hs : (horizontalHodgeSectionalMatrix g Y (c t))ᵀ =
      horizontalHodgeSectionalMatrix g Y (c t) := by
    ext i j
    exact (pointwiseHorizontalHodgeMatrix_isHermitian g (c t)
      (fun a => Y a (c t))).apply i j
  have hentry (i j : Fin 3) : ContDiffAt ℝ ∞
      (fun s => horizontalHodgeSectionalMatrix g Y (c s) i j) t := by
    have h := tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g)
      ![Y (horizontalHodgePair i).1, Y (horizontalHodgePair i).2,
        Y (horizontalHodgePair j).2, Y (horizontalHodgePair j).1] (c t)
    exact contMDiffAt_iff_contDiffAt.mp (h.comp t hc)
  let ofCoefficients : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Mat :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hcoeff : ContDiffAt ℝ ∞
      (fun s i j => horizontalHodgeSectionalMatrix g Y (c s) i j) t :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hentry i)
  have hmatrix : ContDiffAt ℝ ∞
      (fun s => horizontalHodgeSectionalMatrix g Y (c s)) t :=
    ofCoefficients.contDiff.contDiffAt.comp t hcoeff
  have hInv : ContDiffAt ℝ ∞ (regularizedLowerBlockGap ε)
      (horizontalHodgeSectionalMatrix g Y (c t)) :=
    (regularizedLowerBlockGap_contDiffAt_of_mem_domain hε hs hdom).of_le (by simp)
  exact ContDiffAt.comp (g := regularizedLowerBlockGap ε)
    (f := fun s => horizontalHodgeSectionalMatrix g Y (c s)) t hInv hmatrix

end RicciFlow.VolumeDichotomy

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedCurvatureEigenline

/-! # Tracing the top eigenvalue along four curves in one fixed horizontal frame -/

noncomputable section
open Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Frobenius

namespace RicciFlow.VolumeDichotomy

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
private local instance : ChartedSpace (Matrix (Fin 3) (Fin 3) ℝ)
    (Matrix (Fin 3) (Fin 3) ℝ) := chartedSpaceSelf _

/-- The first derivative of the spectral top value equals the top diagonal
entry derivative, for any smooth matrix path on the simple-top patch. -/
theorem simpleTopValue_deriv_eq_diagonal {A : ℝ → Mat} {t : ℝ}
    (hA : ContDiffAt ℝ ∞ A t) (μ : Fin 3 → ℝ) (k : Fin 3)
    (hdiag : A t = Matrix.diagonal μ) (hgap : ∀ j, j ≠ k → μ j < μ k)
    (hdom : A t ∈ simpleTopProjectionDomain) :
    deriv (fun s => Matrix.trace (A s * topLineProjection (A s))) t =
      deriv (fun s => A s k k) t := by
  obtain ⟨v, w, hv, hw, hv0, hw0, he⟩ :=
    exists_smooth_eigenpair_germ k hA hdiag hgap hdom
  have hderiv (i j : Fin 3) : HasDerivAt (fun s => A s i j) (deriv (fun s => A s i j) t) t := by
    let entry : Mat →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun B => B i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ((entry.contDiff.contDiffAt.comp t hA).differentiableAt (by simp)).hasDerivAt
  have first := eigenvalue_derivative_at_principal_frame k hderiv
    (fun j => ((hv j).differentiableAt (by simp)).hasDerivAt)
    (hw.differentiableAt (by simp)).hasDerivAt
    (he.mono fun _ hs i => congrFun hs.2.2 i) hdiag hv0 hw0
  have heq : (fun s => Matrix.trace (A s * topLineProjection (A s))) =ᶠ[𝓝 t] w :=
    he.mono fun _ hs => hs.1.symm
  exact heq.deriv_eq.trans first

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Smooth curvature coefficients along a smooth curve, in the Frobenius
norm on the full matrix. -/
theorem horizontalHodgeSectionalMatrix_curve_contDiffAt
    (g : SmoothRiemannianMetric I M) (Y : Fin 3 → SmoothTangentField (I := I) (M := M))
    (c : ℝ → M) {t : ℝ} (hc : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c t) :
    ContDiffAt ℝ ∞ (fun s => horizontalHodgeSectionalMatrix g Y (c s)) t := by
  let A := fun s => horizontalHodgeSectionalMatrix g Y (c s)
  have hentry (i j : Fin 3) : ContDiffAt ℝ ∞ (fun s => A s i j) t := by
    have h := tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g)
      ![Y (horizontalHodgePair i).1, Y (horizontalHodgePair i).2,
        Y (horizontalHodgePair j).2, Y (horizontalHodgePair j).1] (c t)
    exact contMDiffAt_iff_contDiffAt.mp (h.comp t hc)
  let ofCoefficients : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hcoeff : ContDiffAt ℝ ∞ (fun s i j => A s i j) t :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hentry i)
  exact ofCoefficients.contDiff.contDiffAt.comp t hcoeff

/-- Four second derivatives and a first drift derivative of the genuine top
value. The curves have one common center, principal frame, and eigenvalue.
The tensorial interpretation of the diagonal curve trace is a separate step. -/
theorem horizontal_top_eigenvalue_curve_trace
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (x : M) (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (μ : Fin 3 → ℝ) (k : Fin 3)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ)
    (hgap : ∀ j, j ≠ k → μ j < μ k)
    (hdom : horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain)
    (c : Fin 4 → ℝ → M) (drift : ℝ → M) (t : ℝ)
    (hcx : ∀ i, c i t = x) (hdx : drift t = x)
    (hc : ∀ i, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (c i) t)
    (hd : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ drift t) :
    let A := horizontalHodgeSectionalMatrix g G.horizontal
    let w := fun y => Matrix.trace (A y * topLineProjection (A y))
    let K := ∑ i, ∑ j ∈ Finset.univ.erase k, (deriv (fun s => A (c i s) j k) t) ^ 2 /
      (μ k - μ j)
    (∑ i, iteratedDeriv 2 (fun s => w (c i s)) t) - deriv (fun s => w (drift s)) t =
      ((∑ i, iteratedDeriv 2 (fun s => A (c i s) k k) t) -
        deriv (fun s => A (drift s) k k) t) + 2 * K ∧ 0 ≤ K := by
  intro A w K
  let rotation (i : Fin 4) := ∑ j ∈ Finset.univ.erase k,
    (deriv (fun s => A (c i s) j k) t) ^ 2 / (μ k - μ j)
  have onCurve (i : Fin 4) :
      iteratedDeriv 2 (fun s => w (c i s)) t =
        iteratedDeriv 2 (fun s => A (c i s) k k) t + 2 * rotation i := by
    have hx := hcx i
    cases hx
    exact (horizontal_top_eigenvalue_second_derivative g f (c i) t (hc i) b G μ k
      hdiag hgap hdom).1
  have hdA : ContDiffAt ℝ ∞ (fun s => A (drift s)) t := by
    exact horizontalHodgeSectionalMatrix_curve_contDiffAt g G.horizontal drift hd
  have hdw := simpleTopValue_deriv_eq_diagonal hdA μ k (by simpa only [hdx, A] using hdiag)
    hgap (by simpa only [hdx, A] using hdom)
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => onCurve i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  constructor
  · change _ - _ = (_ - _) + 2 * ∑ i, rotation i
    have hwd : deriv (fun s => w (drift s)) t = deriv (fun s => A (drift s) k k) t := hdw
    rw [hsum, hwd]
    ring
  · apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j hj
    exact div_nonneg (sq_nonneg _) (sub_pos.mpr (hgap j (Finset.mem_erase.mp hj).1)).le

end RicciFlow.VolumeDichotomy

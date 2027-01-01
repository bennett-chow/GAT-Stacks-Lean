/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedLowerGapOffTieDifferential
import RicciFlow.VolumeDichotomy.SignedLowerGapDerivative

/-! # First derivatives of the regularized gap from actual diagonal derivatives -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set Matrix DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private theorem scalar_gap_root_hasDerivAt {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sqrt (u ^ 2 + ε ^ 2))
      (s / Real.sqrt (s ^ 2 + ε ^ 2)) s := by
  have h := (((hasDerivAt_pow 2 s).add_const (ε ^ 2)).sqrt
    (add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_pos hε)).ne')
  have hd : (2 : ℝ) * s ^ (2-1 : ℕ) / (2 * Real.sqrt (s ^ 2 + ε ^ 2)) =
      s / Real.sqrt (s ^ 2 + ε ^ 2) := by
    field_simp
    ring
  rw [← hd]
  exact h

private theorem principal_squared_gap {A : Mat} {μ : Fin 3 → ℝ}
    (hdiag : A = Matrix.diagonal μ) (h12 : μ 1 ≤ μ 2) (h20 : μ 2 < μ 0) :
    lowerBlockSquaredGap A = (μ 2-μ 1) ^ 2 := by
  have hμ : μ = ![μ 0, μ 1, μ 2] := by ext i; fin_cases i <;> rfl
  calc
    _ = lowerBlockSquaredGap (Matrix.diagonal ![μ 0, μ 1, μ 2]) :=
      congrArg lowerBlockSquaredGap (hdiag.trans (congrArg Matrix.diagonal hμ))
    _ = _ := lowerBlockSquaredGap_diagonal_of_lt (h12.trans_lt h20) h20

/-- At a principal center the ε-uniform derivative bound uses only the two
actual lower diagonal derivatives. It includes the double lower eigenvalue. -/
theorem regularized_lower_gap_curve_deriv_le_diagonals
    {A : ℝ → Mat} {t : ℝ} {μ : Fin 3 → ℝ}
    (hA : ContDiffAt ℝ ∞ A t) (hsym : ∀ s, (A s)ᵀ = A s)
    (hdiag : A t = Matrix.diagonal μ) (h12 : μ 1 ≤ μ 2) (h20 : μ 2 < μ 0)
    (hdom : A t ∈ simpleTopProjectionDomain) {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt (fun s => regularizedLowerBlockGap ε (A s))
      (deriv (fun s => regularizedLowerBlockGap ε (A s)) t) t ∧
    |deriv (fun s => regularizedLowerBlockGap ε (A s)) t| ≤
      |deriv (fun s => A s 2 2) t| + |deriv (fun s => A s 1 1) t| := by
  have houter : ContDiffAt ℝ ∞ (regularizedLowerBlockGap ε) (A t) :=
    (regularizedLowerBlockGap_contDiffAt_of_mem_domain hε (hsym t) hdom).of_le (by simp)
  have hreg : ContDiffAt ℝ ∞ (fun s => regularizedLowerBlockGap ε (A s)) t :=
    ContDiffAt.comp (g := regularizedLowerBlockGap ε) (f := A) t houter hA
  refine ⟨(hreg.differentiableAt (by simp)).hasDerivAt, ?_⟩
  rcases lt_or_eq_of_le h12 with hlt | heq
  · let c := fun s => regularizedLowerBlockGap 0 (A s)
    have hcalc := lowerGap_offTie_curve_calculus hA hsym hdiag hlt h20
    have hfirst : deriv c t = deriv (fun s => A s 2 2) t -
        deriv (fun s => A s 1 1) t := hcalc.2.1
    have hcd : HasDerivAt c (deriv c t) t :=
      (hcalc.1.differentiableAt (by simp)).hasDerivAt
    let r := Real.sqrt ((c t) ^ 2 + ε ^ 2)
    have hr : 0 < r :=
      Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))
    have hc : 0 ≤ c t := Real.sqrt_nonneg _
    have hrsq : r ^ 2 = (c t) ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
    have hcr : c t ≤ r := by nlinarith [sq_nonneg (r-c t)]
    have hθ : 0 ≤ c t / r := div_nonneg hc hr.le
    have hθ1 : c t / r ≤ 1 := (div_le_one hr).mpr hcr
    have hd := (scalar_gap_root_hasDerivAt hε (c t)).comp t hcd
    have he : (fun s => regularizedLowerBlockGap ε (A s)) =
        fun s => Real.sqrt ((c s) ^ 2 + ε ^ 2) := by
      funext s
      simp only [c, regularizedLowerBlockGap, zero_pow (by decide : 2 ≠ 0), add_zero,
        Real.sq_sqrt (lowerBlockSquaredGap_nonneg (hsym s))]
    have hdval : deriv (fun s => regularizedLowerBlockGap ε (A s)) t =
        (c t / r) * deriv c t := by
      rw [he]
      exact hd.deriv
    calc
      _ = (c t / r) * |deriv c t| := by rw [hdval, abs_mul, abs_of_nonneg hθ]
      _ ≤ |deriv c t| := mul_le_of_le_one_left (abs_nonneg _) hθ1
      _ = |deriv (fun s => A s 2 2) t - deriv (fun s => A s 1 1) t| := by
        rw [hfirst]
      _ ≤ _ := abs_sub _ _
  · have hzero : lowerBlockSquaredGap (A t) = 0 := by
      rw [principal_squared_gap hdiag h12 h20, heq, sub_self, zero_pow (by decide : 2 ≠ 0)]
    have hvalue : regularizedLowerBlockGap ε (A t) = ε := by
      unfold regularizedLowerBlockGap
      rw [hzero, zero_add, Real.sqrt_sq hε.le]
    have hmin : IsLocalMin (fun s => regularizedLowerBlockGap ε (A s)) t := by
      apply Filter.Eventually.of_forall
      intro s
      change regularizedLowerBlockGap ε (A t) ≤ regularizedLowerBlockGap ε (A s)
      rw [hvalue]
      exact epsilon_le_regularizedLowerBlockGap (hsym s) ε
    rw [hmin.deriv_eq_zero, abs_zero]
    positivity

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem firstOrder_scalar_curve_deriv {u : M → ℝ} {γ : ℝ → M} {t : ℝ}
    (hu : ContMDiffAt I 𝓘(ℝ) ∞ u (γ t)) (hγ : ContMDiffAt 𝓘(ℝ) I ∞ γ t) :
    deriv (u ∘ γ) t = mvfderiv I u (γ t) (mfderiv 𝓘(ℝ) I γ t 1) := by
  have h := mvfderiv_comp_apply t (hu.mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp)) (1 : TangentSpace 𝓘(ℝ, ℝ) t)
  rw [← h]
  unfold mvfderiv
  rw [mfderiv_eq_fderiv]
  change deriv (u ∘ γ) t = fderiv ℝ (u ∘ γ) t 1
  exact (fderiv_apply_one_eq_deriv).symm

/-- Pointwise ε-uniform directional derivative bound for the genuine
curvature gap, using only the actual lower curvature diagonal coefficients. -/
theorem horizontal_regularized_lower_gap_mvfderiv_le_diagonals
    (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    (μ : Fin 3 → ℝ)
    (hdiag : horizontalHodgeSectionalMatrix g Y x = Matrix.diagonal μ)
    (h12 : μ 1 ≤ μ 2) (h20 : μ 2 < μ 0)
    (hdom : horizontalHodgeSectionalMatrix g Y x ∈ simpleTopProjectionDomain)
    {ε : ℝ} (hε : 0 < ε) (V : TangentSpace I x) :
    |mvfderiv I (fun y => regularizedLowerBlockGap ε (horizontalHodgeSectionalMatrix g Y y)) x V| ≤
      |mvfderiv I (fun y => horizontalHodgeSectionalMatrix g Y y 2 2) x V| +
      |mvfderiv I (fun y => horizontalHodgeSectionalMatrix g Y y 1 1) x V| := by
  let A := horizontalHodgeSectionalMatrix g Y
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨γ, η, hη, hx, hvel, hgeo, _⟩ :=
    exists_geodesic_segment_with_initial_velocity g x V (U := univ) univ_mem
  subst x
  have hγ := contMDiffAt_of_isGeodesicAt (hgeo 0 ⟨by linarith, hη.le⟩)
  have hentry (i j : Fin 3) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => A y i j) (γ 0) :=
    tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g)
      ![Y (horizontalHodgePair i).1, Y (horizontalHodgePair i).2,
        Y (horizontalHodgePair j).2, Y (horizontalHodgePair j).1] (γ 0)
  have hroot := horizontal_regularized_lower_gap_contMDiffAt g Y (γ 0) hε hdom
  have hd (u : M → ℝ) (hu : ContMDiffAt I 𝓘(ℝ) ∞ u (γ 0)) :
      deriv (u ∘ γ) 0 = mvfderiv I u (γ 0) V := by
    simpa only [hvel] using firstOrder_scalar_curve_deriv hu hγ
  have hsym (s : ℝ) : (A (γ s))ᵀ = A (γ s) := by
    ext i j
    exact (pointwiseHorizontalHodgeMatrix_isHermitian g (γ s) (fun a => Y a (γ s))).apply i j
  have hb := (regularized_lower_gap_curve_deriv_le_diagonals
    (horizontalHodgeSectionalMatrix_curve_contDiffAt g Y γ hγ) hsym hdiag h12 h20 hdom hε).2
  change |deriv ((fun y => regularizedLowerBlockGap ε (A y)) ∘ γ) 0| ≤
    |deriv ((fun y => A y 2 2) ∘ γ) 0| + |deriv ((fun y => A y 1 1) ∘ γ) 0| at hb
  rw [hd _ hroot, hd _ (hentry 2 2), hd _ (hentry 1 1)] at hb
  exact hb

end RicciFlow.VolumeDichotomy

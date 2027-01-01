/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiPairing

/-! # Actual principal-frame components and norm of the centered lower block

No lower simplicity is used. The two lower eigenvalues may coincide.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The physical invariant lower gap, expressed through the actual centered
covariant tensor. Its spectral meaning is proved below, including at ties. -/
def bianchiCenteredLowerGap (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯) (x : M) : ℝ :=
  Real.sqrt (2 * normSq0S g x 2 (bianchiCenteredLowerTensor g ν n w b x))

/-- The physical ambient C0 has exactly its two centered lower diagonal
entries. The radial and top rows vanish, including at a double lower tie. -/
theorem bianchi_centered_lower_principal_components
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : basis 0 = ν x) (hn : basis 3 = n x) (μ : Fin 3 → ℝ)
    (hdiag : pointwiseHorizontalHodgeMatrix g x (fun k => basis k.succ) = Matrix.diagonal μ)
    (hw : w x = μ 2) (hb : b x = μ 0 + μ 1) (i j : Fin 4) :
    bianchiCenteredLowerTensor g ν n w b x ![basis i,basis j] =
      Matrix.diagonal ![0,(μ 0 - μ 1) / 2,(μ 1 - μ 0) / 2,0] i j := by
  have hu : g.inner x (ν x) (ν x) = 1 := by rw [← hν, ho]; simp
  have hE (a d : Fin 4) : signedPlaneTensor g ν x ![basis a,basis d] =
      Matrix.diagonal ![0,μ 0,μ 1,μ 2] a d := by
    refine Fin.cases ?_ (fun p => ?_) a
    · have hz := normalComplementTwoTensor_normal_first g ν
        (horizontalEinsteinCurvatureTensor g ν) x hu (basis d)
      change signedPlaneTensor g ν x ![ν x,basis d] = 0 at hz
      rw [hν, hz]
      simp [Matrix.diagonal_apply]
    · refine Fin.cases ?_ (fun q => ?_) d
      · have hz := normalComplementTwoTensor_normal_last g ν
          (horizontalEinsteinCurvatureTensor g ν) x hu (basis p.succ)
        change signedPlaneTensor g ν x ![basis p.succ,ν x] = 0 at hz
        rw [hν, hz]
        simp
      · rw [signedPlaneTensor_eq_horizontalHodgeMatrix g ν x basis ho hν, hdiag]
        fin_cases p <;> fin_cases q <;> norm_num [Matrix.diagonal_apply]
  rw [bianchiCenteredLowerTensor_apply, bianchiLineTensor_apply,
    bianchiLowerPlaneTensor_apply, hE, hw, hb, ← hν, ← hn]
  simp_rw [ho]
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply] <;> ring

/-- Exact physical Hilbert-Schmidt norm: |C0|²=(μ₂−μ₁)²/2. -/
theorem bianchi_centered_lower_principal_normSq
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : basis 0 = ν x) (hn : basis 3 = n x) (μ : Fin 3 → ℝ)
    (hdiag : pointwiseHorizontalHodgeMatrix g x (fun k => basis k.succ) = Matrix.diagonal μ)
    (hw : w x = μ 2) (hb : b x = μ 0 + μ 1) :
    normSq0S g x 2 (bianchiCenteredLowerTensor g ν n w b x) = (μ 1 - μ 0) ^ 2 / 2 := by
  classical
  let C := bianchiCenteredLowerTensor g ν n w b x
  rw [normSq0S_eq_inner, inner0S_identity_eq_sum g x 2 basis
    (metricInverseInBasis_of_orthonormal g basis ho), sum_fin_two_fun]
  change (∑ i : Fin 4, ∑ j : Fin 4,
    C (fun a => basis (if a = 0 then i else j)) *
      C (fun a => basis (if a = 0 then i else j))) = _
  have ht (i j : Fin 4) : (fun a : Fin 2 => basis (if a = 0 then i else j)) =
      ![basis i,basis j] := by
    ext a
    fin_cases a <;> simp
  simp_rw [ht]
  have hc := bianchi_centered_lower_principal_components g ν n w b x basis ho hν hn μ
    hdiag hw hb
  change ∀ i j, C ![basis i,basis j] = _ at hc
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, Matrix.diagonal_apply]
  ring

/-- Uniform norm bound by the genuine ordered lower gap, valid also at c=0. -/
theorem bianchi_centered_lower_principal_norm_le_gap
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : basis 0 = ν x) (hn : basis 3 = n x) (μ : Fin 3 → ℝ)
    (hdiag : pointwiseHorizontalHodgeMatrix g x (fun k => basis k.succ) = Matrix.diagonal μ)
    (hw : w x = μ 2) (hb : b x = μ 0 + μ 1) (horder : μ 0 ≤ μ 1) :
    Real.sqrt (normSq0S g x 2 (bianchiCenteredLowerTensor g ν n w b x)) ≤ μ 1 - μ 0 := by
  rw [bianchi_centered_lower_principal_normSq g ν n w b x basis ho hν hn μ hdiag hw hb]
  have hnonneg : 0 ≤ (μ 1 - μ 0) ^ 2 / 2 := by positivity
  have hs := Real.sq_sqrt hnonneg
  have hr := Real.sqrt_nonneg ((μ 1 - μ 0) ^ 2 / 2)
  nlinarith only [hs, hr, horder, sq_nonneg (μ 1 - μ 0)]

/-- At a genuine double lower tie the physical centered tensor is zero,
not merely zero in a selected off-diagonal coordinate. -/
theorem bianchi_centered_lower_principal_tie
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : basis 0 = ν x) (hn : basis 3 = n x) (μ : Fin 3 → ℝ)
    (hdiag : pointwiseHorizontalHodgeMatrix g x (fun k => basis k.succ) = Matrix.diagonal μ)
    (hw : w x = μ 2) (hb : b x = μ 0 + μ 1) (htie : μ 0 = μ 1) :
    bianchiCenteredLowerTensor g ν n w b x = 0 := by
  apply (normSq0S_eq_zero_iff g x 2 _).mp
  rw [bianchi_centered_lower_principal_normSq g ν n w b x basis ho hν hn μ hdiag hw hb, htie]
  norm_num

/-- The physical invariant is exactly the ordered genuine lower eigenvalue
gap. In particular its value is zero at the double lower tie. -/
theorem bianchi_centered_lower_principal_gap
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : basis 0 = ν x) (hn : basis 3 = n x) (μ : Fin 3 → ℝ)
    (hdiag : pointwiseHorizontalHodgeMatrix g x (fun k => basis k.succ) = Matrix.diagonal μ)
    (hw : w x = μ 2) (hb : b x = μ 0 + μ 1) (horder : μ 0 ≤ μ 1) :
    bianchiCenteredLowerGap g ν n w b x = μ 1 - μ 0 := by
  unfold bianchiCenteredLowerGap
  rw [bianchi_centered_lower_principal_normSq g ν n w b x basis ho hν hn μ hdiag hw hb]
  rw [show 2 * ((μ 1 - μ 0) ^ 2 / 2) = (μ 1 - μ 0) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (sub_nonneg.mpr horder)]

end RicciFlow.VolumeDichotomy

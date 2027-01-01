import IndexTheory.Connection.ConnectionLaplacianLocality
import DifferentialGeometry.Bundle.Section

/-! # Local linearity of the connection Laplacian -/
noncomputable section
open Bundle CovariantDerivative Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- Additivity of the actual connection Laplacian requires only C² germs. -/
theorem rawBundleConnLap_add_at
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : ContMDiffCovariantDerivative cov ∞) {σ τ : ∀ y, V y} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x)
    (hτ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% τ) x) :
    rawBundleConnLap g cov (σ + τ) x = rawBundleConnLap g cov σ x + rawBundleConnLap g cov τ x := by
  have hsum := hσ.add_section hτ
  have hDσ := hcov.contMDiffAt (m := 1) hσ (by norm_num)
  have hDτ := hcov.contMDiffAt (m := 1) hτ (by norm_num)
  have hDs := hcov.contMDiffAt (m := 1) hsum (by norm_num)
  have hnear : ∀ᶠ y in 𝓝 x, cov (σ + τ) y = cov σ y + cov τ y := by
    have hσn := ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hσ.of_le (by norm_num))).mono fun _ hy => hy.mdifferentiableAt one_ne_zero
    have hτn := ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hτ.of_le (by norm_num))).mono fun _ hy => hy.mdifferentiableAt one_ne_zero
    filter_upwards [hσn, hτn] with y hs ht
    exact cov.isCovariantDerivativeOnUniv.add hs ht
  have hpoint := cov.isCovariantDerivativeOnUniv.add
    (hσ.mdifferentiableAt (by norm_num)) (hτ.mdifferentiableAt (by norm_num))
  unfold rawBundleConnLap
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  let e := smoothOrthoFrame g x i
  have he : MDiffAt (T% e) x := (smoothOrthoFrame_smooth g x i x).mdifferentiableAt (by simp)
  have hσe := hDσ.mdifferentiableAt one_ne_zero |>.clm_bundle_apply he
  have hτe := hDτ.mdifferentiableAt one_ne_zero |>.clm_bundle_apply he
  have hse := hDs.mdifferentiableAt one_ne_zero |>.clm_bundle_apply he
  have hfirst : cov (covApply cov e (σ + τ)) x =
      cov (covApply cov e σ) x + cov (covApply cov e τ) x := by
    have heq : ∀ᶠ y in 𝓝 x, covApply cov e (σ + τ) y =
        (covApply cov e σ + covApply cov e τ) y := by
      filter_upwards [hnear] with y hy
      exact congrArg (fun L : TangentSpace I y →L[ℝ] V y => L (e y)) hy
    exact (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hse
      (mdifferentiableAt_add_section hσe hτe) Filter.univ_mem heq).trans
      (cov.isCovariantDerivativeOnUniv.add hσe hτe)
  change cov (covApply cov e (σ + τ)) x (e x) - cov (σ + τ) x (LeviCivita g e x (e x)) = _
  rw [hfirst, hpoint]
  simp only [add_apply]
  abel

/-- Constant scalar multiplication commutes with the connection Laplacian
under local C² regularity. -/
theorem rawBundleConnLap_const_smul_at
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : ContMDiffCovariantDerivative cov ∞) {σ : ∀ y, V y} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x) (a : ℝ) :
    rawBundleConnLap g cov (a • σ) x = a • rawBundleConnLap g cov σ x := by
  have haσ := (contMDiffAt_const (c := a)).smul_section hσ
  have hDσ := hcov.contMDiffAt (m := 1) hσ (by norm_num)
  have hDaσ := hcov.contMDiffAt (m := 1) haσ (by norm_num)
  have hnear : ∀ᶠ y in 𝓝 x, cov (a • σ) y = a • cov σ y := by
    have hn := ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hσ.of_le (by norm_num))).mono fun _ hy => hy.mdifferentiableAt one_ne_zero
    filter_upwards [hn] with y hy
    exact cov.isCovariantDerivativeOnUniv.smul_const a hy
  have hpoint := cov.isCovariantDerivativeOnUniv.smul_const a
    (hσ.mdifferentiableAt (by norm_num))
  unfold rawBundleConnLap
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  let e := smoothOrthoFrame g x i
  have he : MDiffAt (T% e) x := (smoothOrthoFrame_smooth g x i x).mdifferentiableAt (by simp)
  have hσe := hDσ.mdifferentiableAt one_ne_zero |>.clm_bundle_apply he
  have hae := hDaσ.mdifferentiableAt one_ne_zero |>.clm_bundle_apply he
  have hfirst : cov (covApply cov e (a • σ)) x = a • cov (covApply cov e σ) x := by
    have heq : ∀ᶠ y in 𝓝 x, covApply cov e (a • σ) y = (a • covApply cov e σ) y := by
      filter_upwards [hnear] with y hy
      exact congrArg (fun L : TangentSpace I y →L[ℝ] V y => L (e y)) hy
    exact (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hae
      (mdifferentiableAt_const.smul_section hσe) Filter.univ_mem heq).trans
      (cov.isCovariantDerivativeOnUniv.smul_const a hσe)
  change cov (covApply cov e (a • σ)) x (e x) - cov (a • σ) x (LeviCivita g e x (e x)) = _
  rw [hfirst, hpoint]
  simp only [smul_apply, smul_sub]
  rfl

omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private theorem lap_zero (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) (x : M) : rawBundleConnLap g cov 0 x = 0 := by
  unfold rawBundleConnLap
  apply Finset.sum_eq_zero
  intro i _
  let e := smoothOrthoFrame g x i
  have he : (fun y => cov (0 : ∀ z, V z) y (e y)) = 0 := by
    funext y
    rw [cov.isCovariantDerivativeOnUniv.zero]
    rfl
  change cov (fun y => cov (0 : ∀ z, V z) y (e y)) x (e x) -
    cov (0 : ∀ z, V z) x (LeviCivita g e x (e x)) = 0
  rw [he, cov.isCovariantDerivativeOnUniv.zero]
  simp only [zero_apply, sub_self]

/-- Finite sums of C² section germs commute with the connection Laplacian. -/
theorem rawBundleConnLap_finset_sum_at
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : ContMDiffCovariantDerivative cov ∞) {ι : Type*} (s : Finset ι)
    (σ : ι → ∀ y, V y) {x : M}
    (hσ : ∀ i ∈ s, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (σ i)) x) :
    rawBundleConnLap g cov (fun y => ∑ i ∈ s, σ i y) x = ∑ i ∈ s, rawBundleConnLap g cov (σ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change rawBundleConnLap g cov (0 : ∀ y, V y) x = 0
    exact lap_zero g cov x
  | @insert i s hi ih =>
    have hfun : (fun y => ∑ j ∈ insert i s, σ j y) = σ i + fun y => ∑ j ∈ s, σ j y := by
      funext y
      simp only [Finset.sum_insert hi, Pi.add_apply]
    have hs : ∀ j ∈ s, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (σ j)) x :=
      fun j hj => hσ j (Finset.mem_insert_of_mem hj)
    rw [hfun, rawBundleConnLap_add_at g cov hcov (hσ i (Finset.mem_insert_self i s))
      (ContMDiffAt.sum_section fun j hj => hs j hj), ih hs, Finset.sum_insert hi]

end DifferentialGeometry.Geometry.Connection

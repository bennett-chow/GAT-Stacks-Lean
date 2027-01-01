/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellJets.PoissonEquation
import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Iterated

/-! Uniform bounds for the geometric Laplacian of a transplanted smooth coordinate test and
its intrinsic gradient. No derivative bound for the original Ricci tensor is needed. -/
noncomputable section
open Set Metric Manifold Filter Function
open scoped Topology ContDiff Manifold NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Tensor.Coordinates
variable {n : ℕ}
local notation "E" => Coordinates n
local notation "I" => ModelIndex n

/-- A compact parameter test has a uniformly bounded and uniformly Lipschitz geometric
Laplacian on any family of original manifolds carrying these harmonic charts. -/
theorem exists_transplant_laplacian_bounds
    {r m L : ℝ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
    {φ : ∀ i, OpenPartialHomeomorph E (M i)} (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i))
    {K : Set E} (hK : IsCompact K) (hr : K ⊆ ball 0 r) {u : E → ℝ}
    (hu : ContDiff ℝ ∞ u) (hs : support u ⊆ K) :
    let f i := transplant (φ i) r u
    let P i := laplacian (LeviCivita (g i)) (g i) (f i)
    ∃ A D : ℝ≥0, ∀ i y, |P i y| ≤ A ∧ Real.sqrt (normGradSqFun (g i) (P i) y) ≤ D := by
  intro f P
  let d (a b : I) := partialDeriv a (partialDeriv b u)
  have hd a b : ContDiff ℝ ∞ (d a b) := contDiffOn_univ.mp
    (Analysis.Calculus.partialDeriv_contDiffOn_of_isOpen isOpen_univ
      (Analysis.Calculus.partialDeriv_contDiffOn_of_isOpen isOpen_univ hu.contDiffOn b) a)
  choose H hH using fun a b => hK.exists_bound_of_continuousOn (hd a b).continuous.continuousOn
  choose J hJ using fun a b => hK.exists_bound_of_continuousOn
    ((hd a b).continuous_fderiv (by simp)).continuousOn
  let B := coordinateInverseBound n m
  let Λ := Real.toNNReal (∑ _ : I, (Real.toNNReal (inversePartialBound n m L r) : ℝ) *
    modelBasisBound n)
  let A := ∑ a, ∑ b, B * H a b
  let D := ∑ a, ∑ b, (B * J a b + H a b * Λ)
  refine ⟨A.toNNReal,(D/m).toNNReal,fun i y => ?_⟩
  have hts := (h i).chart.transplant_smooth_compact hu hK hr hs
  have hsm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (P i) := contMDiff_laplacian_leviCivita (g i) hts.1
  by_cases hy : y ∈ tsupport (f i)
  · obtain ⟨x,hx,rfl⟩ := hts.2 hy
    let a := (h i).chart.principal
    let v (x:E) := ∑ l, ∑ t, a l t x * d l t x
    have he : EqOn (P i ∘ φ i) v (ball 0 r) := by
      intro z hz
      change laplacian (LeviCivita _) _ (transplant (φ i) r u) (φ i z) = _
      rw [← (h i).chart.principal_eq_laplacian hts.1.contMDiffOn hz]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro t _
      rw [partialDeriv_eqOn (partialDeriv_eqOn ((h i).chart.transplant_comp u) t) l hz]
    have hab (l t : I) : |a l t x| ≤ B := by
      let z : coordinateBall n r := ⟨x,hr hx⟩
      change |parameterScalar _ (z:E)| ≤ _
      rw [parameterScalar_apply,IsChart.inverseEntry,(h i).chart.inner_grad_linearCoordinate]
      exact (h i).chart.chartInvGram_bound (h i).ellipticity z l t
    have hda (l t : I) : DifferentiableAt ℝ (a l t) x :=
      ((contDiffOn_parameterScalar ((h i).chart.contMDiff_inverseEntry l t)).contDiffAt
        (isOpen_ball.mem_nhds (hr hx))).differentiableAt (by simp)
    have hdb (l t : I) : ‖fderiv ℝ (a l t) x‖ ≤ Λ := by
      obtain ⟨_,rfl,hlip⟩ := (h i).principal_bounds
      exact norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds (hr hx)) (hlip l t)
    have hdif l t := (hd l t).differentiable (by simp) x
    have hterm l t : DifferentiableAt ℝ (fun y => a l t y * d l t y) x := (hda l t).mul (hdif l t)
    constructor
    · change |(P i ∘ φ i) x| ≤ _
      rw [he (hr hx)]
      apply le_trans _ (Real.le_coe_toNNReal A)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro l _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro t _
      rw [abs_mul]
      exact mul_le_mul (hab l t) (hH l t x hx) (abs_nonneg _) (coordinateInverseBound_nonneg n m)
    · apply ((h i).sqrt_normGradSq_le_chart hsm ⟨x,hr hx⟩).trans
      apply le_trans _ (Real.le_coe_toNNReal (D/m))
      apply div_le_div_of_nonneg_right _ (h i).ellipticity.lower_pos.le
      rw [(he.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hr hx))).fderiv_eq]
      change ‖fderiv ℝ (fun y => ∑ l, ∑ t, a l t y * d l t y) x‖ ≤ D
      rw [fderiv_fun_sum (u := Finset.univ) (fun l _ =>
        DifferentiableAt.fun_sum (u := Finset.univ) (fun t _ => hterm l t))]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro l _
      rw [fderiv_fun_sum (u := Finset.univ) (fun t _ => hterm l t)]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro t _
      rw [fderiv_fun_mul (hda l t) (hdif l t)]
      exact (norm_add_le ..).trans (add_le_add ((norm_smul_le ..).trans
        (mul_le_mul (hab l t) (hJ l t x hx) (norm_nonneg _) (coordinateInverseBound_nonneg n m)))
        ((norm_smul_le ..).trans (mul_le_mul (hH l t x hx) (hdb l t) (norm_nonneg _)
          ((norm_nonneg _).trans (hH l t x hx)))))
  · have he : P i =ᶠ[𝓝 y] 0 := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hy).eventuallyEq_nhds] with z hz
      exact (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (g i)) (g i) hz).1
    have hP : y ∉ tsupport (P i) := notMem_tsupport_iff_eventuallyEq.mpr he
    rw [he.self_of_nhds,(zero_jets_outside_tsupport (g := g i) hP).1]
    simp

end DifferentialGeometry.HarmonicRadius

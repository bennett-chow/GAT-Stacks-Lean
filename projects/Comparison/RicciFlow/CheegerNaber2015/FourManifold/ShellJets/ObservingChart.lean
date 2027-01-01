/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellJets.LocalSchauder
import RicciFlow.CheegerNaber2015.FourManifold.ShellJets.PoissonEquation
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.PrincipalBounds
import RicciFlow.CheegerNaber2015.RegularConvergence.ScalarConvergence

/-! Uniform local second derivatives of Poisson solutions in arbitrary observing harmonic charts. -/
noncomputable section
open Set Metric Manifold Filter
open scoped Topology ContDiff Manifold NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor.Coordinates Tensor0SBundle PoissonHessian Analysis.Schauder
variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))]
local notation "E" => Coordinates n
local notation "I" => ModelIndex n

/-- A uniformly bounded Lipschitz forcing gives second derivative equicontinuity about every
interior parameter, uniformly across the original metrics. -/
theorem exists_local_hessian_of_chart_poisson
    {r m L : ℝ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
    {φ : ∀ i, OpenPartialHomeomorph E (M i)} (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i))
    {f : ∀ i, M i → ℝ} (hf : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (f i))
    {V G H A D : ℝ≥0} (hv : ∀ i y, |f i y| ≤ V)
    (hg : ∀ i y, Real.sqrt (normGradSqFun (g i) (f i) y) ≤ G)
    (hh : ∀ i y, Real.sqrt (normSq0S (g i) y 2 (hessTensorAt (g i) (f i) y)) ≤ H)
    (hΔ : ∀ i y, |laplacian (LeviCivita (g i)) (g i) (f i) y| ≤ A)
    (hD : ∀ i y, Real.sqrt (normGradSqFun (g i) (laplacian (LeviCivita (g i)) (g i) (f i)) y)
      ≤ D) {c : E} (hc : c ∈ ball 0 r) {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) :
    ∃ t : ℝ, 0 < t ∧ closedBall c t ⊆ ball 0 r ∧ ∃ B : ℝ≥0, ∀ i,
      (∀ x ∈ closedBall c t, ‖fderiv ℝ (fderiv ℝ (f i ∘ φ i)) x‖ ≤ B) ∧
      HolderOnWith B α (fderiv ℝ (fderiv ℝ (f i ∘ φ i))) (closedBall c t) := by
  let : NeZero n := ⟨by simpa only [Coordinates,finrank_euclideanSpace_fin] using
    (NeZero.ne (Module.finrank ℝ E))⟩
  obtain ⟨R,hR,hsub⟩ := Metric.isOpen_iff.mp isOpen_ball c hc
  let a i := (h i).chart.principal
  let B := n * coordinateMetricBound n L
  let P := coordinateInverseBound n m
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hP : 0 ≤ P := coordinateInverseBound_nonneg n m
  let Λ := Real.toNNReal (∑ _ : I, (Real.toNNReal (inversePartialBound n m L r) : ℝ) *
    modelBasisBound n)
  have hLip i l t : LipschitzOnWith Λ (a i l t) (ball 0 r) := by
    obtain ⟨_,rfl,hlip⟩ := (h i).principal_bounds
    exact hlip l t
  have hco i {x:E} (hx : x ∈ ball 0 r) l t : |a i l t x| ≤ P := by
    let z : coordinateBall n r := ⟨x,hx⟩
    change |parameterScalar _ (z:E)| ≤ _
    rw [parameterScalar_apply,IsChart.inverseEntry,(h i).chart.inner_grad_linearCoordinate]
    exact (h i).chart.chartInvGram_bound (h i).ellipticity z l t
  let z : coordinateBall n r := ⟨c,hc⟩
  have hsy i l t : a i l t c = a i t l c := by
    change parameterScalar _ (z:E) = parameterScalar _ (z:E)
    simp only [parameterScalar_apply,IsChart.inverseEntry]
    exact (h i).chart.coordinateMetric.symm ..
  have he i (d : I → ℝ) : ∑ l, d l ^ 2 ≤ B * ∑ l, ∑ t, a i l t c * d l * d t := by
    simpa only [a, IsChart.principal, show c = (z:E) from rfl, parameterScalar_apply] using
      (h i).chart.inverseEntry_coercive (h i).ellipticity z d
  let b := modelBasis n
  obtain ⟨l,L',hl,hL',hæ⟩ := exists_ellipticityBounds_of_frame b B.toNNReal P.toNNReal
  let W := (coordinateSlope n L G).toNNReal
  let T := ((n * modelBasisBound n)^2 * (coordinateMetricBound n L * H +
    chartHessianDrift n m r * coordinateSlope n L G)).toNNReal
  have hu i := (h i).chart.contDiffOn_scalar_comp (hf i).contMDiffOn
  have hw i x (hx : x ∈ ball 0 r) : ‖fderiv ℝ (f i ∘ φ i) x‖ ≤ W :=
    (norm_fderiv_comp_le (h i) (hf i).contMDiffOn ⟨_,hx⟩ (hg i _)).trans (Real.le_coe_toNNReal _)
  have hjet i : LipschitzOnWith T (fderiv ℝ (f i ∘ φ i)) (ball 0 r) := by
    apply (convex_ball (0:E) r).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · exact fun x hx => (((hu i).contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (m := 1)
        (by simp)).differentiableAt one_ne_zero
    intro x hx
    exact NNReal.coe_le_coe.mp ((norm_second_derivative_comp_chart_le (h i) (hf i) ⟨x,hx⟩
      H.coe_nonneg (hg i _) (hh i _)).trans (Real.le_coe_toNNReal _))
  have hβ i := HolderWith.restrict_iff.mp (holderWith_restrict_of_norm_le_of_lipschitzOnWith
    (by norm_num : (0:ℝ≥0) < 1) hα'.le (hw i) (hjet i))
  let Δ i := laplacian (LeviCivita (g i)) (g i) (f i)
  let G' := (coordinateSlope n L D).toNNReal
  have hlip i : LipschitzOnWith G' (Δ i ∘ φ i) (ball 0 r) := by
    have hd := contMDiff_laplacian_leviCivita (g i) (hf i)
    apply (convex_ball (0:E) r).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · exact fun x hx => (((h i).chart.contDiffOn_scalar_comp hd.contMDiffOn).contDiffAt
        (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    intro x hx
    exact NNReal.coe_le_coe.mp ((norm_fderiv_comp_le (h i) hd.contMDiffOn ⟨x,hx⟩ (hD i _)).trans
      (Real.le_coe_toNNReal _))
  obtain ⟨t,ht,htR,D',hd'⟩ := exists_local_hessian_holderBound_of_lipschitz_forcing c hR
    (fun i => standardPrincipal b (a i)) hl hL'
    (fun i => standardPrincipal_posDef b (posDef_of_coercivity hB (hsy i) (he i)))
    (fun i => hæ (a i) c (by simpa only [Real.coe_toNNReal _ hP] using hco i hc)
      (by simpa only [Real.coe_toNNReal _ hB] using he i))
    (fun i l t => (lipschitzOnWith_standardPrincipal b (a i) (hLip i) l t).mono hsub)
    (B := Real.toNNReal ((∑ l, ‖b l‖)^2 * P)) (fun i l t x hx =>
      (abs_standardPrincipal_le b (a i) (hco i (hsub hx)) l t).trans (Real.le_coe_toNNReal _))
    (fun i => (hu i).mono hsub) (fun i x _ => hv i (φ i x)) (fun i x hx => hw i x (hsub hx))
    hα hα' (fun i => (hβ i).mono hsub) (fun i x _ => hΔ i (φ i x))
    (fun i => (hlip i).mono hsub) (fun i _ hx =>
      (h i).chart.standardPrincipal_eq_laplacian (hf i).contMDiffOn (hsub hx))
  exact ⟨t,ht,(closedBall_subset_ball htR).trans hsub,D',hd'⟩

end DifferentialGeometry.HarmonicRadius

import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.JetCompactness

/-! Compactness of coordinate changes, including their first derivatives, with smooth cutoffs. -/
noncomputable section
open Set Metric Filter Manifold Function
open scoped ContDiff Manifold Topology NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius DifferentialGeometry.Geometry Geometry.Operator
  Geometry.Connection Geometry.Curvature Tensor0SBundle PoissonHessian
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- Transplant a fixed test by one harmonic chart and read it through another. Every such
sequence is precompact in the actual first-jet norm on each smaller closed parameter ball.
The two charts may have disjoint or changing overlaps. -/
theorem exists_body_chart_firstJet_limit {n : ℕ} {m L r s : ℝ} (hsr : s < r)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (x y : ∀ i, M i)
    (φ ψ : ∀ i, OpenPartialHomeomorph (Euc n) (M i))
    (hφ : ∀ i, IsEllipticChart (g i) m L (x i) r (φ i))
    (hψ : ∀ i, IsEllipticChart (g i) m L (y i) r (ψ i))
    (u : Euc n → ℝ) (hu : ContDiff ℝ ∞ u) {K : Set (Euc n)}
    (hK : IsCompact K) (hKr : K ⊆ ball 0 r) (hsupp : support u ⊆ K) :
    let f (i : ℕ) := transplant (φ i) r u ∘ ψ i
    ∃ (σ : ℕ → ℕ) (G : closedBall (0 : Euc n) s → ℝ × (Euc n →L[ℝ] ℝ)),
      StrictMono σ ∧ Continuous G ∧ TendstoUniformly (fun i (z : closedBall (0 : Euc n) s) =>
        (f (σ i) z,fderiv ℝ (f (σ i)) z.val)) G atTop := by
  let v (i : ℕ) := transplant (φ i) r u
  let f (i : ℕ) := v i ∘ ψ i
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨A,C,hA,hC,hD,hDD⟩ := exists_test_jet_bounds hu hK
  let G := A/m
  let H := (n : ℝ)^2 * coordinateInverseBound n m * (C + chartHessianDrift n m r * A)
  have hs i : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (v i) :=
    ((hφ i).chart.transplant_smooth_compact hu hK hKr hsupp).1
  have hjet i z := (hφ i).transplant_jet_bounds hu hK hKr hsupp hA hC hD hDD z
  have hH : 0 ≤ H := (Real.sqrt_nonneg _).trans (hjet 0 (x 0)).2
  have hv (i : ℕ) (y : M i) : ‖v i y‖ ≤ max B 0 := by
    by_cases hy : v i y = 0
    · rw [hy,norm_zero]; exact le_max_right .. 
    · have h := (hφ i).chart.support_transplant_subset hsupp hy
      obtain ⟨z,hz,rfl⟩ := h
      have he := (hφ i).chart.transplant_comp u hz.2
      change v i (φ i z) = u z at he
      rw [he]
      exact (hB z hz.1).trans (le_max_left ..)
  apply exists_uniform_firstJet_subseq hsr f
    (fun i => (hψ i).chart.contDiffOn_scalar_comp (hs i).contMDiffOn)
    (fun i z _ => hv i (ψ i z))
  · intro i z hz
    exact norm_fderiv_comp_le (hψ i) (hs i).contMDiffOn ⟨z,hz⟩ (hjet i _).1
  · intro i z hz
    exact norm_second_derivative_comp_chart_le (hψ i) (hs i) ⟨z,hz⟩ hH (hjet i _).1
      (hjet i _).2

end DifferentialGeometry.FourManifold

import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.ChartLimit

/-! Convergence of the genuine metric first jets in the printed Cartesian coordinates. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Riemannian DifferentialGeometry.Geometry Tensor.Coordinates
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {r : ℝ}

/-- Extend the actual coefficient field by zero only to express its Euclidean
derivatives on its open domain. -/
def parameterForm (G : C(coordinateBall n r, MetricCoefficients n)) (z : Euc n) :
    MetricCoefficients n := by
  classical
  exact if hz : z ∈ ball 0 r then G ⟨z, hz⟩ else 0

private theorem parameterForm_apply (G : C(coordinateBall n r, MetricCoefficients n))
    (x v w : Euc n) : parameterForm G x v w = parameterScalar (fun z => G z v w) x := by
  classical
  by_cases hx : x ∈ ball 0 r <;> simp [parameterForm, parameterScalar, hx]

private theorem differentiableAt_of_basis_apply {V F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → Euc n →L[ℝ] F} {x : V}
    (h : ∀ i, DifferentiableAt ℝ (fun z => f z (modelBasis n i)) x) : DifferentiableAt ℝ f x := by
  let b := modelBasis n
  let e : (Euc n →L[ℝ] F) ≃L[ℝ] (ModelIndex n → F) :=
    (b.equivFunL.arrowCongr (ContinuousLinearEquiv.refl ℝ F)).trans (ContinuousLinearEquiv.piRing _)
  have he (A : Euc n →L[ℝ] F) (i : ModelIndex n) : e A i = A (b i) := by
    change A (b.equivFunL.symm (Pi.single i 1)) = A (b i)
    congr 1
    change b.equivFun.symm (Pi.single i 1) = b i
    simp
  have hh : DifferentiableAt ℝ (fun z => e (f z)) x := differentiableAt_pi.mpr fun i =>
    by simpa only [he] using h i
  exact e.symm.differentiableAt.comp x hh |>.congr_of_eventuallyEq
    (Eventually.of_forall fun z => (e.symm_apply_apply (f z)).symm)

private theorem tendsto_bilinear_apply_of_basis {Q : ℕ → MetricCoefficients n}
    {A : MetricCoefficients n}
    (h : ∀ i j, Tendsto (fun s => Q s (modelBasis n i) (modelBasis n j)) atTop
      (𝓝 (A (modelBasis n i) (modelBasis n j)))) (u v : Euc n) :
    Tendsto (fun s => Q s u v) atTop (𝓝 (A u v)) := by
  let b := modelBasis n
  have right (i : ModelIndex n) : Tendsto (fun s => Q s (b i) v) atTop (𝓝 (A (b i) v)) := by
    have hs := tendsto_finsetSum Finset.univ (fun j _ => (h i j).const_mul (b.repr v j))
    have he (P : MetricCoefficients n) :
        ∑ j, b.repr v j * P (b i) (b j) = P (b i) v := by
      have hh := congrArg (P (b i)) (b.sum_repr v)
      simpa only [map_sum, map_smul, smul_eq_mul] using hh
    have hf : (fun s => Q s (b i) v) = fun s => ∑ j, b.repr v j * Q s (b i) (b j) :=
      funext fun s => (he (Q s)).symm
    rw [hf, ← he A]; exact hs
  have hs := tendsto_finsetSum Finset.univ (fun i _ => (right i).const_mul (b.repr u i))
  have he (P : MetricCoefficients n) : ∑ i, b.repr u i * P (b i) v = P u v := by
    have hh := congrArg (fun w => P w v) (b.sum_repr u)
    simpa only [map_sum, map_smul, sum_apply, smul_apply,
      smul_eq_mul] using hh
  simpa only [he] using hs

variable {m L : ℝ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {p : ∀ i, M i}
  {φ : ∀ i, OpenPartialHomeomorph (Euc n) (M i)}
  {h : ∀ i, IsEllipticChart (g i) m L (p i) r (φ i)} {σ : ℕ → ℕ}
  {G : C(coordinateBall n r, MetricCoefficients n)}

/-- Derivatives of metric coefficients converge in every fixed Cartesian direction
and on every fixed pair of input vectors, including the standard coordinate basis. -/
theorem IsHolderChartLimit.tendsto_metric_firstJet_at (H : IsHolderChartLimit h σ G)
    {x : Euc n} (hx : x ∈ ball 0 r) (u v d : Euc n) :
    Tendsto (fun s => fderiv ℝ (fun z => pullbackMetricCoefficients (g (σ s)) (φ (σ s)) z u v)
      x d) atTop (𝓝 (fderiv ℝ (fun z => parameterForm G z u v) x d)) := by
  let F (s : ℕ) := pullbackMetricCoefficients (g (σ s)) (φ (σ s))
  let b := modelBasis n
  have hF (s : ℕ) : DifferentiableAt ℝ (F s) x :=
    ((contDiffOn_pullback_metric_coefficients (g (σ s)) isOpen_ball
      (h (σ s)).chart.smooth).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (parameterForm G) x := by
    apply differentiableAt_of_basis_apply
    intro i
    apply differentiableAt_of_basis_apply
    intro j
    simpa only [parameterForm_apply, limitEntry] using ((H.contDiff i j).contDiffAt
      (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have jet {A : Euc n → MetricCoefficients n} (hA : DifferentiableAt ℝ A x) (w v : Euc n) :
      fderiv ℝ (fun z => A z w v) x d = fderiv ℝ A x d w v := by
    rw [fderiv_apply_fixed (hA.clm_apply (differentiableAt_const _)), fderiv_apply_fixed hA]
  change Tendsto (fun s => fderiv ℝ (fun z => F s z u v) x d) _ _
  simp only [jet (hF _), jet hG]
  apply tendsto_bilinear_apply_of_basis
  intro i j
  have hh := (H.fderiv_uniform {x} isCompact_singleton (singleton_subset_iff.mpr hx) i j).tendsto_at
    (mem_singleton x)
  have hd := ((continuous_id (X := Euc n →L[ℝ] ℝ)).clm_apply
    (continuous_const (y := d))).continuousAt.tendsto.comp hh
  have hfs (s : ℕ) : parameterScalar ((h (σ s)).chart.metricEntry i j) =ᶠ[𝓝 x]
      fun z => F s z (b i) (b j) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    rw [parameterScalar, dite_eq_left hz]
    exact (h (σ s)).chart.coordinateMetric_inner _ _ _
  have hs (s : ℕ) := congrArg (fun D : Euc n →L[ℝ] ℝ => D d) (hfs s).fderiv_eq
  have hg : limitEntry G i j = fun z => parameterForm G z (b i) (b j) :=
    funext fun z => (parameterForm_apply ..).symm
  change Tendsto (fun s => fderiv ℝ (parameterScalar ((h (σ s)).chart.metricEntry i j)) x d)
    atTop (𝓝 (fderiv ℝ (limitEntry G i j) x d)) at hd
  simpa only [hs, hg, jet (hF _), jet hG] using hd

end DifferentialGeometry.HarmonicRadius

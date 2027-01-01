/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartJetRegularProof
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartFormula

/-! # Theorem 15.50 (iv): a vanishing Hessian gives a vanishing chart Laplacian, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5383.

`rsclChartLaplacianZero` proves the generic child `RsclChartLaplacianZeroStatement`
(`Thm1550RowSliceChartLocalChildren.lean`). Put `Ψ = c'⁻¹`, `z = c' q`. The chart Gram matrix
`G` is the pulled back metric matrix of `Ψ` at `z`, invertible (`rsclChartJetRegular`), so the
vectors `dΨ_z e_a` form a basis (`ChartFormula.exists_basis_of_det`), and on it the library
Hessian is the coordinate Hessian `∂_a∂_b f̃ - Γ^m_ab ∂_m f̃` of `f̃ = f ∘ Ψ` for `G`
(`ChartFormula.hessFun_basis_eq_jetHess`, the Levi-Civita connection read through `Ψ`). Each
coordinate Hessian entry vanishes, hence so does its contraction `rsclLap` with `G⁻¹`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- The coordinate Laplacian vanishes when every coordinate Hessian entry does. -/
theorem rsclLZ_lap_eq_zero {d : ℕ} (D : CoordJet d)
    (h : ∀ a c : Fin d, jetHess D a c = 0) :
    rsclLap (D.1 : Fin d → Fin d → ℝ) D.2.1 D.2.2.1 D.2.2.2 = 0 := by
  have hM : Matrix.of (D.1 : Fin d → Fin d → ℝ) = D.1 := rfl
  unfold rsclLap
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
  refine mul_eq_zero_of_right _ ?_
  have hc := h a c
  unfold jetHess jetChristoffel at hc
  unfold rsclChristoffel
  rw [hM]
  rw [← hc, sub_right_inj]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

section Chart

variable {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ N]

/-- The chart Gram matrix is the matrix of the coordinate jet of the pulled back metric. -/
theorem rsclLZ_gram_eq (g : SmoothRiemannianMetric (𝓡 d) N)
    (c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))) (Y : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    rsclChartG g c' z = (coordJet (pullbackMetricCoefficients g c'.symm) Y z).1 := by
  funext a c
  simp only [rsclChartG, sliceMetricCoord, coordJet, Matrix.of_apply,
    pullbackMetricCoefficients_apply, rsclE, basisVec]

/-- The coordinate derivatives of the chart Gram matrix are those of the jet. -/
theorem rsclLZ_dG_eq (g : SmoothRiemannianMetric (𝓡 d) N)
    (c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))) (Y : EuclideanSpace ℝ (Fin d) → ℝ)
    {z : EuclideanSpace ℝ (Fin d)}
    (hB : DifferentiableAt ℝ (pullbackMetricCoefficients g c'.symm) z) :
    rsclDG (rsclChartG g c') z = (coordJet (pullbackMetricCoefficients g c'.symm) Y z).2.1 := by
  have hfun : rsclChartG g c' = fun z' a c =>
      pullbackMetricCoefficients g c'.symm z' (rsclE a) (rsclE c) := by
    funext z' a c
    simp only [rsclChartG, sliceMetricCoord, pullbackMetricCoefficients_apply]
  rw [hfun]
  funext m a c
  simp only [rsclDG, coordJet]
  rw [fderiv_clm_apply (hB.clm_apply (differentiableAt_const _))
    (differentiableAt_const _), fderiv_clm_apply hB (differentiableAt_const _)]
  simp [rsclE, basisVec]

end Chart

/-- The second coordinate derivatives agree with the iterated derivative. -/
theorem rsclLZ_d2_eq {d : ℕ} {Y : EuclideanSpace ℝ (Fin d) → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hY : DifferentiableAt ℝ (fderiv ℝ Y) z) (a c : Fin d) :
    rsclD2 Y z a c = iteratedFDeriv ℝ 2 Y z ![rsclE a, rsclE c] := by
  simp only [rsclD2]
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hY (differentiableAt_const _)]
  simp

/-- **Generic child (`∇²f = 0` gives a vanishing chart Laplacian), proved.** -/
theorem rsclChartLaplacianZero : RsclChartLaplacianZeroStatement.{u} := by
  intro d N _ _ _ _ _ g c' hc' f hf q hq hH
  classical
  have hz : c' q ∈ c'.target := c'.map_source hq
  have hqz : c'.symm (c' q) = q := c'.left_inv hq
  have hcs : ContMDiffOn (𝓡 d) (𝓡 d) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hto : IsOpen c'.target := c'.open_target
  have hΨ : ContMDiffAt (𝓡 d) (𝓡 d) ∞ c'.symm (c' q) := hcs.contMDiffAt (hto.mem_nhds hz)
  have hGe := rsclLZ_gram_eq g c' (fun v => f (c'.symm v)) (c' q)
  have hdet : (coordJet (pullbackMetricCoefficients g c'.symm) (fun v => f (c'.symm v))
      (c' q)).1.det ≠ 0 := by
    have h0 := (rsclChartJetRegular g c' hc' f hf).2 (c' q) hz
    rw [hGe] at h0
    exact h0
  set L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    mfderiv (𝓡 d) (𝓡 d) c'.symm (c' q) with hL
  have hdet' : (Matrix.of fun i j => g.inner (c'.symm (c' q)) (L (basisVec i))
      (L (basisVec j))).det ≠ 0 := by
    have hm : (coordJet (pullbackMetricCoefficients g c'.symm) (fun v => f (c'.symm v))
        (c' q)).1 = Matrix.of fun i j => g.inner (c'.symm (c' q)) (L (basisVec i))
          (L (basisVec j)) := by
      ext i j
      simp only [coordJet, Matrix.of_apply, pullbackMetricCoefficients_apply, hL]
      rfl
    rw [← hm]
    exact hdet
  obtain ⟨b, hb⟩ := ChartFormula.exists_basis_of_det L (g.inner (c'.symm (c' q)))
    (by simp) hdet'
  have hjet : ∀ a c : Fin d, jetHess (coordJet (pullbackMetricCoefficients g
      c'.symm) (fun v => f (c'.symm v)) (c' q)) a c = 0 := by
    intro a c
    rw [← ChartFormula.hessFun_basis_eq_jetHess g hΨ hf hdet b hb a c]
    have h2 := hessTensorAt_apply g f q (b a) (b c)
    rw [hH, Tensor0SSpace.zero_apply] at h2
    rw [hqz]
    exact h2.symm
  have hBd : DifferentiableAt ℝ (pullbackMetricCoefficients g c'.symm) (c' q) :=
    ((contDiffOn_pullback_metric_coefficients g hto hcs).contDiffAt
      (hto.mem_nhds hz)).differentiableAt (by simp)
  have hYs : ContDiffAt ℝ ∞ (f ∘ c'.symm) (c' q) :=
    (contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hcs)).contDiffAt (hto.mem_nhds hz)
  have hYd : DifferentiableAt ℝ (fderiv ℝ (f ∘ c'.symm)) (c' q) :=
    (hYs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hD2 : rsclD2 (f ∘ c'.symm) (c' q) = (coordJet (pullbackMetricCoefficients g c'.symm)
      (fun v => f (c'.symm v)) (c' q)).2.2.2 := by
    funext a c
    exact rsclLZ_d2_eq hYd a c
  have hD1 : rsclD1 (f ∘ c'.symm) (c' q) = (coordJet (pullbackMetricCoefficients g c'.symm)
      (fun v => f (c'.symm v)) (c' q)).2.2.1 := by
    funext a
    simp only [rsclD1, coordJet, rsclE, basisVec]
    rfl
  rw [rsclLZ_dG_eq g c' (fun v => f (c'.symm v)) hBd, hD2, hD1, hGe]
  exact rsclLZ_lap_eq_zero _ hjet

end RicciFlow.Bamler.Structure

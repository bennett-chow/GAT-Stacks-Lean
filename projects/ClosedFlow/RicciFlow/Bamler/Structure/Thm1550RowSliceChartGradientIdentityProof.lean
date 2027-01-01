/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartJetRegularProof
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartMetricC0Proof

/-! # Theorem 15.50 (iv): the gradient pairing in a chart, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5383.

`rsclChartGradientIdentity` proves the generic child `RsclChartGradientIdentityStatement`
(`Thm1550RowSliceChartLocalChildren.lean`). At `p = c'⁻¹ z` put `L = dc'⁻¹(z)`, bijective. By
the chain rule `∂_a f̃ = df(L e_a) = g(∇f, L e_a)` (`rscl_fderiv_comp_symm_eq_inner`). Write
`∇h = L v`; then `∂_b h̃ = g(L e_b, L v) = (G v)_b` and
`g(∇f, ∇h) = Σ_c v_c g(∇f, L e_c) = ∂f̃ · v = ∂f̃ · G⁻¹(G v) = G^{ab} ∂_a f̃ ∂_b h̃`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology Matrix
universe u
namespace RicciFlow.Bamler.Structure

/-- A vector of `ℝᵈ` is the combination of the basis vectors with its coordinates. -/
theorem rscl_sum_smul_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i, v i • rsclE i = v := by
  classical
  ext i
  simp [rsclE, Pi.single_apply]

section Chart

variable {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ N]

/-- **The chain rule through an inverse chart:** `∂_v (F ∘ c'⁻¹)(z) = g(∇F, dc'⁻¹(z) v)`. -/
theorem rscl_fderiv_comp_symm_eq_inner (g : SmoothRiemannianMetric (𝓡 d) N)
    {c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {F : N → ℝ}
    (hF : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ F) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ c'.target)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (F ∘ c'.symm) z v = g.inner (c'.symm z) (gradientFun g F (c'.symm z))
      (mfderiv (𝓡 d) (𝓡 d) c'.symm z v) := by
  have hcs : ContMDiffOn (𝓡 d) (𝓡 d) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hcsd : MDifferentiableAt (𝓡 d) (𝓡 d) c'.symm z :=
    (hcs.contMDiffAt (c'.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hFd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) F (c'.symm z) :=
    (hF (c'.symm z)).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply z hFd hcsd v
  rw [mvfderiv_eq_fderiv] at h
  rw [inner_gradientFun, ← h]
  rfl

/-- **The gradient pairing at `c'⁻¹ z` in the chart.** -/
theorem rscl_grad_identity_at (g : SmoothRiemannianMetric (𝓡 d) N)
    {c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {f h : N → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ h)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ c'.target) :
    g.inner (c'.symm z) (gradientFun g f (c'.symm z)) (gradientFun g h (c'.symm z)) =
      rsclGrad (rsclChartG g c' z) (rsclD1 (f ∘ c'.symm) z) (rsclD1 (h ∘ c'.symm) z) := by
  classical
  set p := c'.symm z
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    mfderiv (𝓡 d) (𝓡 d) c'.symm z
  have hinj : Function.Injective L :=
    (mdifferentiable_of_mem_atlas (I := 𝓡 d) hc').symm.mfderiv_injective (by simpa using hz)
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective
      (f := (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))).1 hinj
  obtain ⟨v, hv⟩ := hsurj (gradientFun g h p)
  set vv : Fin d → ℝ := fun c => v c with hvv
  set G := Matrix.of (rsclChartG g c' z)
  have hGe : ∀ a b, G a b = g.inner p (L (rsclE a)) (L (rsclE b)) := fun _ _ => rfl
  have hdet : G.det ≠ 0 := (rsclChartJetRegular g c' hc' f hf).2 z hz
  have hAG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.2 hdet)
  have hexp : ∀ (x : TangentSpace (𝓡 d) p) (w : EuclideanSpace ℝ (Fin d)),
      g.inner p x (L w) = ∑ c, w c * g.inner p x (L (rsclE c)) := by
    intro x w
    conv_lhs => rw [← rscl_sum_smul_single w]
    rw [map_sum]
    refine (map_sum (g.inner p x) (fun c => L (w c • rsclE c)) Finset.univ).trans ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul]
    exact (g.inner p x).map_smul (w c) (L (rsclE c))
  set α := rsclD1 (f ∘ c'.symm) z
  set β := rsclD1 (h ∘ c'.symm) z
  have hαc : ∀ c, g.inner p (gradientFun g f p) (L (rsclE c)) = α c := fun c =>
    (rscl_fderiv_comp_symm_eq_inner g hc' hf hz (rsclE c)).symm
  have hβ : β = G *ᵥ vv := by
    funext b
    change fderiv ℝ (h ∘ c'.symm) z (rsclE b) = _
    rw [rscl_fderiv_comp_symm_eq_inner g hc' hh hz, g.symm, ← hv, hexp]
    simp only [Matrix.mulVec, dotProduct, hGe, hvv]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  calc g.inner p (gradientFun g f p) (gradientFun g h p)
      = g.inner p (gradientFun g f p) (L v) := by rw [hv]
    _ = ∑ c, v c * g.inner p (gradientFun g f p) (L (rsclE c)) := hexp _ _
    _ = ∑ c, v c * α c := Finset.sum_congr rfl fun c _ => by rw [hαc c]
    _ = α ⬝ᵥ (G⁻¹ *ᵥ β) := by
      rw [hβ, Matrix.mulVec_mulVec, hAG, Matrix.one_mulVec]
      simp only [dotProduct, hvv]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    _ = rsclGrad (rsclChartG g c' z) α β := by
      simp only [rsclGrad, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Chart

/-- **Generic child (gradient pairing in a chart), proved.** -/
theorem rsclChartGradientIdentity : RsclChartGradientIdentityStatement.{u} := by
  intro d N _ _ _ g c' hc' f h hf hh q hq
  have := rscl_grad_identity_at g hc' hf hh (c'.map_source hq)
  rwa [c'.left_inv hq] at this

/-! ## The chart-local statements over the remaining open children -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Thm1550RowSliceGradientChartLocalStatement` over its two open row children** (the
generic children and the `C⁰` metric extraction are proved). -/
theorem thm1550RowSliceGradientChartLocal_of_rowChildren {k : ℕ}
    (hY : Thm1550RowSliceChartSplitJetStatement.{u} E k)
    (hR : Thm1550RowSliceChartGradientIdentityStatement.{u} E k) :
    Thm1550RowSliceGradientChartLocalStatement.{u} E k :=
  thm1550RowSliceGradientChartLocal_of_children rsclChartJetRegular rsclChartGradientIdentity
    thm1550RowSliceChartMetricC0 hY hR

/-- **`Thm1550RowSliceLaplacianChartLocalStatement` over its open children** (the jet
regularity and the `C⁰` metric extraction are proved). -/
theorem thm1550RowSliceLaplacianChartLocal_of_rowChildren {k : ℕ}
    (hlapz : RsclChartLaplacianZeroStatement.{u})
    (hG1 : Thm1550RowSliceChartMetricC1Statement.{u} E)
    (hY : Thm1550RowSliceChartSplitJetStatement.{u} E k)
    (hR : Thm1550RowSliceChartLaplacianIdentityStatement.{u} E k) :
    Thm1550RowSliceLaplacianChartLocalStatement.{u} E k :=
  thm1550RowSliceLaplacianChartLocal_of_children rsclChartJetRegular hlapz
    thm1550RowSliceChartMetricC0 hG1 hY hR

end RicciFlow.Bamler.Structure

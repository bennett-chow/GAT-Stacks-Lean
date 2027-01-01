/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartLaplacianIdentityChildren
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartLaplacianZeroProof
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartGradientIdentityProof
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartMetricC1Proof
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartSplitJetProof

/-! # Theorem 15.50 (iv): the Laplacian in standard coordinates on an open `O ⊆ ℝᵈ`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5383.

`rlapidEuclidOpenLaplacian` proves the generic child `RlapidEuclidOpenLaplacianStatement`
(`Thm1550RowSliceChartLaplacianIdentityChildren.lean`). At `z ∈ O` take the chart
`c' = chartAt ℝᵈ ⟨z, _⟩` of `O`: it is the inclusion, so `c'⁻¹ z' = ⟨z', _⟩` and
`dc'⁻¹ = id` on `O`. Hence near `z` the Gram field `G` is the chart Gram matrix of `c'` and
`F = (F ∘ val) ∘ c'⁻¹`, so the coordinate jets agree. The coordinate Laplacian of the chart is
the library Laplacian (`sliceChartLaplacianFormula`, through `hessFun_basis_eq_jetHess`), and
`rsclLap` on a coordinate jet is `jetLaplacian`.

Consequences: `thm1550RowSliceChartLaplacianIdentity` (no hypotheses) and the chart-local
Laplacian parent `thm1550RowSliceLaplacianChartLocal`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open TopologicalSpace
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The coordinate Laplacian of a coordinate jet is `jetLaplacian`. -/
theorem rlapidEO_rsclLap_eq_jetLaplacian {d : ℕ} (D : CoordJet d) :
    rsclLap (D.1 : Fin d → Fin d → ℝ) D.2.1 D.2.2.1 D.2.2.2 = jetLaplacian D := by
  have hM : Matrix.of (D.1 : Fin d → Fin d → ℝ) = D.1 := rfl
  unfold rsclLap jetLaplacian jetHess jetChristoffel rsclChristoffel
  rw [hM]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine congrArg (D.1⁻¹ a b * ·) ?_
  rw [sub_right_inj]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

/-- **Generic child (b), proved: the Laplacian in standard coordinates on an open `O ⊆ ℝᵈ`.** -/
theorem rlapidEuclidOpenLaplacian : RlapidEuclidOpenLaplacianStatement := by
  intro d O _ g F G hF hG z hz
  classical
  set x₀ : O := ⟨z, hz⟩
  set c' := chartAt (EuclideanSpace ℝ (Fin d)) x₀ with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin d)) O := chart_mem_atlas _ x₀
  have hsrc : ∀ q : O, q ∈ c'.source := by
    intro q
    rw [hc'def]
    simp only [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source,
      chartAt_self_eq, OpenPartialHomeomorph.refl_source, preimage_univ, mem_univ]
  have happ : ∀ q : O, c' q = (q : EuclideanSpace ℝ (Fin d)) := fun _ => rfl
  have htgt : ∀ z' ∈ O, z' ∈ c'.target := fun z' hz' => by
    have h := c'.map_source (hsrc ⟨z', hz'⟩)
    rwa [happ] at h
  have hsymm : ∀ z' (hz' : z' ∈ O), c'.symm z' = ⟨z', hz'⟩ := by
    intro z' hz'
    have h := c'.left_inv (hsrc ⟨z', hz'⟩)
    rwa [happ] at h
  have hcs : ContMDiffOn (𝓡 d) (𝓡 d) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hto : IsOpen c'.target := c'.open_target
  have hOn : (O : Set (EuclideanSpace ℝ (Fin d))) ∈ 𝓝 z := O.isOpen.mem_nhds hz
  have hDsymm : ∀ z' (hz' : z' ∈ O) (u : EuclideanSpace ℝ (Fin d)),
      mfderiv (𝓡 d) (𝓡 d) c'.symm z' u = u := by
    intro z' hz' u
    have hmd : MDifferentiableAt (𝓡 d) (𝓡 d) c'.symm z' :=
      (hcs.contMDiffAt (hto.mem_nhds (htgt z' hz'))).mdifferentiableAt (by simp)
    have hval : MDifferentiableAt (𝓡 d) (𝓡 d) (Subtype.val : O → EuclideanSpace ℝ (Fin d))
        (c'.symm z') :=
      (contMDiff_subtype_val (I := 𝓡 d) (U := O) (n := ∞)).mdifferentiable (by simp) _
    have hc := mfderiv_comp_apply z' hval hmd u
    have heq : (Subtype.val ∘ c'.symm) =ᶠ[𝓝 z'] id := by
      filter_upwards [O.isOpen.mem_nhds hz'] with w hw
      simp [hsymm w hw]
    have h1 : mfderiv (𝓡 d) (𝓡 d) (Subtype.val ∘ c'.symm) z' u = u := by
      simp only [heq.mfderiv_eq, mfderiv_id]
      rfl
    rw [hc, mfderiv_subtype_val_apply (I := 𝓡 d) O (c'.symm z')] at h1
    exact h1
  set f : O → ℝ := F ∘ Subtype.val with hfdef
  have hf : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f :=
    (contMDiffOn_iff_contDiffOn.2 hF).comp_contMDiff
      (contMDiff_subtype_val (I := 𝓡 d) (U := O) (n := ∞)) fun q => q.2
  -- the jet of the data is the chart jet
  have hGeq : ∀ z' (hz' : z' ∈ O), G z' = rsclChartG g c' z' := by
    intro z' hz'
    funext a b
    rw [hG z' hz' a b]
    simp only [rsclChartG, sliceMetricCoord]
    rw [hDsymm z' hz', hDsymm z' hz', hsymm z' hz']
  have hGev : G =ᶠ[𝓝 z] rsclChartG g c' := by
    filter_upwards [hOn] with w hw
    exact hGeq w hw
  have hDG : rsclDG G z = rsclDG (rsclChartG g c') z := by
    funext m a b
    simp only [rsclDG]
    have h : (fun z' => G z' a b) =ᶠ[𝓝 z] fun z' => rsclChartG g c' z' a b :=
      hGev.mono fun w hw => congrFun (congrFun hw a) b
    rw [h.fderiv_eq]
  have hFev : F =ᶠ[𝓝 z] (f ∘ c'.symm) := by
    filter_upwards [hOn] with w hw
    simp [hfdef, hsymm w hw]
  have hD1 : rsclD1 F z = rsclD1 (f ∘ c'.symm) z := by
    funext a
    simp only [rsclD1]
    rw [hFev.fderiv_eq]
  have hD2 : rsclD2 F z = rsclD2 (f ∘ c'.symm) z := by
    funext a b
    simp only [rsclD2]
    have h : (fun z' => fderiv ℝ F z' (rsclE b)) =ᶠ[𝓝 z]
        fun z' => fderiv ℝ (f ∘ c'.symm) z' (rsclE b) :=
      (hFev.fderiv (𝕜 := ℝ)).mono fun w hw => congrArg (fun L => L (rsclE b)) hw
    rw [h.fderiv_eq]
  rw [hGeq z hz, hDG, hD1, hD2]
  -- the chart jet is the coordinate jet of the pulled back metric
  have hzt : z ∈ c'.target := htgt z hz
  have hΨ : ContMDiffAt (𝓡 d) (𝓡 d) ∞ c'.symm z := hcs.contMDiffAt (hto.mem_nhds hzt)
  have hGe := rsclLZ_gram_eq g c' (fun v => f (c'.symm v)) z
  have hdet : (coordJet (pullbackMetricCoefficients g c'.symm) (fun v => f (c'.symm v))
      z).1.det ≠ 0 := by
    have h0 := (rsclChartJetRegular g c' hc' f hf).2 z hzt
    rw [hGe] at h0
    exact h0
  have hBd : DifferentiableAt ℝ (pullbackMetricCoefficients g c'.symm) z :=
    ((contDiffOn_pullback_metric_coefficients g hto hcs).contDiffAt
      (hto.mem_nhds hzt)).differentiableAt (by simp)
  have hYs : ContDiffAt ℝ ∞ (f ∘ c'.symm) z :=
    (contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hcs)).contDiffAt (hto.mem_nhds hzt)
  have hYd : DifferentiableAt ℝ (fderiv ℝ (f ∘ c'.symm)) z :=
    (hYs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hD2' : rsclD2 (f ∘ c'.symm) z = (coordJet (pullbackMetricCoefficients g c'.symm)
      (fun v => f (c'.symm v)) z).2.2.2 := by
    funext a c
    exact rsclLZ_d2_eq hYd a c
  have hD1' : rsclD1 (f ∘ c'.symm) z = (coordJet (pullbackMetricCoefficients g c'.symm)
      (fun v => f (c'.symm v)) z).2.2.1 := by
    funext a
    simp only [rsclD1, coordJet, rsclE, basisVec]
    rfl
  rw [rsclLZ_dG_eq g c' (fun v => f (c'.symm v)) hBd, hD2', hD1', hGe,
    rlapidEO_rsclLap_eq_jetLaplacian]
  have hx : c'.symm z = x₀ := hsymm z hz
  rw [← hx]
  exact sliceChartLaplacianFormula (E := EuclideanSpace ℝ (Fin d)) O g d c'.symm f z
    (by simp) hΨ hf hdet

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Thm1550RowSliceChartLaplacianIdentityStatement`, proved.** -/
theorem thm1550RowSliceChartLaplacianIdentity {k : ℕ} :
    Thm1550RowSliceChartLaplacianIdentityStatement.{u} E k :=
  thm1550RowSliceChartLaplacianIdentity_of_euclid rlapidEuclidOpenLaplacian

/-- **`Thm1550RowSliceLaplacianChartLocalStatement`, proved**: all its children are proved. -/
theorem thm1550RowSliceLaplacianChartLocal {k : ℕ} :
    Thm1550RowSliceLaplacianChartLocalStatement.{u} E k :=
  thm1550RowSliceLaplacianChartLocal_of_rowChildren rsclChartLaplacianZero
    thm1550RowSliceChartMetricC1 thm1550RowSliceChartSplitJet
    thm1550RowSliceChartLaplacianIdentity

end RicciFlow.Bamler.Structure

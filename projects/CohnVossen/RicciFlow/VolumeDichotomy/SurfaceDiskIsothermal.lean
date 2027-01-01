/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Elliptic.Euclidean.Dirichlet.SmoothSolution
import DifferentialGeometry.Analysis.Elliptic.Planar.Conductivity.StreamFunction
import DifferentialGeometry.Analysis.Elliptic.Planar.Conductivity.Noncritical
import DifferentialGeometry.Analysis.Elliptic.Planar.Conductivity.Univalent
import DifferentialGeometry.Analysis.Elliptic.Coefficients.Extension
import DifferentialGeometry.Geometry.Metric.Euclidean.Construction
import DifferentialGeometry.Geometry.Curvature.PositiveSectional
import DifferentialGeometry.Analysis.Complex.RiemannMapping.DiskCoordinates
import DifferentialGeometry.Analysis.Complex.Beltrami.Conformality
import DifferentialGeometry.Analysis.Calculus.Inverse.Derivative

/-! # Univalent metric Beltrami coordinates on a disk neighborhood

An actual smooth metric determines its conductivity. Smooth Dirichlet
replacement with affine boundary values and a stream function construct an
injective coordinate on the radius-three disk, with everywhere positive
Jacobian. No regularization of the metric or preexisting coordinate is used.
-/
noncomputable section
open Set Filter MeasureTheory Manifold InnerProductSpace DifferentialGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open scoped Manifold ContDiff Topology ENNReal ComplexConjugate
namespace RicciFlow.VolumeDichotomy

/-- Every actual smooth planar metric has an injective smooth solution of its
Beltrami equation on a neighborhood of the closed unit disk, with positive
Jacobian throughout the larger radius-three disk. -/
theorem exists_univalent_metric_beltrami_disk_coordinate
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) :
    ∃ W : ℂ → ℂ, ContDiffOn ℝ ∞ W (Metric.ball (0 : ℂ) 3) ∧
      InjOn W (Metric.ball (0 : ℂ) 3) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 3, 0 < (fderiv ℝ W z).toLinearMap.det) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 3,
        complexAntilinearPart (fderiv ℝ W z) =
          beltramiCoefficient (g.inner z (1 : ℂ) (1 : ℂ))
            (g.inner z Complex.I Complex.I) (g.inner z (1 : ℂ) Complex.I) *
            complexLinearPart (fderiv ℝ W z) := by
  let V := EuclideanSpace ℝ (Fin 2)
  let e := Complex.orthonormalBasisOneI.repr
  let a : ℂ → ℝ := fun z => g.inner z (1 : ℂ) (1 : ℂ)
  let b : ℂ → ℝ := fun z => g.inner z Complex.I Complex.I
  let c : ℂ → ℝ := fun z => g.inner z (1 : ℂ) Complex.I
  have ha (z : ℂ) : 0 < a z :=
    g.pos z (1 : ℂ) (by change (1 : ℂ) ≠ 0; exact one_ne_zero)
  have hd (z : ℂ) : 0 < a z * b z - c z ^ 2 := by
    apply gram_determinant_pos g z (1 : ℂ) Complex.I
    change LinearIndependent ℝ ![(1 : ℂ), Complex.I]
    simpa only [Complex.coe_basisOneI] using Complex.basisOneI.linearIndependent
  have hsmooth := contDiff_metric_inner g
  have hsa : ContDiff ℝ ∞ a :=
    (hsmooth.clm_apply contDiff_const).clm_apply contDiff_const
  have hsb : ContDiff ℝ ∞ b :=
    (hsmooth.clm_apply contDiff_const).clm_apply contDiff_const
  have hsc : ContDiff ℝ ∞ c :=
    (hsmooth.clm_apply contDiff_const).clm_apply contDiff_const
  let C : V → Matrix (Fin 2) (Fin 2) ℝ := fun x =>
    planarConductivity (a (e.symm x)) (b (e.symm x)) (c (e.symm x))
  have hC (i j : Fin 2) : ContDiffOn ℝ ∞ (fun x => C x i j) univ := by
    apply contDiffOn_planarConductivity
      (hsa.comp e.symm.toContinuousLinearEquiv.contDiff).contDiffOn
      (hsb.comp e.symm.toContinuousLinearEquiv.contDiff).contDiffOn
      (hsc.comp e.symm.toContinuousLinearEquiv.contDiff).contDiffOn
    intro x _
    exact hd (e.symm x)
  have hCp (x : V) : (C x).PosDef := planarConductivity_posDef (ha _) (hd _)
  have hCd (x : V) : (C x).det = 1 := det_planarConductivity (hd _)
  obtain ⟨B, hB, hBp, _⟩ := exists_smoothEllipticBilinearForm_extension
    isOpen_univ (isCompact_closedBall (0 : V) 3) (subset_univ _) C hC (fun x _ => hCp x)
  obtain ⟨A, u, v, hAB, _, hu, ht, hv, huv, _, _⟩ :=
    DeGiorgi.exists_smooth_dirichlet_solution_of_posDef (by norm_num : 2 ≤ 2) B hBp
      (0 : V) 3 (EuclideanSpace.single 0 1) 0
  have hsol := DeGiorgi.isHomogeneousWeakSolution_isSolution hu
  have hABon : EqOn A.a B.a (Metric.ball (0 : V) 3) := fun _ _ => congrFun hAB _
  have hAC (x : V) (hx : x ∈ Metric.ball (0 : V) 3) : A.a x = C x :=
    (congrFun hAB x).trans (hB x (Metric.ball_subset_closedBall hx))
  have hAd : ∀ x ∈ Metric.ball (0 : V) 3, (A.a x).det = 1 := by
    intro x hx
    rw [hAC x hx, hCd]
  have htrace : DeGiorgi.MemH01 (fun x => u x - x 0) (Metric.ball (0 : V) 3) := by
    simpa [PiLp.inner_apply, PiLp.single_apply] using ht
  obtain ⟨s, hs, hds⟩ := exists_smooth_stream_of_smooth_representative
    Metric.isOpen_ball (convex_ball (0 : V) 3) hsol B hABon hv huv
  let W : ℂ → ℂ := fun z => (v (e z) : ℂ) + (s (e z) : ℂ) * Complex.I
  have hemap : MapsTo e (Metric.ball (0 : ℂ) 3) (Metric.ball (0 : V) 3) := by
    intro z hz
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hz
  have hW : ContDiffOn ℝ ∞ W (Metric.ball (0 : ℂ) 3) :=
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hv.comp e.toContinuousLinearEquiv.contDiff.contDiffOn hemap)).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hs.comp e.toContinuousLinearEquiv.contDiff.contDiffOn hemap)).mul contDiffOn_const))
  refine ⟨W, hW,
    hsol.injOn_complex_stream_of_coordinate_trace (by norm_num : (0 : ℝ) < 3) le_rfl
      B hABon hAd htrace hv.continuousOn huv hds,
    hsol.det_fderiv_pos_of_coordinate_trace_stream (by norm_num : (0 : ℝ) < 3) le_rfl
      B hABon hAd htrace hv.continuousOn huv hds, ?_⟩
  intro z hz
  have hzV := hemap hz
  have hs0 := hds (e z) hzV
  have hsC : HasFDerivAt s
      (planarFluxForm (fun x => DeGiorgi.matMulE
        (planarConductivity (a z) (b z) (c z)) (DeGiorgi.smoothGradField v x)) (e z)) (e z) := by
    simpa only [planarFluxForm, hAC (e z) hzV, C, LinearIsometryEquiv.symm_apply_apply] using hs0
  exact beltrami_fderiv_of_conductivity_stream (ha z) (hd z)
    (hv.differentiableOn (by simp) |>.differentiableAt (Metric.isOpen_ball.mem_nhds hzV)) hsC

private theorem metric_beltrami_positive_norm_factor
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) (x : ℂ) (L : ℂ →L[ℝ] ℂ) (hL : L ≠ 0)
    (hBel : complexAntilinearPart L =
      beltramiCoefficient (g.inner x (1 : ℂ) (1 : ℂ))
        (g.inner x Complex.I Complex.I) (g.inner x (1 : ℂ) Complex.I) * complexLinearPart L) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ ξ : ℂ, Complex.normSq (L ξ) = lam * g.inner x ξ ξ := by
  have ha := g.pos x (1 : ℂ) (by change (1 : ℂ) ≠ 0; exact one_ne_zero)
  have hd : 0 < g.inner x (1 : ℂ) (1 : ℂ) * g.inner x Complex.I Complex.I -
      g.inner x (1 : ℂ) Complex.I ^ 2 := by
    apply gram_determinant_pos g x (1 : ℂ) Complex.I
    change LinearIndependent ℝ ![(1 : ℂ), Complex.I]
    simpa only [Complex.coe_basisOneI] using Complex.basisOneI.linearIndependent
  obtain ⟨lam, hlam, h1, hI, hc, _⟩ :=
    (beltrami_eq_iff_positive_conformal_gram ha hd L hL).mp hBel
  refine ⟨lam, hlam, ?_⟩
  intro ξ
  have hξ : ξ = ξ.re • (1 : ℂ) + ξ.im • Complex.I := by apply Complex.ext <;> simp
  have hLξ : L ξ = ξ.re • L 1 + ξ.im • L Complex.I := by
    conv_lhs => rw [hξ, map_add, map_smul, map_smul]
  have hgram : Complex.normSq (L ξ) =
      Complex.normSq (L 1) * ξ.re ^ 2 + 2 * (conj (L 1) * L Complex.I).re * ξ.re * ξ.im +
        Complex.normSq (L Complex.I) * ξ.im ^ 2 := by
    rw [hLξ]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  let G : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g.inner x
  have hg : G ξ ξ = G 1 1 * ξ.re ^ 2 +
      2 * G 1 Complex.I * ξ.re * ξ.im + G Complex.I Complex.I * ξ.im ^ 2 := by
    conv_lhs => rw [hξ]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    have hsym : G Complex.I 1 = G 1 Complex.I := g.symm x Complex.I (1 : ℂ)
    rw [hsym]
    ring
  have h1G : Complex.normSq (L 1) = lam * G 1 1 := h1
  have hIG : Complex.normSq (L Complex.I) = lam * G Complex.I Complex.I := hI
  have hcG : (conj (L 1) * L Complex.I).re = lam * G 1 Complex.I := hc
  change Complex.normSq (L ξ) = lam * G ξ ξ
  rw [hgram, h1G, hIG, hcG, hg]
  ring

private theorem inverse_metric_conformal_of_beltrami
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) (e : OpenPartialHomeomorph ℂ ℂ)
    (he : DifferentiableOn ℝ e e.source) (hei : DifferentiableOn ℝ e.symm e.target)
    (hBel : ∀ x ∈ e.source, complexAntilinearPart (fderiv ℝ e x) =
      beltramiCoefficient (g.inner x (1 : ℂ) (1 : ℂ)) (g.inner x Complex.I Complex.I)
        (g.inner x (1 : ℂ) Complex.I) * complexLinearPart (fderiv ℝ e x))
    (z : ℂ) (hz : z ∈ e.target) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ v w : ℂ,
      g.inner (e.symm z) (fderiv ℝ e.symm z v) (fderiv ℝ e.symm z w) = lam * inner ℝ v w := by
  have hx := e.map_target hz
  have hfd := he.differentiableAt (e.open_source.mem_nhds hx)
  have hid := hei.differentiableAt (e.open_target.mem_nhds hz)
  obtain ⟨lam, hlam, hnorm⟩ := metric_beltrami_positive_norm_factor g (e.symm z)
    (fderiv ℝ e (e.symm z)) (e.fderiv_ne_zero_of_differentiable_symm hz hfd hid) (hBel _ hx)
  let G : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g.inner (e.symm z)
  have hdiag (v : ℂ) : G (fderiv ℝ e.symm z v)
      (fderiv ℝ e.symm z v) = lam⁻¹ * inner ℝ v v := by
    have hLK := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (e.fderiv_comp_symm_eq_id hz hfd hid)
    have hh := hnorm (fderiv ℝ e.symm z v)
    change fderiv ℝ e (e.symm z) (fderiv ℝ e.symm z v) = v at hLK
    rw [hLK] at hh
    change Complex.normSq v = lam * G (fderiv ℝ e.symm z v) (fderiv ℝ e.symm z v) at hh
    rw [real_inner_self_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hh,
      ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
  refine ⟨lam⁻¹, inv_pos.mpr hlam, ?_⟩
  intro v w
  change G (fderiv ℝ e.symm z v) (fderiv ℝ e.symm z w) = _
  have hv := hdiag v
  have hw := hdiag w
  have hsum := hdiag (v + w)
  simp only [map_add, add_apply, _root_.inner_add_left, _root_.inner_add_right] at hsum
  have hsym : G (fderiv ℝ e.symm z w) (fderiv ℝ e.symm z v) =
      G (fderiv ℝ e.symm z v) (fderiv ℝ e.symm z w) := g.symm (e.symm z) _ _
  rw [hsym, real_inner_comm v w] at hsum
  nlinarith

/-- Buffered isothermal disk coordinates for the actual metric. The two
auxiliary maps retain precisely the buffered Riemann-map data needed for
smooth closed-disk boundary extension. -/
theorem exists_buffered_isothermal_disk_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) :
    ∃ e f ψ : OpenPartialHomeomorph ℂ ℂ,
      e.source = Metric.ball (0 : ℂ) 3 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      f.source = e '' Metric.ball (0 : ℂ) 1 ∧ f.target = Metric.ball (0 : ℂ) 1 ∧
      DifferentiableOn ℂ f f.source ∧
      ψ.source = Metric.ball (0 : ℂ) 1 ∧ ψ.target = Metric.ball (0 : ℂ) 1 ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      (∀ z, ψ z = f (e z)) ∧ (∀ z, ψ.symm z = e.symm (f.symm z)) ∧
      ∀ z ∈ ψ.target, ∃ lam : ℝ, 0 < lam ∧ ∀ v w : ℂ,
        g.inner (ψ.symm z) (fderiv ℝ ψ.symm z v) (fderiv ℝ ψ.symm z w) = lam * inner ℝ v w := by
  obtain ⟨W, hW, hinj, hdet, hBel⟩ := exists_univalent_metric_beltrami_disk_coordinate g
  obtain ⟨e, f, ψ, hes, _, heW, he, hei, hfs, hft, _, hf, _, _,
    hψs, hψt, _, hψ, hψi, hψeq, hψieq⟩ :=
    exists_normalized_smooth_disk_coordinate (by norm_num : (1 : ℝ) < 3) hW hinj
      (fun z hz => (hdet z hz).ne')
  have hψBel : ∀ z ∈ ψ.source, complexAntilinearPart (fderiv ℝ ψ z) =
      beltramiCoefficient (g.inner z (1 : ℂ) (1 : ℂ)) (g.inner z Complex.I Complex.I)
        (g.inner z (1 : ℂ) Complex.I) * complexLinearPart (fderiv ℝ ψ z) := by
    intro z hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := hψs ▸ hz
    have hz3 : z ∈ Metric.ball (0 : ℂ) 3 := Metric.ball_subset_ball (by norm_num) hz1
    have hWz : W z ∈ f.source := hfs ▸ mem_image_of_mem W hz1
    have hfun : (ψ : ℂ → ℂ) = fun z => f (W z) := funext hψeq
    rw [hfun]
    exact beltrami_fderiv_comp_holomorphic
      ((hW.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hz3))
      (hf.differentiableAt (f.open_source.mem_nhds hWz)) (hBel z hz3)
  refine ⟨e, f, ψ, hes, he, hei, ?_, hft, hf, hψs, hψt, hψ, hψi, ?_, hψieq, ?_⟩
  · rw [heW]
    exact hfs
  · intro z
    rw [heW]
    exact hψeq z
  · exact inverse_metric_conformal_of_beltrami g ψ (hψ.differentiableOn (by simp))
      (hψi.differentiableOn (by simp)) hψBel

end RicciFlow.VolumeDichotomy

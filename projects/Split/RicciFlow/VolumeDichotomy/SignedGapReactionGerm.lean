/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedLowerGapOffTieReaction
import RicciFlow.VolumeDichotomy.SignedLowerGapDerivative
import RicciFlow.VolumeDichotomy.SignedGapChain
import RicciFlow.VolumeDichotomy.SignedEigenReactionRows

/-! # The regularized lower-gap reaction on the entire simple-top patch -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual unregularized gap away from a lower tie, in the gauge of the tensor PDE. -/
theorem signed_unregularized_lower_gap_reaction
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (x : M) (b : Fin 3 → TangentSpace I x)
    (G : PotentialSynchronousFrameAt g f x b) (μ : Fin 3 → ℝ)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ)
    (h12 : μ 1 < μ 2) (h20 : μ 2 < μ 0)
    (hdom : horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain)
    {J d T : ℝ} (hμ : ∀ j, |μ j| ≤ J)
    (htrace : |metricScalarAt g x - 2 * (μ 0 + (μ 1 + μ 2))| ≤ T)
    (hproj : ∀ k : Fin 3, let (i,j) := horizontalHodgePair k
      |-(inducedTensorDriftLaplacian g f (potentialUnitNormal g f) (metricRm04 g)
        (signedDifferentiationFrame g hdim x)
        ![G.horizontal i,G.horizontal j,G.horizontal j,G.horizontal i] x) -
        (2*(μ k^2+μ i*μ j)-μ k)| ≤ d) :
    let A := horizontalHodgeSectionalMatrix g G.horizontal
    let c := fun y => regularizedLowerBlockGap 0 (A y)
    let K := ∑ i, ∑ j ∈ Finset.univ.erase (0:Fin 3),
      (mvfderiv I (fun y => A y j 0) x (signedDifferentiationFrame g hdim x i x))^2 / (μ 0-μ j)
    (1-metricScalarAt g x)*c x-signedScalarDriftAt g f c x ≤ -4*μ 0*c x+2*K+2*d+2*J*T := by
  exact horizontal_lower_gap_offTie_Q_bound g f hdim G.horizontal x μ hdiag h12 h20 hdom
      J d T hμ (by simpa only [Fin.sum_univ_three,add_assoc] using htrace) (by
        intro k
        have hv := horizontalHodge_potentialNormal_induced_drift_eq_scalar_drift
          g f hdim x b G μ hdiag k
        have hk := hproj k
        dsimp only at hv hk ⊢
        rw [hv] at hk
        exact hk)

/-- One estimate for the smooth invariant regularization, including every lower tie.
Both the diagonal reaction errors and the rotation sum use the given synchronous gauge. -/
theorem exists_regularized_lower_gap_reaction
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (x : M) (b : Fin 3 → TangentSpace I x)
    (G : PotentialSynchronousFrameAt g f x b) (μ : Fin 3 → ℝ)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ)
    (h12 : μ 1 ≤ μ 2) (h20 : μ 2 < μ 0)
    (hdom : horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain)
    {J d T : ℝ} (hμ : ∀ j, |μ j| ≤ J) (hS : 0 ≤ metricScalarAt g x)
    (htrace : |metricScalarAt g x - 2 * (μ 0 + (μ 1 + μ 2))| ≤ T)
    (hproj : ∀ k : Fin 3, let (i,j) := horizontalHodgePair k
      |-(inducedTensorDriftLaplacian g f (potentialUnitNormal g f) (metricRm04 g)
        (signedDifferentiationFrame g hdim x)
        ![G.horizontal i,G.horizontal j,G.horizontal j,G.horizontal i] x) -
        (2*(μ k^2+μ i*μ j)-μ k)| ≤ d) {ε : ℝ} (hε : 0 < ε) :
    let A := horizontalHodgeSectionalMatrix g G.horizontal
    let K := ∑ i, ∑ j ∈ Finset.univ.erase (0:Fin 3),
      (mvfderiv I (fun y => A y j 0) x (signedDifferentiationFrame g hdim x i x))^2 / (μ 0-μ j)
    ∃ v : C^∞⟮I, M; ℝ⟯, (v : M → ℝ) =ᶠ[𝓝 x] (fun y => regularizedLowerBlockGap ε (A y)) ∧
      calibrationOperator g f v x ≤ -4*μ 0*v x + 2*K + (2*d+2*J*T) + (1+4*J)*ε := by
  intro A K
  have hK : 0 ≤ K := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j hj
    have hj0 := Finset.ne_of_mem_erase hj
    have hgj : μ j < μ 0 := by
      fin_cases j
      · exact (hj0 rfl).elim
      · exact h12.trans_lt h20
      · exact h20
    exact div_nonneg (sq_nonneg _) (sub_pos.mpr hgj).le
  have hJ := (abs_nonneg _).trans (hμ 0)
  have hT := (abs_nonneg _).trans htrace
  have hd := (abs_nonneg _).trans (hproj 0)
  have herr : 0 ≤ 2*d+2*J*T := by positivity
  have hw := (le_abs_self _).trans (hμ 0)
  have hsym (y : M) : (A y)ᵀ = A y := by
    ext i j
    exact (pointwiseHorizontalHodgeMatrix_isHermitian g y (fun i => G.horizontal i y)).apply i j
  rcases lt_or_eq_of_le h12 with hlt | heq
  · let c := fun y => regularizedLowerBlockGap 0 (A y)
    obtain ⟨U,hU,hx,hs⟩ := horizontal_lower_gap_offTie_smooth_neighborhood g G.horizontal x μ
      hdiag hlt h20 hdom
    obtain ⟨u,hu,huc⟩ := exists_smooth_germ hU hx hs
    let C : C^∞⟮I, M; ℝ⟯ := ⟨u,hu⟩
    have heC : (C : M → ℝ) =ᶠ[𝓝 x] c := huc
    have hc0 : 0 ≤ C x := heC.eq_of_nhds ▸ Real.sqrt_nonneg _
    have hq := signed_unregularized_lower_gap_reaction g f hdim x b G μ hdiag hlt h20 hdom
      hμ htrace hproj
    have hqC : calibrationOperator g f C x ≤ -4*μ 0*C x + 2*K + (2*d+2*J*T) := by
      rw [calibrationOperator_eq_of_smooth_germ g f C (hs.contMDiffAt (hU.mem_nhds hx)) heC,
        heC.eq_of_nhds]
      exact hq.trans_eq (by ring)
    let v : C^∞⟮I, M; ℝ⟯ := ⟨fun y => Real.sqrt ((C y)^2+ε^2),
      (show ContDiff ℝ ∞ (fun t : ℝ => Real.sqrt (t^2+ε^2)) from
        ((contDiff_id.pow 2).add contDiff_const).sqrt
          (fun y => (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne')).contMDiff.comp
            C.contMDiff⟩
    have hv := calibrationOperator_regularized_gap_le g f C x hε hc0 hS hw hJ hK herr hqC
    refine ⟨v,?_,hv⟩
    filter_upwards [heC] with y hy
    change Real.sqrt ((C y)^2+ε^2) = Real.sqrt (lowerBlockSquaredGap (A y)+ε^2)
    rw [hy]
    simp [c,regularizedLowerBlockGap,Real.sq_sqrt (lowerBlockSquaredGap_nonneg (hsym y))]
  · let F := fun y => regularizedLowerBlockGap ε (A y)
    let _ : ChartedSpace (Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ) := chartedSpaceSelf _
    have hA : Continuous A := continuous_iff_continuousAt.mpr fun y =>
      (horizontalHodgeSectionalMatrix_contMDiffAt g G.horizontal y).continuousAt
    have hU : IsOpen (A ⁻¹' simpleTopProjectionDomain) := isOpen_interior.preimage hA
    have hs : ContMDiffOn I 𝓘(ℝ) ∞ F (A ⁻¹' simpleTopProjectionDomain) := fun y hy =>
      (horizontal_regularized_lower_gap_contMDiffAt g G.horizontal y hε hy).contMDiffWithinAt
    obtain ⟨v,hv,hve⟩ := exists_smooth_germ hU hdom hs
    let V : C^∞⟮I, M; ℝ⟯ := ⟨v,hv⟩
    have heV : (V : M → ℝ) =ᶠ[𝓝 x] F := hve
    have hμeq : μ = ![μ 0,μ 2,μ 2] := by funext i; fin_cases i <;> first | rfl | exact heq
    have h := horizontal_regularized_lower_gap_Q_bound_at_lower_tie g f G.horizontal x hε
      (hdiag.trans (congrArg Matrix.diagonal hμeq)) h20 hw hS hdom
    change (1-metricScalarAt g x)*F x - (laplacian (LeviCivita g) g F x -
      g.inner x (gradientFun g f x) (gradientFun g F x)) ≤ -4*μ 0*F x+(1+4*J)*ε at h
    rw [g.symm x, inner_gradientFun] at h
    refine ⟨V,heV,?_⟩
    rw [calibrationOperator_eq_of_smooth_germ g f V (hs.contMDiffAt (hU.mem_nhds hdom)) heV,
      heV.eq_of_nhds]
    change (1-metricScalarAt g x)*F x-signedScalarDriftAt g f F x ≤ -4*μ 0*F x+(1+4*J)*ε at h
    linarith only [h,hK,herr]

end RicciFlow.VolumeDichotomy

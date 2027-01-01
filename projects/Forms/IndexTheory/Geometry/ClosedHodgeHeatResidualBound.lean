import IndexTheory.Geometry.ClosedHodgeHeatCutoffBlocks
import IndexTheory.Analysis.WhitneyBlockNorm
import IndexTheory.Analysis.HodgeHeatCutoffOperatorBound
import IndexTheory.Analysis.ZeroFormHeatCutoffOperatorBound

/-! # Uniform decay of the actual full interior heat residual -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace IndexTheory.A4Geom
open Analysis

private theorem norm_conjugate_le {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : F →L[ℝ] G) (K : E →L[ℝ] F) (R : H →L[ℝ] E) {CL CK CR : ℝ}
    (hL : ‖L‖ ≤ CL) (hK : ‖K‖ ≤ CK) (hR : ‖R‖ ≤ CR) :
    ‖L.comp (K.comp R)‖ ≤ CL * CK * CR := by
  calc
    _ ≤ ‖L‖ * (‖K‖ * ‖R‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ CL * (CK * CR) := mul_le_mul hL
      (mul_le_mul hK hR (norm_nonneg _) ((norm_nonneg _).trans hK))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans hL)
    _ = _ := by ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  [T2Space (TangentBundle (𝓡 4) M)]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold (𝓡 4) M] [CompleteSpace M]
private abbrev fullCutoffTangentContinuity :=
  IsContinuousRiemannianBundle Euclidean4 (fun x : M => TangentSpace (𝓡 4) x)
variable [fullCutoffTangentContinuity (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)

/-- Both the actual full cutoff heat residual and its squared-Dirac derivative
have uniform polynomial decay whenever sources avoid the closed transition set. -/
theorem exists_closedHodgeHeatCutoffResidualKernel_bound (hEnorm : IsMetricNorm g)
    (χ : C^∞⟮(𝓡 4), M; ℝ⟯) {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hχ : ∀ x ∉ A, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, χ y = c) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : M, ∀ y ∈ B,
      ‖closedHodgeHeatCutoffResidualKernel W g o χ χ.contMDiff t x y‖ ≤ C * t ^ p ∧
      ‖closedHodgeHeatCutoffResidualLaplacianKernel W g o χ χ.contMDiff t x y‖ ≤ C * t ^ p := by
  obtain ⟨C₀,hC₀,hb₀⟩ := exists_zeroFormHeat_cutoff_residual_operator_bound g hEnorm o W χ hA hB hAB hχ p
  obtain ⟨C₁,hC₁,hb₁⟩ := exists_oneFormHeat_cutoff_residual_operator_bound g hEnorm o W χ hA hB hAB hχ p
  obtain ⟨C₂,hC₂,hb₂⟩ := exists_twoFormHeat_cutoff_residual_operator_bound g hEnorm o W χ hA hB hAB hχ p
  obtain ⟨L₁,hL₁⟩ := IsCompact.exists_bound_of_continuousOn
    (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 3]→L[ℝ] ℝ)) isCompact_univ
    (W.continuous_opCoord (metricHodgeStarOneForm g o).toLinearMap).continuousOn
  obtain ⟨R₁,hR₁⟩ := IsCompact.exists_bound_of_continuousOn
    (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ)) isCompact_univ
    (W.continuous_opCoord (metricHodgeStarOneForm g o).symm.toLinearMap).continuousOn
  obtain ⟨L₀,hL₀⟩ := IsCompact.exists_bound_of_continuousOn
    (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 4]→L[ℝ] ℝ)) isCompact_univ
    (W.continuous_opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap).continuousOn
  obtain ⟨R₀,hR₀⟩ := IsCompact.exists_bound_of_continuousOn
    (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ)) isCompact_univ
    (W.continuous_opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap).continuousOn
  let S₁ := max L₁ 0 * max R₁ 0
  let S₀ := max L₀ 0 * max R₀ 0
  have hS₁ : 0 ≤ S₁ := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hS₀ : 0 ≤ S₀ := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  refine ⟨C₀+C₁+C₂+S₁*C₁+S₀*C₀, by positivity, fun t ht ht1 x y hy => ?_⟩
  constructor
  · have h0 := (hb₀ t ht ht1 x y hy).1
    have h1 := (hb₁ t ht ht1 x y hy).1
    have h2 := (hb₂ t ht ht1 x y hy).1
    have h3 : ‖(W.opCoord (metricHodgeStarOneForm g o).toLinearMap x).comp
        ((oneFormHeatCutoffResidualKernel g o W χ t x y).comp
          (W.opCoord (metricHodgeStarOneForm g o).symm.toLinearMap y))‖ ≤ S₁*C₁*t^p := by
      calc
        _ ≤ max L₁ 0 * (C₁*t^p) * max R₁ 0 := norm_conjugate_le _ _ _
          ((hL₁ x (mem_univ x)).trans (le_max_left _ _)) h1
          ((hR₁ y (mem_univ y)).trans (le_max_left _ _))
        _ = _ := by dsimp [S₁]; ring
    have h4 : ‖(W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x).comp
        ((zeroFormHeatCutoffResidualKernel g W χ t x y).comp
          (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y))‖ ≤ S₀*C₀*t^p := by
      calc
        _ ≤ max L₀ 0 * (C₀*t^p) * max R₀ 0 := norm_conjugate_le _ _ _
          ((hL₀ x (mem_univ x)).trans (le_max_left _ _)) h0
          ((hR₀ y (mem_univ y)).trans (le_max_left _ _))
        _ = _ := by dsimp [S₀]; ring
    rw [closedHodgeHeatCutoffResidualKernel_eq_block W g o χ ht]
    refine (Whitney.FormFibre4.norm_blockDiag_le _ _ _ _ _).trans ?_
    calc
      _ ≤ C₀*t^p+C₁*t^p+C₂*t^p+S₁*C₁*t^p+S₀*C₀*t^p :=
        add_le_add (add_le_add (add_le_add (add_le_add h0 h1) h2) h3) h4
      _ = _ := by ring
  · have h0 := (hb₀ t ht ht1 x y hy).2
    have h1 := (hb₁ t ht ht1 x y hy).2
    have h2 := (hb₂ t ht ht1 x y hy).2
    have h3 : ‖(W.opCoord (metricHodgeStarOneForm g o).toLinearMap x).comp
        ((oneFormHeatCutoffResidualLaplacianKernel g o W χ t x y).comp
          (W.opCoord (metricHodgeStarOneForm g o).symm.toLinearMap y))‖ ≤ S₁*C₁*t^p := by
      calc
        _ ≤ max L₁ 0 * (C₁*t^p) * max R₁ 0 := norm_conjugate_le _ _ _
          ((hL₁ x (mem_univ x)).trans (le_max_left _ _)) h1
          ((hR₁ y (mem_univ y)).trans (le_max_left _ _))
        _ = _ := by dsimp [S₁]; ring
    have h4 : ‖(W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x).comp
        ((zeroFormHeatCutoffResidualLaplacianKernel g W χ t x y).comp
          (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y))‖ ≤ S₀*C₀*t^p := by
      calc
        _ ≤ max L₀ 0 * (C₀*t^p) * max R₀ 0 := norm_conjugate_le _ _ _
          ((hL₀ x (mem_univ x)).trans (le_max_left _ _)) h0
          ((hR₀ y (mem_univ y)).trans (le_max_left _ _))
        _ = _ := by dsimp [S₀]; ring
    rw [closedHodgeHeatCutoffResidualLaplacianKernel_eq_block W g o χ ht]
    refine (Whitney.FormFibre4.norm_blockDiag_le _ _ _ _ _).trans ?_
    calc
      _ ≤ C₀*t^p+C₁*t^p+C₂*t^p+S₁*C₁*t^p+S₀*C₀*t^p :=
        add_le_add (add_le_add (add_le_add (add_le_add h0 h1) h2) h3) h4
      _ = _ := by ring

end IndexTheory.A4Geom

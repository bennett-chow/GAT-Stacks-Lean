import IndexTheory.Connection.ConnectionLaplacianParameter

/-! # Joint regularity of iterated connection operators with potential -/
noncomputable section
open Bundle CovariantDerivative Filter Set
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]

/-- Each finite iterate of the actual connection Laplacian minus a smooth
potential preserves joint smoothness on an open parameter-and-point domain. -/
theorem contMDiffOn_iterate_rawBundleConnLap_sub_partial
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : ContMDiffCovariantDerivative cov ∞) (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set (P × M)} (hU : IsOpen U) {σ : P → ∀ x, V x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace F V)) U) (j : ℕ) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, ((fun τ x => rawBundleConnLap g cov τ x - K x (τ x))^[j])
        (σ z.1) z.2⟩ : TotalSpace F V)) U := by
  induction j with
  | zero => exact hσ
  | succ j ih =>
    have hl := contMDiffOn_rawBundleConnLap_partial (IP := IP) g cov hcov
      (σ := fun p => ((fun τ x => rawBundleConnLap g cov τ x - K x (τ x))^[j]) (σ p)) hU ih
    have hp := (hK.comp contMDiff_snd).contMDiffOn.clm_bundle_apply ih
    have hn := (contMDiffOn_const (c := (-1 : ℝ))).smul_bundle hp
    simpa only [Function.iterate_succ_apply', neg_one_smul, sub_eq_add_neg] using
      hl.add_bundle hn

end DifferentialGeometry.Geometry.Connection

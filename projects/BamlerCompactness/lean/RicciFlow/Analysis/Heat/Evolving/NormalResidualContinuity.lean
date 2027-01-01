/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualJoint
import RicciFlow.Analysis.Heat.Evolving.NormalOperatorContinuity

/-!
# Strong continuity of the actual residual action through the diagonal

For positive truncation order the genuine residual action extends by zero
at the diagonal. Continuously observed finite-smooth input families retain
joint continuity, with exactly the observed spatial order.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- Actual residual observations on the strict triangle, zero elsewhere. -/
def NormalParametrixAtlas.residualChartJet
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (φ : M → ℝ) (hφ : Continuous φ) :
    (ℝ × ℝ) → FiniteChartJetSpace d.cores m :=
  finiteChartJetFamily d.cores m
    {p : ℝ × ℝ | p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 < p.2}
    (fun p => normalResidualOperator g Q d.coefficients d.domain d.radius N p.1 p.2 φ)
    (fun _ hp => contMDiff_parameter_slice (V := ℝ × ℝ) (m := m)
      (f := fun p => normalResidualOperator g Q d.coefficients d.domain d.radius N p.1 p.2 φ)
      ((d.contMDiffOn_residualOperator_joint b g hJ₀ hg Q hQ hJ hJJ₀ N φ hφ).of_le
        (by simp)) hp)

/-- At positive gap this is exactly the original residual action observation. -/
theorem NormalParametrixAtlas.residualChartJet_eq
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (φ : M → ℝ) (hφ : Continuous φ)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s < t)
    (hE : ContMDiff I 𝓘(ℝ, ℝ) m
      (normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ)) :
    d.residualChartJet b g hJ₀ hg Q hQ hJ hJJ₀ N m φ hφ (s, t) =
      finiteChartJetObservation d.cores m _ hE := by
  simp only [residualChartJet, finiteChartJetFamily,
    dite_eq_left (show (s, t) ∈ {p : ℝ × ℝ | p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 < p.2} from
      ⟨hs, ht, hst⟩)]

/-- The extended residual action vanishes exactly on the time diagonal. -/
theorem NormalParametrixAtlas.residualChartJet_diag
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (φ : M → ℝ) (hφ : Continuous φ) (s : ℝ) :
    d.residualChartJet b g hJ₀ hg Q hQ hJ hJJ₀ N m φ hφ (s, s) = 0 := by
  simp only [residualChartJet, finiteChartJetFamily, mem_ofPred_eq, lt_self_iff_false, and_false,
    dite_false]

/-- Actual residual observations are jointly continuous on the strict triangle. -/
theorem NormalParametrixAtlas.continuousOn_residualChartJet_pos
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (φ : M → ℝ) (hφ : Continuous φ) :
    ContinuousOn (d.residualChartJet b g hJ₀ hg Q hQ hJ hJJ₀ N m φ hφ)
      {p : ℝ × ℝ | p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 < p.2} := by
  apply continuousOn_finiteChartJetFamily_of_contMDiff
  exact (d.contMDiffOn_residualOperator_joint b g hJ₀ hg Q hQ hJ hJJ₀ N φ hφ).of_le
    (by simp)

/-- For N at least one the actual residual action extends continuously by zero
on the entire closed compact time triangle. The input requires only Cm. -/
theorem NormalParametrixAtlas.continuousOn_residualChartJet
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (hN : 1 ≤ N)
    {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) :
    ContinuousOn (d.residualChartJet b g hJ₀ hg Q hQ hJ hJJ₀ N m φ hφ.continuous)
      {p : ℝ × ℝ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≤ p.2} := by
  apply continuousOn_timeTriangle_of_uniform_diagonal_limit hJ hKJ
    (d.residualChartJet b g hJ₀ hg Q hQ hJ hJJ₀ N m φ hφ.continuous) 0
  · exact d.continuousOn_residualChartJet_pos b g hJ₀ hg Q hQ hJ hJJ₀ N m φ hφ.continuous
  · intro s _
    exact d.residualChartJet_diag b g hJ₀ hg Q hQ hJ hJJ₀ N m φ hφ.continuous s
  · obtain ⟨A, B, _, _, hb⟩ := d.global_bounds b g hJ₀ hg Q hQ hJ hJJ₀ N m
      (hK.prod hK) (prod_mono hKJ hKJ)
    intro ε hε
    have hc : ContinuousAt (fun h : ℝ =>
        B * ‖finiteChartJetObservation d.cores m φ hφ‖ * h ^ N) 0 := by fun_prop
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc ε hε
    refine ⟨δ, hδ, ?_⟩
    intro s hs t ht hpos hsmall
    obtain ⟨_, hU, hE, _, hn⟩ := hb φ hφ (s, t) ⟨hs, ht⟩ (by linarith)
    rw [sub_zero, d.residualChartJet_eq b g hJ₀ hg Q hQ hJ hJJ₀ N m φ hφ.continuous
      (hKJ hs) (hKJ ht) (by linarith) hE]
    apply hn.trans_lt
    have hx := hd (show dist (t - s) 0 < δ by simpa [Real.dist_eq, abs_of_pos hpos])
    have hN0 : N ≠ 0 := by omega
    simp only [zero_pow hN0, mul_zero, Real.dist_eq, sub_zero] at hx
    exact (le_abs_self (B * ‖finiteChartJetObservation d.cores m φ hφ‖ * (t - s) ^ N)).trans_lt hx

end HeatParametrix

import Continuation.SignatureJointGeometry.RadialDomain
import Continuation.DiracChartTransport.ChartFundamental

/-! Parallel transport along the original jointly varying radial family. -/
noncomputable section
open Bundle Manifold Set Function DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- For any smooth bundle connection, the original exponential paths admit a fundamental
family smooth jointly in center coordinates, velocity and time, with smooth inverse and actual
parallel lifted fields. The parameter neighborhood is produced from the metric and charts. -/
theorem exists_expMap_radial_parallel_fundamental
    (cov : CovariantDerivative I F V) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e]
    (f : Trivialization F (π F V)) [MemTrivializationAtlas f]
    {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    let κ := extChartAt I c
    let γ : (E × E) → ℝ → M := fun p t =>
      expMap g (κ.symm p.1) (e.symmL ℝ (κ.symm p.1) (t • p.2))
    ∃ Ω : Set (E × E), IsOpen Ω ∧ (κ c, 0) ∈ Ω ∧
      (∀ p ∈ Ω, p.1 ∈ κ.target ∧ κ.symm p.1 ∈ e.baseSet) ∧
      (∀ p, γ p 0 = κ.symm p.1) ∧
      ContMDiffOn 𝓘(ℝ, (E × E) × ℝ) I ∞ (uncurry γ) (Ω ×ˢ Ioo (-1 : ℝ) 2) ∧
      (∀ p ∈ Ω, ∀ t ∈ Icc (-1 : ℝ) 2,
        γ p t ∈ f.baseSet ∧ e.symmL ℝ (κ.symm p.1) (t • p.2) ∈ expDomain g (κ.symm p.1)) ∧
      ∃ Φ : (E × E) → ℝ → F →L[ℝ] F,
        ContDiffOn ℝ ∞ (uncurry Φ) (Ω ×ˢ Ioo (-1 : ℝ) 2) ∧
        (∀ p ∈ Ω, Φ p 0 = ContinuousLinearMap.id ℝ F) ∧
        (∀ p ∈ Ω, ∀ t ∈ Ioo (-1 : ℝ) 2, (Φ p t).IsInvertible) ∧
        ContDiffOn ℝ ∞ (fun q : (E × E) × ℝ => (Φ q.1 q.2).inverse)
          (Ω ×ˢ Ioo (-1 : ℝ) 2) ∧
        ContMDiffOn 𝓘(ℝ, ((E × E) × ℝ) × F) (I.prod 𝓘(ℝ, F)) ∞
          (fun q => (⟨γ q.1.1 q.1.2, f.symmL ℝ (γ q.1.1 q.1.2)
            (Φ q.1.1 q.1.2 q.2)⟩ : TotalSpace F V))
          ((Ω ×ˢ Ioo (-1 : ℝ) 2) ×ˢ univ) ∧
        ∀ p ∈ Ω, ∀ v : F, ∀ t ∈ Ioo (-1 : ℝ) 2,
          cov.derivAlongWithin (γ p)
            (fun s => f.symmL ℝ (γ p s) (Φ p s v)) (Ioo (-1 : ℝ) 2) t = 0 := by
  dsimp only
  obtain ⟨Ω, hΩ, hcΩ, hbase, hzero, hγ, hcover⟩ :=
    exists_expMap_radial_chart_domain g e hc f.open_baseSet hcf
  obtain ⟨Φ, hΦ, hinit, hinv, hinvs, hlift, hpar⟩ :=
    cov.exists_contDiffOn_chart_parallel_fundamental hcov f hΩ
      (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2) hγ
      (fun q hq => (hcover q.1 hq.1 q.2 (Ioo_subset_Icc_self hq.2)).1)
  exact ⟨Ω, hΩ, hcΩ, hbase, hzero, hγ, hcover, Φ, hΦ, hinit, hinv, hinvs, hlift, hpar⟩

end CovariantDerivative

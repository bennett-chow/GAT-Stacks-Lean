/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicCorrectedKernelFull
import RicciFlow.Analysis.Heat.Evolving.IntrinsicVolterraSeries
import RicciFlow.Analysis.Heat.Evolving.IntrinsicVolterraDuhamel
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelUniformDiagonal

/-! # The full original Volterra construction, signed Duhamel law and canonicity -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic
open RicciFlow.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- The actual original corrected formula solves the differential equation
at each strict interior time pair, with the original potential sign. -/
theorem intrinsicCorrectedKernel_heatEquation
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J)
    {N : ℕ} (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htz : t < z) (y x : M) :
    coefficientHeatOperator g Q
      (intrinsicCorrectedKernel q₀ g Q d.coefficients d.domain d.radius N a z s) (t, y, x) = 0 := by
  have hcore := intrinsicCorrectedKernel_classical_core e b q₀ g hJ₀ hJ hg Q hQ d hN hKJ hJJ₀
  have hd := hcore.forward s t has hst htz.le x y
  have he := (hd.hasDerivAt (Icc_mem_nhds hst htz)).deriv
  dsimp only [coefficientHeatOperator]
  rw [he]
  dsimp only [laplacianSubPotential]
  ring

variable [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]

/-- The full original Volterra construction for every sufficiently high N.
The same actual residual, alternating series, finite normal formula and original
changing-volume convolution give the PDE, signed Duhamel identity, both uniform
delta laws, full joint kernel regularity and uniqueness among all classical cores. -/
theorem intrinsicVolterra_construction
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J)
    {N : ℕ} (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    (haz : a < z) :
    let R := intrinsicNormalResidual g Q d.coefficients d.domain d.radius N
    let F := intrinsicNormalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
    let K := fun x t y s => intrinsicCorrectedKernel q₀ g Q
      d.coefficients d.domain d.radius N a z s (t, y, x)
    (∀ p q : ℝ × M, p.1 ∈ Icc a z → q.1 ∈ Icc a z →
      Summable (fun n : ℕ => ‖leftKernelIterate (riemannianSpacetimeMeasure q₀ g a z)
        R n p q‖)) ∧
    TendstoUniformlyOn (fun k => fun w : (ℝ × M) × (ℝ × M) =>
      ∑ n ∈ Finset.range k, (-1 : ℝ) ^ (n + 1) *
        leftKernelIterate (riemannianSpacetimeMeasure q₀ g a z) R n w.1 w.2)
      (Function.uncurry F) atTop ((Icc a z ×ˢ univ) ×ˢ (Icc a z ×ˢ univ)) ∧
    (∀ s r t, a ≤ s → s ≤ r → r < t → t ≤ z → ∀ y x,
      Integrable (fun v => intrinsicNormalParametrix g d.coefficients d.domain d.radius N
        r (t, v, x) * F (r, v) (s, y))
        (riemannianVolumeMeasure (I := I) (M := M) (g r))) ∧
    (∀ s t, a ≤ s → s < t → t ≤ z → ∀ y x,
      IntervalIntegrable (fun r => intrinsicNormalOperator g d.coefficients d.domain d.radius N
        r t (fun v => F (r, v) (s, y)) x) volume s t) ∧
    (∀ s t, a ≤ s → s < t → t < z → ∀ y x,
      coefficientHeatOperator g Q
        (fun p => intrinsicHeatPotential g d.coefficients d.domain d.radius N s p.1
          (fun r v => F (r, v) (s, p.2.1)) p.2.2) (t, y, x) =
        F (t, x) (s, y) + intrinsicResidualPotential g Q d.coefficients d.domain d.radius N
          s t (fun r v => F (r, v) (s, y)) x) ∧
    (∀ s t, a ≤ s → s < t → t < z → ∀ y x,
      coefficientHeatOperator g Q
        (intrinsicCorrectedKernel q₀ g Q d.coefficients d.domain d.radius N a z s)
        (t, y, x) = 0) ∧
    IsEvolvingPotentialKernel g Q a z K ∧
    (∀ φ : M → ℝ, Continuous φ → ∀ ε > 0, ∃ δ > 0,
      ∀ s t, a ≤ s → s < t → t ≤ z → t - s < δ →
        (∀ x, dist (∫ y, K x t y s * φ y
          ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) (φ x) < ε) ∧
        (∀ y, dist (∫ x, K x t y s * φ x
          ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) (φ y) < ε)) ∧
    ∀ L : KernelFunction M, IsClassicalPotentialKernelCore g Q a z L →
      EqOn (kernelUncurry L) (kernelUncurry K) (kernelDomain M a z) := by
  have hN₀ : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by linarith
  have hfull := intrinsicCorrectedKernel_isEvolvingPotentialKernel e b q₀ g hJ₀ hJ hg Q hQ d
    hN hKJ hJJ₀ haz
  have hlocal : MetricFamilyLocallySmoothOn g a z := by
    intro p hp
    exact ⟨J₀ ×ˢ univ, (hJ₀.prod isOpen_univ).mem_nhds ⟨hJJ₀ (hKJ hp.1), hp.2⟩,
      fun q => (g q.1).inner q.2, hg, fun _ _ _ => rfl⟩
  have hQlocal : PotentialLocallySmoothOn (I := I) Q a z := by
    intro p hp
    exact ⟨J₀ ×ˢ univ, (hJ₀.prod isOpen_univ).mem_nhds ⟨hJJ₀ (hKJ hp.1), hp.2⟩,
      Function.uncurry Q, hQ, fun _ _ _ => rfl⟩
  refine ⟨intrinsicResidualIterate_summable_norm e b q₀ g hJ₀ hJ hg Q hQ d hN₀ hKJ hJJ₀,
    intrinsicResidualResolvent_uniform_convergence e b q₀ g hJ₀ hJ hg Q hQ d hN₀ hKJ hJJ₀,
    ?_, ?_, ?_, ?_, hfull, ?_, fun _ hL => hfull.toIsClassicalPotentialKernelCore.unique hL⟩
  · intro s r t has hsr hrt htz y x
    exact intrinsicCorrectionPotential_spatial_integrable e b q₀ g hJ₀ hJ hg Q hQ d hN hKJ hJJ₀
      ⟨has, hsr.trans (hrt.le.trans htz)⟩ hsr hrt htz y x
  · intro s t has hst htz y x
    exact (intrinsicCorrectionPotential_classical_duhamel e b q₀ g hJ₀ hJ hg Q hQ d hN hKJ hJJ₀
      ⟨has, hst.le.trans htz⟩ (hst.trans_le htz) y).2.1 t ⟨hst.le, htz⟩ x
  · intro s t has hst htz y x
    exact intrinsicCorrectionPotential_signed_duhamel e b q₀ g hJ₀ hJ hg Q hQ d hN hKJ hJJ₀
      ⟨has, hst.le.trans htz.le⟩ hst htz y x
  · intro s t has hst htz y x
    exact intrinsicCorrectedKernel_heatEquation e b q₀ g hJ₀ hJ hg Q hQ d hN hKJ hJJ₀
      has hst htz y x
  · intro φ hφ
    exact hfull.uniform_diagonal haz hlocal hQlocal φ hφ

end HeatParametrix

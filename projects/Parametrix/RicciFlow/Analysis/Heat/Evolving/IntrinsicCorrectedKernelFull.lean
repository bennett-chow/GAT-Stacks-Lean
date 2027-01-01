/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicCorrectedKernel
import RicciFlow.Analysis.Heat.Evolving.NormalPotentialKernelCore
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelDensityCongr
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelFull

/-! # The original signed Volterra formula is the full evolving potential kernel -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic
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

/-- The actual original finite parametrix plus its actual signed residual
convolution satisfies every classical potential-kernel field on the closed slab. -/
theorem intrinsicCorrectedKernel_classical_core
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
    : IsClassicalPotentialKernelCore g Q a z
      (fun x t y s => intrinsicCorrectedKernel q₀ g Q
        d.coefficients d.domain d.radius N a z s (t, y, x)) := by
  let G := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, I.transContinuousLinearEquiv e⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (x : M) : Φ x = x := rfl
  have hQG := (contMDiffOn_iff_of_identity_diffeomorph (timeModelDiffeomorph Φ)
    (identity_diffeomorph_time_product Φ hΦ) le_rfl).mp hQ
  have hNF : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ F : ℝ) / 2 := by
    simpa only [← e.toLinearEquiv.finrank_eq] using hN
  have hcore := d.kernelFunction_potential_core b (modelChangeMetric e q₀) G hJ₀ hJ
    (modelChangeMetric_contMDiffOn e g J₀ hg) Q hQG hNF hKJ hJJ₀
  have hback := hcore.identity_model_pullback Φ hΦ
  have hmetric : (fun t => Diffeomorph.pullbackMetricCross (G t) Φ) = g := by
    funext t
    exact modelChangeMetric_pullback e (g t)
  rw [hmetric] at hback
  apply hback.congr_density
  intro p hp
  exact (correctedKernel_modelChange e b q₀ g hJ₀ hJ hg Q d N hKJ hJJ₀
    ⟨hp.1, hp.2.1.le.trans hp.2.2⟩ ⟨hp.1.trans hp.2.1.le, hp.2.2⟩ hp.2.1.le
    p.2.2 p.1.2).symm

variable [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]

/-- The same original signed formula is a full evolving potential kernel:
its actual PDE, both delta limits, joint smoothness and strict positivity are
all fields of this one density, in the original arbitrary normed model. -/
theorem intrinsicCorrectedKernel_isEvolvingPotentialKernel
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
    (haz : a < z) : IsEvolvingPotentialKernel g Q a z
      (fun x t y s => intrinsicCorrectedKernel q₀ g Q
        d.coefficients d.domain d.radius N a z s (t, y, x)) := by
  have hlocal : MetricFamilyLocallySmoothOn g a z := by
    intro p hp
    exact ⟨J₀ ×ˢ univ, (hJ₀.prod isOpen_univ).mem_nhds ⟨hJJ₀ (hKJ hp.1), hp.2⟩,
      fun q => (g q.1).inner q.2, hg, fun _ _ _ => rfl⟩
  have hQlocal : PotentialLocallySmoothOn (I := I) Q a z := by
    intro p hp
    exact ⟨J₀ ×ˢ univ, (hJ₀.prod isOpen_univ).mem_nhds ⟨hJJ₀ (hKJ hp.1), hp.2⟩,
      Function.uncurry Q, hQ, fun _ _ _ => rfl⟩
  have hcore := intrinsicCorrectedKernel_classical_core e b q₀ g hJ₀ hJ hg Q hQ d hN hKJ hJJ₀
  exact hcore.isEvolvingPotentialKernel haz hlocal hQlocal

end HeatParametrix

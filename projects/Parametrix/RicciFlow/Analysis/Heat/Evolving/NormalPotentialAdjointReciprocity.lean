/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalPotentialAdjointDuality
import RicciFlow.Analysis.Heat.Evolving.NormalKernelPoleContinuity
import RicciFlow.Analysis.Heat.Evolving.NormalKernelRepresentation
import RicciFlow.Analysis.IntegralKernel.ContinuousDuality

/-!
# Reciprocity of the actual constructed heat and reverse-adjoint kernels

Actual solution duality, genuine compact Fubini, and continuous pairing
separation identify the two original corrected kernel densities pointwise.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- The original general-potential corrected kernel is pointwise the
transpose of the actual reverse-time potential kernel. This is a density
identity with the original Riemannian slice measures, not a formal transpose. -/
theorem NormalParametrixAtlas.correctedKernel_potential_adjoint_reciprocity
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J)
    (dR : NormalParametrixAtlas b (fun r => g (-r))
      (fun r x => Q (-r) x - (1 / 2) * traceTimeDerivMetric I g (-r) x)
      (Neg.neg ⁻¹' J₀) (Neg.neg ⁻¹' J)) {N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (hst : s < t)
    (y x : M) :
    d.correctedKernel b q₀ g Q N a z s (t, y, x) =
      dR.correctedKernel b q₀ (fun r => g (-r))
        (fun r v => Q (-r) v - (1 / 2) * traceTimeDerivMetric I g (-r) v)
        N (-z) (-a) (-t) (-s, x, y) := by
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  let gR := fun r => g (-r)
  let QR := fun r x => Q (-r) x - (1 / 2) * traceTimeDerivMetric I g (-r) x
  have hgR := contMDiffOn_reverse_metric g hg
  have hQR := contMDiffOn_reverse_potential_adjoint q₀ g hJ₀ hg Q hQ
  have hJ₀R : IsOpen (Neg.neg ⁻¹' J₀) := hJ₀.preimage continuous_neg
  have hJR : IsOpen (Neg.neg ⁻¹' J) := hJ.preimage continuous_neg
  have hKR : Icc (-z) (-a) ⊆ Neg.neg ⁻¹' J := by
    intro r hr
    exact hKJ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hJJR : Neg.neg ⁻¹' J ⊆ Neg.neg ⁻¹' J₀ := fun _ hr => hJJ₀ hr
  have htR : -t ∈ Icc (-z) (-a) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsR : -s ∈ Icc (-z) (-a) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have htsR : -t < -s := by linarith
  have hN₀ : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by linarith
  let μ := riemannianVolumeMeasure (I := I) (M := M) (g s)
  let ν := riemannianVolumeMeasure (I := I) (M := M) (g t)
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g s)
  let : ν.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g t)
  let K : M × M → ℝ := fun p => d.correctedKernel b q₀ g Q N a z s (t, p.1, p.2)
  let L : M × M → ℝ := fun p => dR.correctedKernel b q₀ gR QR N (-z) (-a) (-t) (-s, p.1, p.2)
  have hK : Continuous K := d.correctedKernel_continuous_poles b q₀ g hJ₀ hJ hg
    Q hQ hN₀ hKJ hJJ₀ hs ht hst
  have hL : Continuous L := dR.correctedKernel_continuous_poles b q₀ gR hJ₀R hJR hgR
    QR hQR hN₀ hKR hJJR htR hsR htsR
  apply kernel_eq_of_continuous_dual_actions μ ν K L hK hL ?_ y x
  intro φ ψ hφ hψ
  calc
    _ = ∫ v, d.continuousDataSolution b q₀ g Q N a z s t φ v * ψ v ∂ν := by
      apply integral_congr_ae
      filter_upwards with v
      rw [(d.correctedKernel_represents_solution b q₀ g hJ₀ hJ hg Q
        hQ hN₀ hKJ hJJ₀ hs ht hst φ hφ v).2]
    _ = ∫ v, φ v * dR.continuousDataSolution b q₀ gR QR N (-z) (-a) (-t) (-s) ψ v ∂μ :=
      d.continuousDataSolution_potential_adjoint_duality b q₀ g hJ₀ hJ hg Q hQ dR hN
        hKJ hJJ₀ hs ht hst φ ψ hφ hψ
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with v
      rw [(dR.correctedKernel_represents_solution b q₀ gR hJ₀R hJR hgR QR hQR hN₀
        hKR hJJR htR hsR htsR ψ hψ v).2]
      simp only [gR, neg_neg]
      rfl

end HeatParametrix

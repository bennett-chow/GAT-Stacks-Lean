/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalAdjointReciprocity
import RicciFlow.Analysis.Heat.Evolving.VolumeRateWithinSmooth
import RicciFlow.Analysis.Heat.Evolving.NormalSolutionJointSmooth
import RicciFlow.Analysis.Heat.Evolving.NormalKernelInitialTrace
import RicciFlow.Analysis.Heat.Evolving.NormalKernelFunction
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts

/-!
# The actual adjoint terminal-data problem

Reciprocity with the constructed reverse potential kernel supplies smoothness
in the earlier spatial variable and the genuine earlier-time derivative,
including the earliest endpoint of the original closed slab.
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

/-- The exact original adjoint terminal-data law for the actual corrected
kernel follows from its genuine reverse-potential continuous-data solution. -/
theorem NormalParametrixAtlas.kernelFunction_adjoint_terminal_data
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J)
    (dR : NormalParametrixAtlas b (fun r => g (-r))
      (fun r x => -((1 / 2) * traceTimeDerivMetric I g (-r) x))
      (Neg.neg ⁻¹' J₀) (Neg.neg ⁻¹' J)) {N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    : Pseudolocality.AdjointTerminalDataLaw g
      (d.kernelFunction b q₀ g (fun _ _ => 0) N a z) a z := by
  let gR := fun r => g (-r)
  let QR := fun r x => -((1 / 2) * traceTimeDerivMetric I g (-r) x)
  have hgR := contMDiffOn_reverse_metric g hg
  have hQR := contMDiffOn_reverse_adjoint_potential q₀ g hJ₀ hg
  have hJ₀R : IsOpen (Neg.neg ⁻¹' J₀) := hJ₀.preimage continuous_neg
  have hJR : IsOpen (Neg.neg ⁻¹' J) := hJ.preimage continuous_neg
  have hKR : Icc (-z) (-a) ⊆ Neg.neg ⁻¹' J := by
    intro r hr
    exact hKJ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hJJR : Neg.neg ⁻¹' J ⊆ Neg.neg ⁻¹' J₀ := fun _ hr => hJJ₀ hr
  have hN₀ : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by linarith
  intro T hT φ hφ
  have hTR : -T ∈ Icc (-z) (-a) := ⟨neg_le_neg hT.2, neg_le_neg hT.1.le⟩
  have hTa : -T < -a := neg_lt_neg hT.1
  let u := fun r => dR.continuousDataSolution b q₀ gR QR N (-z) (-a) (-T) r φ
  let v := Pseudolocality.adjointEvolution g (d.kernelFunction b q₀ g (fun _ _ => 0) N a z) T φ
  have he (s : ℝ) (hs : s ∈ Icc a T) (y : M) : v s y = u (-s) y := by
    by_cases hsT : s = T
    · subst s
      change (if T = T then φ y else _) = _
      rw [ite_eq_left rfl]
      exact (congrFun (dR.continuousDataSolution_initial b q₀ gR QR N (-z) (-a) (-T) φ) y).symm
    · have hst : s < T := lt_of_le_of_ne hs.2 hsT
      change (if s = T then φ y else _) = _
      rw [ite_eq_right hsT]
      have hrep := (dR.correctedKernel_represents_solution b q₀ gR hJ₀R hJR hgR QR hQR hN₀
        hKR hJJR hTR ⟨by linarith [hs.2, hT.2], neg_le_neg hs.1⟩
        (neg_lt_neg hst) φ hφ y).2
      change _ = dR.continuousDataSolution b q₀ gR QR N (-z) (-a) (-T) (-s) φ y
      rw [hrep]
      simp only [gR, neg_neg]
      apply integral_congr_ae
      filter_upwards with x
      congr 1
      exact d.correctedKernel_adjoint_reciprocity b q₀ g hJ₀ hJ hg dR hN hKJ hJJ₀
        ⟨hs.1, hs.2.trans hT.2⟩ ⟨hT.1.le, hT.2⟩ hst y x
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (-p.1, p.2)) := contMDiff_fst.neg.prodMk contMDiff_snd
  have hmaps : MapsTo (fun p : ℝ × M => (-p.1, p.2)) (Icc a T ×ˢ univ)
      (Icc (-T) (-a) ×ˢ univ) := fun p hp =>
    ⟨⟨neg_le_neg hp.1.2, neg_le_neg hp.1.1⟩, mem_univ _⟩
  have hmaps' : MapsTo (fun p : ℝ × M => (-p.1, p.2)) (Ico a T ×ˢ univ)
      (Ioc (-T) (-a) ×ˢ univ) := fun p hp =>
    ⟨⟨neg_lt_neg hp.1.2, neg_le_neg hp.1.1⟩, mem_univ _⟩
  have hcl := dR.continuousDataSolution_isPotentialHeatSolution b q₀ gR hJ₀R hJR hgR QR hQR
    hN hKR hJJR hTR hTa φ hφ
  have hsmooth := dR.continuousDataSolution_contMDiffOn_positive b q₀ gR hJ₀R hJR hgR QR hQR
    hN hKR hJJR hTR hTa φ hφ
  refine ⟨(hcl.continuous.comp hm.continuous.continuousOn hmaps).congr
      (fun p hp => he p.1 hp.1 p.2),
    (hsmooth.comp hm.contMDiffOn hmaps').congr
      (fun p hp => he p.1 (Ico_subset_Icc_self hp.1) p.2), ?_, ?_, ?_⟩
  · intro s hs y
    have hraw := (dR.continuousDataSolution_classical b q₀ gR hJ₀R hJR hgR QR hQR
      (m := 0) hN hKR hJJR hTR hTa φ hφ).2 (-s)
      ⟨neg_lt_neg hs.2, neg_le_neg hs.1⟩ y
    have hm' : MapsTo (fun r : ℝ => -r) (Icc a T) (Icc (-T) (-a)) :=
      fun r hr => ⟨neg_le_neg hr.2, neg_le_neg hr.1⟩
    have hd := hraw.comp s (hasDerivAt_neg s).hasDerivWithinAt hm'
    have hnear : (fun r => v r y) =ᶠ[𝓝[Icc a T] s] (fun r => u (-r) y) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact he r hr y
    have hnew := hd.congr_of_eventuallyEq_of_mem hnear (Ico_subset_Icc_self hs)
    apply hnew.congr_deriv
    have hspace : u (-s) = v s := funext (fun x => (he s (Ico_subset_Icc_self hs) x).symm)
    change (laplacianSubPotential (gR (-s)) (QR (-s)) (u (-s)) y) * (-1) = _
    dsimp only [gR, QR, laplacianSubPotential]
    simp only [neg_neg]
    rw [hspace, volumeRateWithin_eq_half_trace_of_smooth_collar g hJ₀ hg
      (hT.1.trans_le hT.2) (hKJ.trans hJJ₀) ⟨hs.1, hs.2.le.trans hT.2⟩ y]
    dsimp only [sliceLaplacian, v]
    ring
  · have hu := dR.correctedKernel_uniform_initial b q₀ gR hJ₀R hJR hgR QR hQR hN₀
      hKR hJJR hTR hTa φ hφ
    have htime : Tendsto (fun s : ℝ => -s) (𝓝[Ico a T] T) (𝓝[Ioc (-T) (-a)] (-T)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨neg_lt_neg hs.2, neg_le_neg hs.1⟩
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin,
      htime.eventually ((Metric.tendstoUniformly_iff.mp hu) ε hε)] with s hs hbound
    intro y
    change dist (φ y) (v s y) < ε
    rw [he s (Ico_subset_Icc_self hs) y]
    have hrep := (dR.correctedKernel_represents_solution b q₀ gR hJ₀R hJR hgR QR hQR hN₀
      hKR hJJR hTR ⟨by linarith [hs.2, hT.2], neg_le_neg hs.1⟩
      (neg_lt_neg hs.2) φ hφ y).2
    change dist (φ y) (dR.continuousDataSolution b q₀ gR QR N (-z) (-a) (-T) (-s) φ y) < ε
    rw [hrep]
    exact hbound y
  · intro hφs
    have hh := dR.continuousDataSolution_contMDiffOn_closed b q₀ gR hJ₀R hJR hgR QR hQR
      hN hKR hJJR hTR hTa φ hφs
    exact (hh.comp hm.contMDiffOn hmaps).congr (fun p hp => he p.1 hp.1 p.2)

end HeatParametrix

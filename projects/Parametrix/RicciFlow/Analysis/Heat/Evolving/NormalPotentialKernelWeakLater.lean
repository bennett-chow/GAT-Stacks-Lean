/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalPotentialAdjointReciprocity
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionUniformInitial

/-!
# The actual later-time diagonal law from reverse potential evolution

A single uniform short-time modulus for the actual reverse potential equation
handles its moving initial time. Pointwise reciprocity and the genuine
representation then give the original later-volume diagonal law.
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

/-- The original corrected heat kernel has its genuine later-volume
initial law, uniformly in the earlier spatial pole, for every continuous test. -/
theorem NormalParametrixAtlas.correctedKernel_potential_uniform_weak_later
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
    {s : ℝ} (hs : s ∈ Ico a z) (φ : M → ℝ) (hφ : Continuous φ) :
    TendstoUniformly (fun t y => ∫ x,
      d.correctedKernel b q₀ g Q N a z s (t, y, x) * φ x
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) φ (𝓝[Ioc s z] s) := by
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
  have hlocalR : MetricFamilyLocallySmoothOn gR (-z) (-a) := by
    intro p hp
    refine ⟨(Neg.neg ⁻¹' J₀) ×ˢ univ,
      (hJ₀R.prod isOpen_univ).mem_nhds ⟨hJJR (hKR hp.1), hp.2⟩,
      fun q => (gR q.1).inner q.2, hgR, fun _ _ _ => rfl⟩
  have hQC : ContinuousOn (Function.uncurry QR) (Icc (-z) (-a) ×ˢ univ) :=
    hQR.continuousOn.mono (Set.prod_mono (hKR.trans hJJR) Subset.rfl)
  have hN₀ : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by linarith
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hshort⟩ := potential_solutions_uniform_short_time gR QR
    (show -z < -a by linarith [hs.1, hs.2]) hlocalR hQC φ hφ ε hε
  have hgaplim : Tendsto (fun t : ℝ => t - s) (𝓝[Ioc s z] s) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t - s) (𝓝 s) (𝓝 (s - s)) :=
      tendsto_id.sub tendsto_const_nhds
    simpa only [sub_self] using h.mono_left nhdsWithin_le_nhds
  have hgap : ∀ᶠ t in 𝓝[Ioc s z] s, t - s < δ := hgaplim.eventually (gt_mem_nhds hδ)
  filter_upwards [self_mem_nhdsWithin, hgap] with t ht hgap
  intro y
  have htR : -t ∈ Ico (-z) (-a) := ⟨by linarith [ht.2], by linarith [ht.1, hs.1]⟩
  have hsR : -s ∈ Icc (-z) (-a) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have htsR : -t < -s := by linarith [ht.1]
  have hW := dR.continuousDataSolution_isPotentialHeatSolution b q₀ gR hJ₀R hJR hgR
    QR hQR hN hKR hJJR ⟨htR.1, htR.2.le⟩ htR.2 φ hφ
  have hh := hshort (-t) htR _ hW (-s) ⟨htsR.le, hsR.2⟩ (by linarith) y
  have he : (∫ x, d.correctedKernel b q₀ g Q N a z s (t, y, x) * φ x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) =
      dR.continuousDataSolution b q₀ gR QR N (-z) (-a) (-t) (-s) φ y := by
    rw [(dR.correctedKernel_represents_solution b q₀ gR hJ₀R hJR hgR QR hQR hN₀
      hKR hJJR ⟨htR.1, htR.2.le⟩ hsR htsR φ hφ y).2]
    simp only [gR, neg_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [d.correctedKernel_potential_adjoint_reciprocity b q₀ g hJ₀ hJ hg Q hQ dR hN hKJ hJJ₀
      ⟨hs.1, hs.2.le⟩ ⟨hs.1.trans ht.1.le, ht.2⟩ ht.1 y x]
  rw [he, dist_comm]
  exact hh

end HeatParametrix

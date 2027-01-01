/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialAdjointEvolution
import RicciFlow.Analysis.Heat.Evolving.PotentialAdjointSolution
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelEvolutionEndpoint

/-!
# Actual general-potential terminal data through both time faces

The constructed reverse kernel supplies joint continuity, positive-gap
smoothness, the genuine oldest-face adjoint derivative, uniform terminal
trace, smooth terminal jets and finite-class uniqueness.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- All original analytic terminal-data conclusions for the actual potential
kernel and actual terminal-volume integral, including the oldest time face. -/
theorem IsEvolvingPotentialKernel.adjoint_terminal_data
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : RicciFlow.Analysis.Parabolic.PotentialLocallySmoothOn (I := I) Q a b)
    (T : ℝ) (hT : T ∈ Ioc a b) (φ : M → ℝ) (hφ : Continuous φ) :
    ContinuousOn (Function.uncurry (adjointEvolution g K T φ)) (Icc a T ×ˢ univ) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (adjointEvolution g K T φ)) (Ico a T ×ˢ univ) ∧
    (∀ s ∈ Ico a T, ∀ y, HasDerivWithinAt (fun r => adjointEvolution g K T φ r y)
      (-sliceLaplacian g s (adjointEvolution g K T φ s) y -
        volumeRateWithin g a b s y * adjointEvolution g K T φ s y +
          Q s y * adjointEvolution g K T φ s y) (Icc a T) s) ∧
    TendstoUniformly (fun s y => adjointEvolution g K T φ s y) φ (𝓝[Ico a T] T) ∧
    (ContMDiff I 𝓘(ℝ, ℝ) ∞ φ →
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (adjointEvolution g K T φ)) (Icc a T ×ˢ univ)) := by
  obtain ⟨L, hL, _⟩ := exists_reverse_adjoint_kernel hK (hT.1.trans_le hT.2) hg hQ 0
  simp only [zero_sub] at hL
  let gR := fun r => g (-r)
  let QR := fun r x => Q (-r) x - volumeRateWithin g a b (-r) x
  have hgR : MetricFamilyLocallySmoothOn gR (-b) (-a) := by
    simpa only [zero_sub] using hg.reverse 0
  have hQR : RicciFlow.Analysis.Parabolic.PotentialLocallySmoothOn (I := I) QR (-b) (-a) := by
    simpa only [zero_sub] using
      potentialLocallySmoothOn_reverse_adjoint (hT.1.trans_le hT.2) hg hQ 0
  let u := kernelEvolution gR L (-T) φ
  let v := adjointEvolution g K T φ
  have he (s : ℝ) (hs : s ∈ Icc a T) (y : M) : v s y = u (-s) y := by
    have h := hK.adjointEvolution_eq_reverse (c := 0) (by simpa only [zero_sub] using hL)
      hg hQ hT hs φ y
    simpa only [zero_sub] using h
  have hTR : -T ∈ Ico (-b) (-a) := ⟨neg_le_neg hT.2, neg_lt_neg hT.1⟩
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (-p.1, p.2)) := contMDiff_fst.neg.prodMk contMDiff_snd
  have hmaps : MapsTo (fun p : ℝ × M => (-p.1, p.2)) (Icc a T ×ˢ univ)
      (Icc (-T) (-a) ×ˢ univ) := fun p hp =>
    ⟨⟨neg_le_neg hp.1.2, neg_le_neg hp.1.1⟩, hp.2⟩
  have hmaps' : MapsTo (fun p : ℝ × M => (-p.1, p.2)) (Ico a T ×ˢ univ)
      (Ioc (-T) (-a) ×ˢ univ) := fun p hp =>
    ⟨⟨neg_lt_neg hp.1.2, neg_le_neg hp.1.1⟩, hp.2⟩
  have hcl := hL.solvesContinuousData (-T) hTR φ hφ
  refine ⟨(hcl.continuous.comp hm.continuous.continuousOn hmaps).congr
      (fun p hp => he p.1 hp.1 p.2),
    ((hL.smoothPositiveTimeData (-T) hTR φ hφ).comp hm.contMDiffOn hmaps').congr
      (fun p hp => he p.1 (Ico_subset_Icc_self hp.1) p.2), ?_, ?_, ?_⟩
  · intro s hs y
    have hraw := hL.toIsClassicalPotentialKernelCore.evolution_hasDerivWithinAt hgR hQR
      (neg_le_neg hT.2) (neg_lt_neg hs.2) (neg_le_neg hs.1) φ hφ y
    have hm' : MapsTo (fun r : ℝ => -r) (Icc a T) (Icc (-T) (-a)) :=
      fun r hr => ⟨neg_le_neg hr.2, neg_le_neg hr.1⟩
    have hd := hraw.comp s (hasDerivAt_neg s).hasDerivWithinAt hm'
    have hnear : (fun r => v r y) =ᶠ[𝓝[Icc a T] s] (fun r => u (-r) y) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact he r hr y
    have hnew := hd.congr_of_eventuallyEq_of_mem hnear (Ico_subset_Icc_self hs)
    apply hnew.congr_deriv
    have hspace : u (-s) = v s := funext (fun x => (he s (Ico_subset_Icc_self hs) x).symm)
    change laplacianSubPotential (gR (-s)) (QR (-s)) (u (-s)) y * (-1) = _
    dsimp only [gR, QR, laplacianSubPotential]
    simp only [neg_neg]
    rw [hspace]
    dsimp only [sliceLaplacian, v]
    ring
  · have hu := hL.uniformInitial (-T) hTR φ hφ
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
    exact hbound y
  · intro hφs
    exact ((hL.smoothInitial (-T) hTR φ hφs).comp hm.contMDiffOn hmaps).congr
      (fun p hp => he p.1 hp.1 p.2)

/-- The actual terminal-volume integral lies in the natural finite adjoint
solution class, with no smoothness requirement on the terminal datum. -/
theorem IsEvolvingPotentialKernel.adjoint_solution
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : RicciFlow.Analysis.Parabolic.PotentialLocallySmoothOn (I := I) Q a b)
    (T : ℝ) (hT : T ∈ Ioc a b) (φ : M → ℝ) (hφ : Continuous φ) :
    IsPotentialAdjointSolution g Q a b T φ (adjointEvolution g K T φ) := by
  obtain ⟨hc, hs, hd, _, _⟩ := hK.adjoint_terminal_data hg hQ T hT φ hφ
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro s hst
    exact ((hs.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨⟨hst.1.le, hst.2⟩, mem_univ x⟩))).of_le (by simp)
  · intro s hst y
    exact (hd s ⟨hst.1.le, hst.2⟩ y).hasDerivAt (Icc_mem_nhds hst.1 hst.2)
  · intro x
    simp [adjointEvolution]

/-- The actual terminal integral is unique among all finite classical adjoint
solutions with the same merely continuous terminal data. -/
theorem IsEvolvingPotentialKernel.unique_adjoint_solution
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : RicciFlow.Analysis.Parabolic.PotentialLocallySmoothOn (I := I) Q a b)
    (T : ℝ) (hT : T ∈ Ioc a b) (φ : M → ℝ) (hφ : Continuous φ)
    (u : ℝ → M → ℝ) (hu : IsPotentialAdjointSolution g Q a b T φ u) :
    ∀ s ∈ Icc a T, ∀ y, u s y = adjointEvolution g K T φ s y := by
  apply hu.unique (hK.adjoint_solution hg hQ T hT φ hφ)
  exact (PotentialLocallySmoothOn.continuousOn
    (hQ.sub (volumeRateWithin_potentialLocallySmoothOn (hT.1.trans_le hT.2) hg))).mono
      (Set.prod_mono (Icc_subset_Icc le_rfl hT.2) Subset.rfl)

end RicciFlow.Analysis.Heat.Evolving

/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientComparison
import RicciFlow.VolumeDichotomy.CompactScalarOperatorConvergence
import RicciFlow.VolumeDichotomy.PengLuKernelCompactness
import RicciFlow.VolumeDichotomy.TransportScalarJets
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Uniform terminal estimates for actual conjugate kernel rows -/

noncomputable section

open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

section ClosedSource

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N]

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A fixed smooth test paired with an actual conjugate kernel differs from its value at the
pole by at most the elapsed time times its uniform Laplacian bound. The original heat kernel
may start at the test time `s`. The derivative is used only on the open interval `(s,h)`. -/
theorem conjugateKernel_integral_sub_pole_le_of_laplacian_bound
    {g : ℝ → SmoothRiemannianMetric I N} {K : KernelFunction N} {s h A : ℝ}
    (hsh : s < h) (hg : MetricFamilyLocallySmoothOn g s h)
    (hK : IsEvolvingHeatKernel g s h K) (p : N) {ψ : N → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hLap : ∀ t ∈ Ioo s h, ∀ x,
      |laplacian (LeviCivita (g t)) (g t) ψ x| ≤ A) :
    |(∫ y, ψ y ∂conjugateKernelMeasure g K h p s) - ψ p| ≤ A * (h - s) := by
  let F := fun t => kernelEvolution g K t ψ h p
  let D := fun t => kernelEvolution g K t (fun y => -laplacian (LeviCivita (g t)) (g t) ψ y) h p
  have hcont : ContinuousOn F (Icc s h) := by
    apply (hK.continuousOn_conjugate_integral hg hsh le_rfl p ψ hψ.continuous).congr
    intro t ht
    exact hK.kernelEvolution_eq_integral ht.1 ht.2 le_rfl p ψ
  have hd (t : ℝ) (ht : t ∈ Ioo s h) : HasDerivAt F (D t) t := by
    have hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (uncurry (fun _ : ℝ => ψ)) (Ioo s h ×ˢ univ) :=
      (hψ.comp contMDiff_snd).contMDiffOn
    simpa only [F, D, deriv_const, zero_sub] using
      kernelEvolution_moving_hasDerivAt hK hg le_rfl le_rfl ht (fun _ => ψ) hsmooth p
  have hb (t : ℝ) (ht : t ∈ Ioo s h) : |D t| ≤ A := by
    let μ := conjugateKernelMeasure g K h p t
    let : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate ht.1.le ht.2.le le_rfl p
    rw [show D t = ∫ y, -laplacian (LeviCivita (g t)) (g t) ψ y ∂μ from
      hK.kernelEvolution_eq_integral ht.1.le ht.2.le le_rfl p _]
    have hi := norm_integral_le_of_norm_le_const (μ := μ) (C := A)
      (ae_of_all μ fun y => by
        rw [Real.norm_eq_abs, abs_neg]
        exact hLap t ht y)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hi
  obtain ⟨t, ht, hD⟩ := exists_hasDerivAt_eq_slope F D hsh hcont hd
  have hbound := hb t ht
  rw [hD, abs_div, abs_of_pos (sub_pos.mpr hsh), div_le_iff₀ (sub_pos.mpr hsh)] at hbound
  rw [abs_sub_comm, show F h = ψ p from kernelEvolution_self g K h ψ p,
    show F s = ∫ y, ψ y ∂conjugateKernelMeasure g K h p s from
      hK.kernelEvolution_eq_integral le_rfl hsh.le le_rfl p ψ] at hbound
  exact hbound

end ClosedSource

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M]

local notation "I" => 𝓘(ℝ, E)

/-- Compactly supported smooth tests have uniformly bounded actual closed-source Laplacians
on the full comparison slab. On the compact support this follows by the comparison metric
jets and pullback identity. Off its compact image the extension is locally zero. -/
theorem InnerKernelComparison.eventually_transported_laplacian_bound
    {l h : ℝ} (hl : l < h) {G : ℝ → SmoothRiemannianMetric I M}
    {g : ℕ → ℝ → SmoothRiemannianMetric I N} {Φ : ℕ → PartialDiffeomorph I I M N ∞}
    (cmp : InnerKernelComparison l h G g Φ) (hG : IsRicciFlowOn G (Icc l h))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hp : HasCompactSupport ψ) :
    ∃ A ≥ 0, ∀ᶠ j in atTop, ∀ t ∈ Icc l h, ∀ y,
      |laplacian (LeviCivita (g j t)) (g j t) (transportedScalar (Φ j) (fun _ => ψ) t) y| ≤ A := by
  let C := tsupport ψ
  let v : ℝ → M → ℝ := fun _ => ψ
  have hC : IsCompact C := hp
  have hzero : ∀ t ∈ (univ : Set ℝ), ∀ x, x ∉ C → v t x = 0 := by
    intro t _ x hx
    exact image_eq_zero_of_notMem_tsupport hx
  have hGs := hG.locallySmooth l (left_mem_Icc.mpr hl.le) h (right_mem_Icc.mpr hl.le) hl.le
  have hJ := uniqueDiffOn_Icc hl
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry v) (Icc l h ×ˢ univ) :=
    (hψ.comp contMDiff_snd).contMDiffOn
  have hconv (D : Set M) (hD : IsCompact D) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ j ≥ N, ∀ t ∈ Icc l h,
        metricDerivNormSupOn D m (cmp.extensionMetric j t) (G t) cmp.reference < ε :=
    eventually_atTop.mp (cmp.jets D hD m ε hε)
  have herr := eventually_compact_scalar_operator_error_le cmp.reference cmp.extensionMetric G
    isCompact_Icc hJ hconv hGs.contMDiffOn v hv hC (ε := 1) zero_lt_one
  have hLap := (leviCivitaLaplacian_continuousOn_of_contMDiffOn G hGs.contMDiffOn hJ hψ).mono
    (prod_mono Subset.rfl (subset_univ C))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hC).exists_bound_of_continuousOn hLap
  refine ⟨max 0 B + 1, by positivity, ?_⟩
  filter_upwards [cmp.agrees C hC, herr] with j hj hjerr
  obtain ⟨U, hU, hCU, hUs, hinner⟩ := hj
  intro t ht y
  by_cases hy : y ∈ Φ j '' C
  · obtain ⟨x, hx, rfl⟩ := hy
    have heq := transportedScalar_laplacian (Φ j) v (cmp.extensionMetric j t) (g j t)
      (hUs (hCU hx)) t (show ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (v t) x from hψ x) (by
        filter_upwards [hU.mem_nhds (hCU hx)] with z hz
        exact hinner t ht z hz)
    rw [heq]
    have hmod : |laplacian (LeviCivita (G t)) (G t) ψ x| ≤ max 0 B :=
      (by simpa only [Real.norm_eq_abs] using hB (t, x) ⟨ht, hx⟩ :
        |laplacian (LeviCivita (G t)) (G t) ψ x| ≤ B).trans (le_max_right 0 B)
    have hdiff := (hjerr t ht x hx).1
    let a := laplacian (LeviCivita (cmp.extensionMetric j t)) (cmp.extensionMetric j t) (v t) x
    let b := laplacian (LeviCivita (G t)) (G t) ψ x
    change |a - b| ≤ 1 at hdiff
    change |b| ≤ max 0 B at hmod
    change |a| ≤ max 0 B + 1
    calc
      |a| = |a - b + b| := by rw [sub_add_cancel]
      _ ≤ |a - b| + |b| := abs_add_le _ _
      _ ≤ _ := by linarith
  · have hz := transportedScalar_eventuallyEq_zero (Φ j) v hC (hCU.trans hUs) hzero
      (mem_univ t) hy
    rw [(laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (g j t)) (g j t) hz).1,
      abs_zero]
    positivity

variable [CompactSpace N]

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A uniform Dirac-trace estimate for the closed kernels in the original pointed comparison
maps, with the transport defined by zero extension across the image boundary. -/
theorem InnerKernelComparison.eventually_conjugate_integral_sub_pole_le
    {l h : ℝ} (hl : l < h) {G : ℝ → SmoothRiemannianMetric I M}
    {g : ℕ → ℝ → SmoothRiemannianMetric I N} {Φ : ℕ → PartialDiffeomorph I I M N ∞}
    (cmp : InnerKernelComparison l h G g Φ) (hG : IsRicciFlowOn G (Icc l h))
    (hg : ∀ j, IsRicciFlowOn (g j) (Icc l h)) (K : ℕ → KernelFunction N)
    (hK : ∀ j s, s ∈ Ioo l h → IsEvolvingHeatKernel (g j) s h (K j))
    (p : M) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hp : HasCompactSupport ψ) :
    ∃ A ≥ 0, ∀ᶠ j in atTop, ∀ s ∈ Ioo l h,
      |(∫ y, transportedScalar (Φ j) (fun _ => ψ) s y
          ∂conjugateKernelMeasure (g j) (K j) h (Φ j p) s) - ψ p| ≤ A * (h - s) := by
  let v : ℝ → M → ℝ := fun _ => ψ
  have hzero : ∀ t ∈ (univ : Set ℝ), ∀ x, x ∉ tsupport ψ → v t x = 0 := by
    intro t _ x hx
    exact image_eq_zero_of_notMem_tsupport hx
  obtain ⟨A, hA, hbound⟩ := cmp.eventually_transported_laplacian_bound hl hG hψ hp
  refine ⟨A, hA, ?_⟩
  filter_upwards [hbound, cmp.agrees (tsupport ψ ∪ {p}) (hp.union isCompact_singleton)]
    with j hjLap hjagree
  obtain ⟨U, _, hCU, hUs, _⟩ := hjagree
  have hCs : tsupport ψ ⊆ (Φ j).source := subset_union_left.trans (hCU.trans hUs)
  have hps : p ∈ (Φ j).source := hUs (hCU (Or.inr (mem_singleton p)))
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry v) (univ ×ˢ univ) :=
    (hψ.comp contMDiff_snd).contMDiffOn
  have htrans := transportedScalar_contMDiffOn (Φ j) v hp hCs hv hzero
  intro s hs
  have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (transportedScalar (Φ j) v s) :=
    contMDiffOn_univ.mp (htrans.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨mem_univ s, mem_univ _⟩))
  have htconst (t : ℝ) : transportedScalar (Φ j) v s = transportedScalar (Φ j) v t := rfl
  have hlocal := (hg j).locallySmooth s ⟨hs.1.le, hs.2.le⟩ h (right_mem_Icc.mpr hl.le) hs.2.le
  have he := conjugateKernel_integral_sub_pole_le_of_laplacian_bound hs.2 hlocal (hK j s hs)
    (Φ j p) hsmooth (fun t ht y => by
      rw [htconst t]
      exact hjLap t ⟨hs.1.le.trans ht.1.le, ht.2.le⟩ y)
  rw [transportedScalar_apply (Φ j) v hps s] at he
  exact he

end Comparison

end RicciFlow.VolumeDichotomy

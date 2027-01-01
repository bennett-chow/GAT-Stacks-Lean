/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.HomogeneousEvolution

/-!
# The original-reference Nash entropy memory

Changing the entropy reference leaves the heat evolution of the difference
of the two entropies at a fixed cut. This module keeps that term explicit,
using the same actual kernel at every reference and target time. Its positivity
and terminal entropy budget do not assert a uniform bound at other poles.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual evolution from the cut `η` of the difference between the
later-reference entropy and the original-reference entropy. -/
def nashReferenceMemory (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (ρ σ η t : ℝ) (x : M) : ℝ :=
  kernelEvolution g K η
    (fun y => pointedNashEntropy g K σ η y - pointedNashEntropy g K ρ η y) t x

/-- Exact same-kernel decomposition at the original reference, valid through
the terminal time. The difference of recent productions has its actual sign. -/
theorem neg_pointedNashEntropy_eq_referenceMemory
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b ρ σ η t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (haρ : a ≤ ρ) (hρσ : ρ < σ) (hση : σ < η) (hηt : η < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo ρ t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) :
    -pointedNashEntropy g K ρ t x =
      -pointedNashEntropy g K σ t x + nashReferenceMemory g K ρ σ η t x +
        recentNashProduction g K ρ η t x - recentNashProduction g K σ η t x := by
  have haσ := haρ.trans hρσ.le
  have hρη := hρσ.trans hση
  have haη := haρ.trans hρη.le
  let := hK.isProbabilityMeasure_conjugate haη hηt.le htb x
  have hiρ : Integrable (pointedNashEntropy g K ρ η)
      (conjugateKernelMeasure g K t x η) :=
    (pointedNashEntropy_contMDiff hK haρ hρη (hηt.le.trans htb)).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiσ : Integrable (pointedNashEntropy g K σ η)
      (conjugateKernelMeasure g K t x η) :=
    (pointedNashEntropy_contMDiff hK haσ hση (hηt.le.trans htb)).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heρ := neg_pointedNashEntropy_eq_heat_add_recent hK hg haρ hρη hηt htb hSR x
  have heσ := neg_pointedNashEntropy_eq_heat_add_recent hK hg haσ hση hηt htb
    (fun r hr => hSR r ⟨hρσ.trans hr.1, hr.2⟩) x
  rw [hK.kernelEvolution_eq_integral haη hηt.le htb, integral_neg] at heρ heσ
  rw [nashReferenceMemory, hK.kernelEvolution_eq_integral haη hηt.le htb,
    integral_sub hiσ hiρ]
  linarith

variable [NeZero (Module.finrank ℝ E)]

/-- Actual Ricci geometry makes the reference memory nonnegative and bounds
it by the original-reference negative entropy at the same target pole. -/
theorem nashReferenceMemory_mem_Icc
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b ρ σ η t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (haρ : a ≤ ρ) (hρσ : ρ < σ) (hση : σ < η) (hηt : η < t) (htb : t ≤ b)
    (hflow : Ioo a t ⊆ D.regular) (hcarrier : Icc a t ⊆ D.carrier) (x : M) :
    nashReferenceMemory S.family.metric K ρ σ η t x ∈
      Icc 0 (-pointedNashEntropy S.family.metric K ρ t x) := by
  have hρη := hρσ.trans hση
  have haσ := haρ.trans hρσ.le
  have haη := haρ.trans hρη.le
  have hηb := hηt.le.trans htb
  have hfη : Ioo a η ⊆ D.regular := fun r hr => hflow ⟨hr.1, hr.2.trans hηt⟩
  have hcη : Icc a η ⊆ D.carrier := fun r hr => hcarrier ⟨hr.1, hr.2.trans hηt.le⟩
  have hcompare (y : M) : pointedNashEntropy S.family.metric K ρ η y ≤
      pointedNashEntropy S.family.metric K σ η y := by
    have hm := pointedNashEntropy_antitoneOn_scale S hS hK hg hηb hfη hcη
      (Nat.pos_of_ne_zero (NeZero.ne _)) y
    have hh := hm
      (show η - σ ∈ Ioc 0 (η - a) from ⟨sub_pos.mpr hση, sub_le_sub_left haσ η⟩)
      (show η - ρ ∈ Ioc 0 (η - a) from ⟨sub_pos.mpr hρη, sub_le_sub_left haρ η⟩)
      (sub_le_sub_left hρσ.le η)
    simpa only [sub_sub_cancel] using hh
  have hsign (y : M) : pointedNashEntropy S.family.metric K σ η y ≤ 0 := by
    have h := pointedNashEntropy_nonpos S hS hK hg hηb hfη hcη
      (τ := η - σ) ⟨sub_pos.mpr hση, sub_le_sub_left haσ η⟩ y
    simpa only [sub_sub_cancel] using h
  let := hK.isProbabilityMeasure_conjugate haη hηt.le htb x
  have hiρ : Integrable (pointedNashEntropy S.family.metric K ρ η)
      (conjugateKernelMeasure S.family.metric K t x η) :=
    (pointedNashEntropy_contMDiff hK haρ hρη hηb).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiσ : Integrable (pointedNashEntropy S.family.metric K σ η)
      (conjugateKernelMeasure S.family.metric K t x η) :=
    (pointedNashEntropy_contMDiff hK haσ hση hηb).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hhom := homogeneousNashEvolution_mem_Icc S hS hK hg haρ hρη hηt htb
    hflow hcarrier x
  rw [nashReferenceMemory, hK.kernelEvolution_eq_integral haη hηt.le htb]
  rw [hK.kernelEvolution_eq_integral haη hηt.le htb] at hhom
  refine ⟨integral_nonneg (fun y => sub_nonneg.mpr (hcompare y)), ?_⟩
  exact (integral_mono (hiσ.sub hiρ) hiρ.neg (fun y => by
    dsimp only [Pi.sub_apply, Pi.neg_apply]
    linarith [hsign y])).trans hhom.2

/-- The memory budget on any admitted interval follows from the actual Ricci
equation and the same full interval kernel, without an entropy-sign premise. -/
theorem nashReferenceMemory_mem_Icc_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {ρ σ η t : ℝ} (hρσ : ρ < σ) (hση : σ < η) (hηt : η < t)
    (hwindow : Icc ρ t ⊆ J) (x : M) :
    nashReferenceMemory g K ρ σ η t x ∈ Icc 0 (-pointedNashEntropy g K ρ t x) := by
  have hρt := hρσ.trans (hση.trans hηt)
  let D := RealTimeInterval.closed ρ t hρt.le
  let S : SolutionOn (I := I) (M := M) D := { base.metric := g }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc hρt (fun _ h => h)
  have hg : MetricFamilyLocallySmoothOn g ρ t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  exact nashReferenceMemory_mem_Icc S hS (hK ρ t hρt hwindow) hg le_rfl hρσ hση hηt
    le_rfl (fun _ h => h) (fun _ h => h) x

/-- Raw Ricci geometry constructs one kernel before all references, cuts and
target poles. The original entropy decomposition and its memory budget use
that same kernel throughout, including both outer time faces. -/
theorem ricciFlow_nashReferenceMemory [ConnectedSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (hJ : OrdConnected J)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J) :
    let K := intervalHeatKernel g hJ hflow.metric_local_extension
    ∀ (ρ σ η t : ℝ), ρ < σ → σ < η → η < t → Icc ρ t ⊆ J → ∀ x : M,
      -pointedNashEntropy g K ρ t x =
        -pointedNashEntropy g K σ t x + nashReferenceMemory g K ρ σ η t x +
          recentNashProduction g K ρ η t x - recentNashProduction g K σ η t x ∧
      nashReferenceMemory g K ρ σ η t x ∈ Icc 0 (-pointedNashEntropy g K ρ t x) := by
  dsimp only
  intro ρ σ η t hρσ hση hηt hwindow x
  let K := intervalHeatKernel g hJ hflow.metric_local_extension
  have hK := isEvolvingHeatKernelOn_intervalHeatKernel g hJ hflow.metric_local_extension
  have hρt := hρσ.trans (hση.trans hηt)
  have hg : MetricFamilyLocallySmoothOn g ρ t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  have hSR : ∀ z ∈ Ioo ρ t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g z) y V V ≤ deriv (fun w => (g w).inner y V V) z := by
    intro z hz y V
    have hd := (hflow.equation z (hwindow ⟨hz.1.le, hz.2.le⟩) y V V).mono hwindow
    exact le_of_eq (hd.hasDerivAt (Icc_mem_nhds hz.1 hz.2)).deriv.symm
  exact ⟨neg_pointedNashEntropy_eq_referenceMemory (hK ρ t hρt hwindow) hg
      le_rfl hρσ hση hηt le_rfl hSR x,
    nashReferenceMemory_mem_Icc_on hflow hK hρσ hση hηt hwindow x⟩

end RicciFlow.Bamler.Entropy

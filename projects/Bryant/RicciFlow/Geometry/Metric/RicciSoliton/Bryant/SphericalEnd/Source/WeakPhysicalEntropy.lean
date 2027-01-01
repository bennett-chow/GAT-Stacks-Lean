/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.WeakPhysicalKernelExistence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CompactEntropy
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Bamler.Entropy.NashScaling

/-! # Uniform pointed Nash entropy in the actual closed-source rows

The four-dimensional physical W bound is due to Perelman's monotonicity and
the initial closed-manifold logarithmic Sobolev inequality. For the positive
fundamental solution, the pointed inequality `W ≤ N` transfers this same
floor to the Nash entropy at all poles and all positive waiting times. The
parabolic scale invariance preserves it along both rescalings of the source.
-/

open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Topology ContDiff Manifold ENNReal

noncomputable section
namespace BryantBlueprint
universe u
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "I₄" => 𝓘(ℝ, Euc 4)
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩

/-- One constant works for every interior slab, every pole, and every
positive metric/time dilation. The kernel achieving the bound is the one
defining the transition probabilities in the original physical coordinates. -/
theorem ClosedFlowSource.exists_identified_kernel_uniform_pointedNash_lower
    (S : ClosedFlowSource.{u}) :
    ∃ B : ℝ, ∀ (a b : Ico 0 S.endTime), 0 < (a : ℝ) → a < b → S.flow.Slice b →
      ∃ (K : KernelFunction S.Space) (hK : IsEvolvingHeatKernel S.solution.family.metric a b K),
        (∀ (s t : Ico 0 S.endTime) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : S.Space),
          transitionProbabilityIn S.coords s t hst.le x =
            conjugateKernelProbability S.solution.family.metric K hK has hst.le htb x) ∧
        ∀ (s t : ℝ), (a : ℝ) ≤ s → s < t → t ≤ b → ∀ x : S.Space,
          B ≤ pointedNashEntropy S.solution.family.metric K s t x ∧
          ∀ (c : ℝ) (hc : 0 < c) (t₀ : ℝ),
            B ≤ pointedNashEntropy (rescaledMetricFamily S.solution.family.metric c hc t₀)
              (rescaledKernel (Module.finrank ℝ (Euc 4)) K c t₀)
              (c * (s - t₀)) (c * (t - t₀)) x := by
  obtain ⟨B,hB⟩ := flowW_uniform_lower_four_closedOpen S.positiveTime S.solution S.solves
    (by simp [Euc]) S.endTime
  refine ⟨B, ?_⟩
  intro a b ha hab p
  let : PathConnectedSpace S.Space := S.pathConnectedSpace b p
  have hg := S.metricFamilyLocallySmoothOn ha hab.le b.property.2
  obtain ⟨K,hK,hrow⟩ := S.exists_identified_physical_kernel a b ha hab p
  refine ⟨K, hK, hrow, ?_⟩
  intro s t has hst htb x
  have hspos : 0 < s := ha.trans_le has
  have htT : t < S.endTime := htb.trans_lt b.property.2
  have hstT : t - s ∈ Ioc 0 S.endTime := ⟨sub_pos.mpr hst, by linarith⟩
  let g := S.solution.family.metric s
  let u := fun y => K x t y s
  have hu : ContMDiff I₄ 𝓘(ℝ) ∞ u :=
    (hK.smooth.contMDiff_spatial has hst htb).comp (contMDiff_const.prodMk contMDiff_id)
  have hpos : ∀ y, 0 < u y := hK.positive s t has hst htb x
  have hW := hB s ⟨hspos.le,hst.trans htT⟩ (t-s) hstT hu hpos (hK.mass s t has hst htb x)
  have hsc : S.solution.scalar s = metricScalarAt g := by
    funext y
    rw [SolutionOn.scalar_eq_metricTrace]
    rfl
  let f := perelmanPotential (Module.finrank ℝ (Euc 4)) (t-s) u
  have hgrad : (fun y => g.inner y (gradientFun g f y) (gradientFun g f y)) =
      normGradSqFun g f := by
    funext y
    rw [gradient_eq_gradFun]
    rfl
  have hdW : B ≤ densityWEntropy g (t-s) u := by
    rw [densityWEntropy_eq_wFunctional g hstT.1 hu hpos]
    unfold flowW at hW
    simpa only [g, f, hsc, ← hgrad] using hW
  have hreg : Ioo (a : ℝ) t ⊆ (RealTimeInterval.closedOpen 0 S.endTime S.positiveTime).regular :=
    fun _ h => ⟨ha.trans h.1,h.2.trans htT⟩
  have hdom : Icc (a : ℝ) t ⊆ (RealTimeInterval.closedOpen 0 S.endTime S.positiveTime).carrier :=
    fun _ h => ⟨ha.le.trans h.1,h.2.trans_lt htT⟩
  have hτ : t-s ∈ Ioc 0 (t-(a:ℝ)) := ⟨hstT.1,sub_le_sub_left has t⟩
  have hN := pointedWEntropy_le_nashEntropy S.solution S.solves hK hg htb hreg hdom hτ x
  rw [sub_sub_cancel] at hN
  have hfloor := hdW.trans hN
  refine ⟨hfloor, ?_⟩
  intro c hc t₀
  rw [pointedNashEntropy_parabolic_rescale hK has hst htb c hc t₀ x]
  exact hfloor

/-- The pointed Nash anchor in the precise normalized time coordinates used by
Bamler III. The same `Y` works for all nondegenerate physical slabs, all
terminal poles, all positive parabolic dilations, and every anchor that fits
in the chosen physical slab. -/
theorem ClosedFlowSource.exists_rescaled_pointedNash_anchor (S : ClosedFlowSource.{u}) :
    ∃ Y : ℝ, ∀ (a b : Ico 0 S.endTime), 0 < (a : ℝ) → a < b → S.flow.Slice b →
      ∃ (K : KernelFunction S.Space) (hK : IsEvolvingHeatKernel S.solution.family.metric a b K),
        (∀ (s t : Ico 0 S.endTime) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : S.Space),
          transitionProbabilityIn S.coords s t hst.le x =
            conjugateKernelProbability S.solution.family.metric K hK has hst.le htb x) ∧
        ∀ (c : ℝ) (hc : 0 < c) (τ : ℝ), 0 < τ → (a : ℝ) ≤ (b : ℝ) - τ / c →
          ∀ x : S.Space, -Y ≤ pointedNashEntropy
            (rescaledMetricFamily S.solution.family.metric c hc b)
            (rescaledKernel (Module.finrank ℝ (Euc 4)) K c b) (-τ) 0 x := by
  obtain ⟨B,hB⟩ := S.exists_identified_kernel_uniform_pointedNash_lower
  refine ⟨-B, ?_⟩
  intro a b ha hab p
  obtain ⟨K,hK,hrow,hN⟩ := hB a b ha hab p
  refine ⟨K,hK,hrow, ?_⟩
  intro c hc τ hτ has x
  have h := (hN _ _ has (sub_lt_self _ (div_pos hτ hc)) le_rfl x).2 c hc b
  have hscale : c * (((b : ℝ) - τ / c) - b) = -τ := by field_simp; ring
  simpa only [hscale,sub_self,mul_zero,neg_neg] using h

end BryantBlueprint

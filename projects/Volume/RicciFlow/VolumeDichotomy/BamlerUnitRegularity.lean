/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.BallMoment
import RicciFlow.Bamler.Structure.AlmostStaticScalarCriterion
import RicciFlow.Bamler.Structure.WeakToStrongRicciFlow
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound

/-! # Compact four-dimensional regularity at unit scale

The literature input is the one-coordinate, almost-static branch of Bamler III
(arXiv:2009.03243v2), Proposition 17.1. The scalar mean uses the printed
Definition 5.5 at unit radius. The comparison ball uses the pole-time metric.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

/-- Unit-scale, one-coordinate specialization of Bamler III, Proposition 17.1.
The tolerance threshold is uniform over the flows, poles and kernels on the
closed source manifold. Each smaller cylinder is bounded on both sides of
the pole, intersected with the actual flow time interval. -/
def BamlerUnitSplitStaticStatement (E N : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] : Prop :=
  ∀ [CompactSpace N] [ConnectedSpace N], Module.finrank ℝ E = 4 → ∀ A : ℝ, 0 ≤ A →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ {J : RealTimeInterval}
      (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J), IsSolutionOn S →
      J.carrier.OrdConnected → interior J.carrier ⊆ J.regular →
      ∀ (K : KernelFunction N) (a T : ℝ) (p : N),
        a ≤ splittingStart T η 1 → IsEvolvingHeatKernel S.base.metric a T K →
        -A ≤ pointedNashEntropy S.base.metric K (T-1) T p →
        IsStronglySplit S.base.metric K T η 1 p 1 → IsAlmostStatic S K T η 1 p →
        ∀ ρ ∈ Ioo 0 η, ∀ s ∈ J.carrier, s ∈ Icc (T-ρ^2) (T+ρ^2) →
          ∀ y ∈ riemannianBallOf (S.base.metric T) p ρ,
            riemannNorm (S.base.metric s) y ≤ (ρ⁻¹)^2

section Closed
variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [CompactSpace N]

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A bound on the *time integral* of the scalar mean on a later interval
suffices for almost staticity. The pointwise scalar lower bound comes from
the length of the available closed-flow past. -/
theorem closed_almostStatic_of_later_scalar_integral
    {J : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 4) {a T η u v : ℝ} (p : N) {K : KernelFunction N}
    (hK : IsEvolvingHeatKernel S.base.metric a T K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a T)
    (hflow : Ioo a T ⊆ J.regular) (hslab : Ioc a T ⊆ J.carrier)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hpast : 2 / η ≤ splittingStart T η 1 - a)
    (hu : splittingEnd T η 1 ≤ u) (huv : u < v) (hv : v < T)
    (havg : (∫ t in u..v, ∫ x, metricScalarAt (S.base.metric t) x
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤ (v - u) * η) :
    IsAlmostStatic S K T η 1 p := by
  let : Nonempty N := ⟨p⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hstart : a < splittingStart T η 1 := by linarith [div_pos (by norm_num : (0:ℝ) < 2) hη.1]
  have horder := splitting_time_order (T := T) hη.1 hη.2 zero_lt_one
  have hcarrier : Icc (splittingStart T η 1) T ⊆ J.carrier :=
    fun _ ht => hslab ⟨hstart.trans_le ht.1, ht.2⟩
  apply isAlmostStatic_unit_of_scalar_bounds S hS hK hg hflow hstart.le le_rfl hcarrier hη p
  · intro t ht x
    have hat := hstart.trans_le ht.1
    have htT := ht.2.trans horder.2.le
    have hR := scalar_lower_bound_from_finite_past S hS hat
      (fun _ hz => hslab ⟨hz.1, hz.2.trans htT⟩)
      (fun _ hz => hflow ⟨hz.1, hz.2.trans_le htT⟩) x
    rw [hdim] at hR
    apply le_trans _ hR
    apply (le_div_iff₀ (by linarith : 0 < 2*(t-a))).mpr
    have hh := (div_le_iff₀ hη.1).mp (hpast.trans (sub_le_sub_right ht.1 a))
    change -η * (2 * (t-a)) ≤ -(4 : ℝ)
    nlinarith only [hh]
  · let m := fun t => ∫ x, metricScalarAt (S.base.metric t) x
                          ∂conjugateKernelMeasure S.base.metric K T p t
    have hau := (hstart.trans horder.1).trans_le hu
    have hR : ContinuousOn (fun z : ℝ × N => metricScalarAt (S.base.metric z.1) z.2)
        (Icc u v ×ˢ univ) :=
      hS.scalarCont.mono (prod_mono (fun _ ht => hslab ⟨hau.trans_le ht.1, ht.2.trans hv.le⟩)
        Subset.rfl)
    have hm : ContinuousOn m (Icc u v) :=
      hK.continuousOn_conjugate_moving_integral hg (hau.trans (huv.trans hv)) le_rfl p
        (fun _ ht => ⟨hau.le.trans ht.1, ht.2.trans hv.le⟩) _ hR
    have hi : IntervalIntegrable m volume u v :=
      (show ContinuousOn m (uIcc u v) by simpa only [uIcc_of_le huv.le] using hm).intervalIntegrable
    have hh := intervalIntegral.integral_mono_on (μ := volume) huv.le
      (intervalIntegrable_const (c := m (splittingEnd T η 1))) hi
      (fun t ht => integral_conjugate_scalar_mono S hS hflow hg hK
        (hstart.trans horder.1).le (hu.trans ht.1) (ht.2.trans hv.le) le_rfl
        (fun _ hz => hslab ⟨(hstart.trans horder.1).trans_le hz.1,
          hz.2.trans (ht.2.trans hv.le)⟩) p)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hh
    exact (mul_le_mul_iff_right₀ (sub_pos.mpr huv)).mp (hh.trans havg)

variable [ConnectedSpace N]

/-- Apply the compact regularity input uniformly to closed rows. The heat
coordinate is only weakly splitting at the finer tolerance. The scalar test
is a spacetime integral on a later interval. -/
theorem BamlerUnitSplitStaticStatement.curvature_of_weak_split_and_later_scalar_integral
    (h17 : BamlerUnitSplitStaticStatement E N) (hdim : Module.finrank ℝ E = 4)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, η < 1 → ∀ δ : ℝ, 0 < δ →
    δ ≤ weakToStrongSplittingThreshold η → ∀ {J : RealTimeInterval}
      (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J), IsSolutionOn S →
      J.carrier.OrdConnected → interior J.carrier ⊆ J.regular →
      ∀ (K : KernelFunction N) (a T : ℝ) (p : N),
        a ≤ splittingStart T δ 1 → 2 / η ≤ splittingStart T η 1 - a →
        IsEvolvingHeatKernel S.base.metric a T K →
        MetricFamilyLocallySmoothOn S.base.metric a T →
        Ioo a T ⊆ J.regular → Ioc a T ⊆ J.carrier →
        -A ≤ pointedNashEntropy S.base.metric K (T-1) T p →
        IsWeaklySplit S.base.metric K T δ 1 p 1 →
        ∀ u v : ℝ, splittingEnd T η 1 ≤ u → u < v → v < T →
        (∫ t in u..v, ∫ x, metricScalarAt (S.base.metric t) x
          ∂conjugateKernelMeasure S.base.metric K T p t) ≤ (v - u) * η →
        ∀ ρ ∈ Ioo 0 η, ∀ s ∈ J.carrier, s ∈ Icc (T-ρ^2) (T+ρ^2) →
          ∀ y ∈ riemannianBallOf (S.base.metric T) p ρ,
            riemannNorm (S.base.metric s) y ≤ (ρ⁻¹)^2 := by
  obtain ⟨η₀,h₀,h⟩ := h17 hdim A hA
  refine ⟨η₀,h₀,?_⟩
  intro η hη hη₁ δ hδ hd J S hS hJ hJreg K a T p ha hpast hK hg hflow hslab hN hw u v hu huv hv havg
  have hstatic := closed_almostStatic_of_later_scalar_integral S hS hdim p hK hg hflow hslab
    ⟨hη.1,hη₁⟩ hpast hu huv hv havg
  have hstrong := hw.isStronglySplit_ricciFlow hS hK hg hflow ha le_rfl hη.1 hδ zero_lt_one hd
  have has : a ≤ splittingStart T η 1 := by linarith [div_pos (by norm_num : (0:ℝ) < 2) hη.1]
  exact h η hη S hS hJ hJreg K a T p has hK hN hstrong hstatic

end Closed
end RicciFlow.VolumeDichotomy

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityKernelGapContinuity
import RicciFlow.VolumeDichotomy.RegularityKernelGapDerivative
import RicciFlow.VolumeDichotomy.RegularityKernelGapAbsolute
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The actual absolute endpoint increment on one smooth complementary interval -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- If the compact smooth open-gap residual and the Laplacian of the actual
frozen left slice have an integrable upper cost, then the true terminal
absolute increment satisfies that cost. Values at the two ends are taken
from the original separately continuous family. -/
theorem IsConjugateFundamentalDensity.compact_heat_gap_absolute_increment_le
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h a b : ℝ} {p : M}
    {k : ℝ → M → ℝ} (H : IsConjugateFundamentalDensity G l h p k)
    (hla : l < a) (hbh : b < h) (hab : a ≤ b) (hflow : IsRicciFlowOn G (Icc a b))
    (v : ℝ → M → ℝ) (hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry v) (Ioo a b ×ˢ univ))
    (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v a)) (hs : ∀ t ∈ Icc a b, Continuous (v t))
    {K : Set M} (hK : IsCompact K) (ht : ∀ x ∈ K, ContinuousOn (fun t => v t x) (Icc a b))
    (hz : ∀ t ∈ Icc a b, ∀ x ∉ K, v t x = 0) {B : ℝ}
    (hb : ∀ t ∈ Icc a b, ∀ x ∈ K, |v t x| ≤ B)
    (cost : ℝ → ℝ) (hi : IntegrableOn cost (Icc a b))
    (hcost : ∀ t ∈ Ioo a b,
      (∫ x, k t x *
        (|deriv (fun s => v s x) t - laplacian (LeviCivita (G t)) (G t) (v t) x| +
        |laplacian (LeviCivita (G t)) (G t) (v a) x|)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) ≤ cost t) :
    (∫ x, |v b x-v a x| * k b x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G b)) ≤
      ∫ t in a..b, cost t := by
  let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)
  let η := fun n : ℕ => 1/((n : ℝ)+1)
  let F := fun (n : ℕ) (t : ℝ) => ∫ x, regularityHeatGapTest (η n) v a t x*k t x ∂μ t
  have haJ : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hbJ : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hc (n : ℕ) : ContinuousOn (F n) (Icc a b) :=
    H.compact_heat_gap_pairing_continuousOn hla hbh hab hflow v hK
      (fun t ht => (hs t ht).continuousOn) ht hz hb (η n)
  have hd (n : ℕ) (t : ℝ) (h : t ∈ Ioo a b) :
      DifferentiableAt ℝ (F n) t ∧ deriv (F n) t ≤ cost t := by
    have hη : 0 < η n := by dsimp only [η]; positivity
    obtain ⟨h1,h2⟩ := H.compact_heat_gap_left_pairing_deriv_le hla hbh hflow v hv ha hK
      (fun s hs => hz s (Ioo_subset_Icc_self hs)) (hz a haJ) h hη
    exact ⟨h1,h2.trans (hcost t h)⟩
  have hbound (n : ℕ) : F n b ≤ ∫ t in a..b, cost t := by
    have he := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab (hc n)
      (fun t h => (hd n t h).1.hasDerivAt.hasDerivWithinAt) hi (fun t h => (hd n t h).2)
    have hstart : F n a = 0 := by simp [F,regularityHeatGapTest]
    simpa only [hstart,sub_zero] using he
  let : IsFiniteMeasureOnCompacts (μ b) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hlim := tendsto_integral_regularityHeatGapTest (μ b) v a b
    (H.continuous_slice ⟨hla.trans_le hab,hbh⟩) ha.continuous (hs b hbJ) hK (hz a haJ) (hz b hbJ)
  exact le_of_tendsto hlim (Eventually.of_forall hbound)

end RicciFlow.VolumeDichotomy

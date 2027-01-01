/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceCompactMass
import RicciFlow.Bamler.Structure.AlmostSelfsimilar

/-! # The soliton tensor defect on every fixed negative-time tangent band

On a compact interval before zero the time weight in Bamler III's tensor
estimate is bounded below. This yields an unweighted estimate for the actual
closed pole kernels. The scalar bracket uses its original unit Nash anchor.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open Bamler Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Geometry.Operator
open RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal

universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- Almost-selfsimilar tangent rows at unit scale have vanishing unweighted
soliton-tensor energy on each closed strict-past band. On the same band the
scalar error tends uniformly to zero in the original row probabilities, and
every converging scalar curvature at moving points has a nonnegative limit. -/
theorem tangent_rows_soliton_error_on_negative_band {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) {l r : ℝ} (hr : r < 0) :
    let K i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let S (i : ℕ) : SolutionOn (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab (P.depth i) 0 le_rfl) :=
      { base.metric := P.metric i }
    let A i t x := normSq0S (P.metric i t) x 2 (metricRicciAt (P.metric i t) x +
      hessTensorAt (P.metric i t) (kernelPotential (P.metric i) (K i) t 0 (P.pole i)) x -
      (1 / (2 * (0-t))) • metricTensor0S (P.metric i t) x)
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (S i) (K i) 0 (ε i) 1 (P.pole i)) →
      Tendsto (fun i => ∫⁻ t in Icc l r, ∫⁻ x, ENNReal.ofReal (A i t x) ∂P.sliceKernel t i)
        atTop (𝓝 0) ∧
      (∀ᶠ i in atTop, ∀ t ∈ Icc l r,
        selfsimilarScalarError (P.metric i) (K i) 0 1 (P.pole i) t ≤ ENNReal.ofReal (ε i)) ∧
      ∀ (t : ℕ → ℝ) (x : ℕ → N), (∀ᶠ i in atTop, t i ∈ Icc l r) →
        ∀ c : ℝ, Tendsto (fun i => metricScalarAt (P.metric i (t i)) (x i)) atTop (𝓝 c) →
          0 ≤ c := by
  intro K S A hgood
  have hinv : Tendsto (fun i => (ε i)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hε, hgood.mono fun _ h => h.epsilon_pos⟩)
  have band : ∀ᶠ i in atTop, Icc l r ⊆ Icc (splittingStart 0 (ε i) 1)
      (splittingEnd 0 (ε i) 1) := by
    filter_upwards [hinv.eventually (eventually_gt_atTop (-l)),
      hε.eventually (Iio_mem_nhds (neg_pos.mpr hr))] with i hlo hhi
    change ε i < -r at hhi
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    exact Icc_subset_Icc (by linarith only [hlo]) (by linarith only [hhi])
  have hc : 0 < (-r)⁻¹ := inv_pos.mpr (neg_pos.mpr hr)
  let C := ENNReal.ofReal ((-r)⁻¹)
  refine ⟨?_, (hgood.and band).mono (fun i h t ht => h.1.scalar_error t (h.2 ht)), ?_⟩
  · have hz : Tendsto (fun i => ENNReal.ofReal ((-r)⁻¹ * ε i)) atTop (𝓝 0) := by
      simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hε.const_mul (-r)⁻¹)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [hgood, band] with i hi hb
    let W (t : ℝ) := ∫⁻ x, ENNReal.ofReal ((0-t) * A i t x) ∂P.sliceKernel t i
    calc
      _ ≤ ∫⁻ t in Icc l r, C * W t := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        change _ ≤ C * ∫⁻ x, ENNReal.ofReal ((0-t) * A i t x) ∂P.sliceKernel t i
        rw [← lintegral_const_mul' C _ ENNReal.ofReal_ne_top]
        apply lintegral_mono
        intro x
        change ENNReal.ofReal (A i t x) ≤ C * ENNReal.ofReal ((0-t) * A i t x)
        rw [show C = ENNReal.ofReal ((-r)⁻¹) from rfl, ← ENNReal.ofReal_mul hc.le]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = (-r)⁻¹ * ((-r) * A i t x) := by
            rw [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hr.ne), one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (by linarith only [ht.2]) (normSq0S_nonneg _ _ _ _)) hc.le
      _ = C * ∫⁻ t in Icc l r, W t := lintegral_const_mul' C _ ENNReal.ofReal_ne_top
      _ ≤ C * selfsimilarTensorError (P.metric i) (K i) 0 (ε i) 1 (P.pole i) :=
        mul_le_mul_right (lintegral_mono_set hb) C
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul hc.le]
        exact mul_le_mul_right hi.tensor_error C
  · intro t x ht c hlim
    have hlo : ∀ᶠ i in atTop, -(ε i) ≤ metricScalarAt (P.metric i (t i)) (x i) := by
      filter_upwards [hgood, band, ht] with i hi hb hti
      simpa only [inv_one, one_pow, mul_one, S, SolutionOn.family] using
        hi.scalar_lower (t i) (hb hti) (x i)
    simpa only [neg_zero] using le_of_tendsto_of_tendsto hε.neg hlim hlo

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

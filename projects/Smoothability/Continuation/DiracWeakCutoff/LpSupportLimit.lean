import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Sequences

/-! AE support survives an actual L2 limit.
No new Lp carrier, indicator operator, or measure is defined. -/
noncomputable section
namespace Smoothability.DiracWeakCutoff
open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
  {μ : Measure α}

/-- A fixed measurable support condition survives convergence in the original L2. -/
theorem ae_zero_off_of_tendsto_Lp {K : Set α} (hK : MeasurableSet K)
    (u : ℕ → Lp F 2 μ) (U : Lp F 2 μ)
    (hu : Tendsto u atTop (𝓝 U))
    (hs : ∀ n, ∀ᵐ x ∂μ, x ∉ K → u n x = 0) :
    ∀ᵐ x ∂μ, x ∉ K → U x = 0 := by
  have hlim : Tendsto (fun n => eLpNorm (fun x => u n x - U x) 2 μ)
      atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u U).mp hu
  have hbound (n : ℕ) :
      eLpNorm (⇑U) 2 (μ.restrict Kᶜ) ≤ eLpNorm (fun x => u n x - U x) 2 μ := by
    have he : (fun x => u n x - U x) =ᵐ[μ.restrict Kᶜ] -⇑U := by
      apply (ae_restrict_iff' hK.compl).2
      filter_upwards [hs n] with x hx hxK
      simp only [hx hxK, zero_sub, Pi.neg_apply]
    calc
      eLpNorm (⇑U) 2 (μ.restrict Kᶜ) =
          eLpNorm (fun x => u n x - U x) 2 (μ.restrict Kᶜ) := by
        rw [eLpNorm_congr_ae he, eLpNorm_neg]
      _ ≤ eLpNorm (fun x => u n x - U x) 2 μ :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
  have hz : Tendsto (fun _ : ℕ => eLpNorm (⇑U) 2 (μ.restrict Kᶜ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall hbound)
  have hnorm : eLpNorm (⇑U) 2 (μ.restrict Kᶜ) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hz
  exact (ae_restrict_iff' hK.compl).1
    ((eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hnorm)

/-- A continuous map from a first-countable space retains a support property
verified on a genuine dense parameterization. No smooth approximation of an
operator image is assumed. -/
theorem ae_zero_off_of_dense {S X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {K : Set α} (hK : MeasurableSet K)
    (e : S → X) (he : DenseRange e) (Q : X → Lp F 2 μ) (hQ : Continuous Q)
    (hs : ∀ s, ∀ᵐ x ∂μ, x ∉ K → Q (e s) x = 0) (u : X) :
    ∀ᵐ x ∂μ, x ∉ K → Q u x = 0 := by
  classical
  obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.mp (he u)
  choose s hs' using hz
  have hslim : Tendsto (fun n => e (s n)) atTop (𝓝 u) := by
    simpa only [hs'] using ht
  exact ae_zero_off_of_tendsto_Lp hK (fun n => Q (e (s n))) (Q u)
    ((hQ.tendsto u).comp hslim) (fun n => hs (s n))

end Smoothability.DiracWeakCutoff

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeContinuity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeCluster

/-! # All-scales transfer from isolated *measured model* observations

The compactness and classification input allows different neighboring
subsequences to converge to different measured flows. A genuine weak
tangent at a single sequence with an isolated observed value forces
that same observation at every blow-down scale. This is a scalar version
of BCDMZ Proposition 3.2 on an averaged negative-time slab.
-/
open Set Filter MeasureTheory Bamler MetricFlow
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u

private def positiveScaleParameter (s : ℝ) : Ioi (0 : ℝ) :=
  ⟨max s 1, (show (0:ℝ) < 1 by norm_num).trans_le (le_max_right ..)⟩

private theorem continuous_positiveScaleParameter : Continuous positiveScaleParameter := by
  apply Continuous.subtype_mk
  exact continuous_id.max continuous_const

/-- Compactness into a class of measured models plus isolation of one
model *value* implies convergence of the true intrinsic slab observation
on all reciprocal scales. Neither all-scales convergence to a cylinder
nor F-continuity of the source in a retained-time metric is an input. -/
theorem tendsto_slabProbe_of_isolated_tangent_model
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates X F)
    (hd : ∀ s x y, edist (e s x) (e s y) = edist x y)
    (t : Iio (0 : ℝ)) (p : X) (hμ : Continuous (backwardProbabilityIn e t p))
    (φ : ℝ →ᵇ ℝ) {L : ℝ≥0} (hφ : LipschitzWith L φ) (c : ℝ → ℝ) (hc : Continuous c)
    {a b T M : ℝ} (hab : a ≤ b) (hb : b < 0) (hT : 0 < T) (ha : -T ≤ a)
    (hM : 0 ≤ M) (hcM : ∀ s ∈ Ioc a b, |c s| ≤ M)
    (C : Set (MetricFlowPair.{u} (Iic (0 : ℝ))))
    (hcompact : ∀ s : ℕ → Ioi (0 : ℝ), Tendsto (fun n => (s n : ℝ)) atTop atTop →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Q ∈ C,
        F.IsTangentFlowAlong t (e t p) Q (fun n => reciprocalBlowdownScale (s (σ n))))
    (hmodel : ∀ Q ∈ C, IntegrableOn (sliceDistanceProbe Q φ c) (Ioc a b))
    {Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))} (hQ : Q₀ ∈ C)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hiso : ∀ Q ∈ C,
      dist (∫ z in Ioc a b, sliceDistanceProbe Q φ c z)
        (∫ z in Ioc a b, sliceDistanceProbe Q₀ φ c z) < ρ →
      (∫ z in Ioc a b, sliceDistanceProbe Q φ c z) =
        ∫ z in Ioc a b, sliceDistanceProbe Q₀ φ c z)
    (s₀ : ℕ → Ioi (0 : ℝ)) (hs₀ : Tendsto (fun n => (s₀ n : ℝ)) atTop atTop)
    (h₀ : F.IsTangentFlowAlong t (e t p) Q₀ (fun n => reciprocalBlowdownScale (s₀ n))) :
    Tendsto (fun s : Ioi (0 : ℝ) => ∫ z in Ioc a b,
      sliceDistanceProbe (F.rescaledPointedPair t (e t p) (reciprocalBlowdownScale s)) φ c z)
      atTop (𝓝 (∫ z in Ioc a b, sliceDistanceProbe Q₀ φ c z)) := by
  let U := fun s : Ioi (0 : ℝ) => ∫ z in Ioc a b,
    sliceDistanceProbe (F.rescaledPointedPair t (e t p) (reciprocalBlowdownScale s)) φ c z
  let V := fun Q : MetricFlowPair.{u} (Iic (0 : ℝ)) => ∫ z in Ioc a b, sliceDistanceProbe Q φ c z
  let f := U ∘ positiveScaleParameter
  have hdom : Ioc a b ⊆ Icc (-T) 0 := fun _ hz => ⟨ha.trans hz.1.le, hz.2.trans hb.le⟩
  have hseq (s : ℕ → Ioi (0 : ℝ)) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (hQC : Q ∈ C)
      (hq : F.IsTangentFlowAlong t (e t p) Q (fun n => reciprocalBlowdownScale (s n))) :
      Tendsto (U ∘ s) atTop (𝓝 (V Q)) :=
    tendsto_slabDistanceProbe_of_isTangentFlowAlong hq hT measurableSet_Ioc hdom φ hφ c hM hcM
      (fun n => integrableOn_reciprocal_sliceDistanceProbe e hd t p hμ φ c hc (s n) hb)
      (hmodel Q hQC)
  have hcont : Continuous f :=
    (continuous_reciprocal_slabDistanceProbe e hd t p hμ φ c hc hab hb).comp
      continuous_positiveScaleParameter
  have hfloor (s : ℝ) (hs : 1 ≤ s) : (positiveScaleParameter s : ℝ) = s := max_eq_left hs
  have h₀' : Tendsto (f ∘ fun n => (s₀ n : ℝ)) atTop (𝓝 (V Q₀)) := by
    apply (hseq s₀ Q₀ hQ h₀).congr'
    filter_upwards [hs₀.eventually_ge_atTop 1] with n hn
    exact congrArg U (Subtype.ext (hfloor _ hn).symm)
  have hcluster := h₀'.mapClusterPt.of_comp hs₀
  have hall : Tendsto f atTop (𝓝 (V Q₀)) := by
    apply tendsto_scale_probe_of_isolated_cluster hcont.continuousOn hcluster hρ
    intro y hy hyd
    obtain ⟨r, hyr, hr⟩ := hy.exists_seq_tendsto
    let s := positiveScaleParameter ∘ r
    have hs : Tendsto (fun n => (s n : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n => le_max_left (r n) 1) hr
    obtain ⟨σ, hσ, Q, hQC, hq⟩ := hcompact s hs
    have hval : y = V Q := tendsto_nhds_unique (hyr.comp hσ.tendsto_atTop)
      (hseq (s ∘ σ) Q hQC hq)
    have hnear : dist (V Q) (V Q₀) < ρ := hval ▸ hyd
    exact hval.trans (hiso Q hQC hnear)
  have hcoe : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    exact (eventually_ge_atTop (positiveScaleParameter a)).mono fun s hs =>
      (le_max_left a 1).trans hs
  apply (hall.comp hcoe).congr'
  filter_upwards [hcoe.eventually_ge_atTop 1] with s hs
  exact congrArg U (Subtype.ext (hfloor _ hs))

end
end BryantBlueprint.SphericalEnd

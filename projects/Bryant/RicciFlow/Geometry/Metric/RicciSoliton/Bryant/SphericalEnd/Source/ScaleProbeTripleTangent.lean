/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeSlab
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeTripleComparison

/-! # Weak tangent-flow convergence detects three-point distance observations

This is an implication of the empty-retained-set tangent predicate itself.
Boundedness is proved for the intrinsic observations. Time integrability
is explicit since an unrestricted abstract metric flow does not come with a
space-time measurable field of metrics. In stationary geometric coordinates
it follows from continuous dependence of the backward probability.
-/
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace BryantBlueprint.SphericalEnd
noncomputable section
open Bamler MetricFlow
universe u v

/-- Average the three-point estimate, allowing both absent times and exceptional times. -/
theorem abs_slabIntegral_triple_sub_le_of_admissibleComparison
    {ι : Type*} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A J K : Set ℝ}
    {C : Correspondence.{u, v} F A} {i j : ι}
    {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow}
    {r v M : ℝ} (D : C.AdmissibleComparison i j μ ν J r)
    (hK : MeasurableSet K) (hKf : volume K < ∞) (hv : 0 ≤ v)
    (habsent : volume (K \ A) ≤ ENNReal.ofReal v)
    (φ : Triple ℝ →ᵇ ℝ) {L : ℝ≥0} (hφ : LipschitzWith L φ) (c : ℝ → ℝ)
    (hM : 0 ≤ M) (hc : ∀ t ∈ K, |c t| ≤ M) {f g : ℝ → ℝ}
    (hf : IntegrableOn f K) (hg : IntegrableOn g K)
    (hfB : ∀ t ∈ K, |f t| ≤ ‖φ‖) (hgB : ∀ t ∈ K, |g t| ≤ ‖φ‖)
    (hleft : ∀ (t : (A \ D.exceptional : Set ℝ)), (t : ℝ) ∈ K →
      f t = tripleDistanceProbe φ (c t) (μ.probability (C.leftTime i j (D.commonTime t))))
    (hright : ∀ (t : (A \ D.exceptional : Set ℝ)), (t : ℝ) ∈ K →
      g t = tripleDistanceProbe φ (c t) (ν.probability (C.rightTime i j (D.commonTime t)))) :
    |(∫ t in K, f t) - ∫ t in K, g t| ≤
      (3 * (L : ℝ) * M * r) * volume.real K + (2 * ‖φ‖) * (v + r ^ 2) := by
  let E := (K \ A) ∪ D.exceptional
  have hvol : volume E ≤ ENNReal.ofReal (v + r ^ 2) := by
    rw [ENNReal.ofReal_add hv (sq_nonneg _)]
    exact (measure_union_le _ _).trans (add_le_add habsent D.volume_le)
  apply abs_slabIntegral_sub_le_of_outer_budget hK hKf (by positivity)
      (by have := D.positive; positivity) (by positivity) hvol hf hg
  · exact fun t ht => (abs_sub _ _).trans (by linarith [hfB t ht, hgB t ht])
  · intro t ht hE
    have hA : t ∈ A := by
      by_contra hn
      exact hE (Or.inl ⟨ht, hn⟩)
    let s : (A \ D.exceptional : Set ℝ) := ⟨t, hA, fun he => hE (Or.inr he)⟩
    rw [hleft s ht, hright s ht]
    apply (abs_tripleDistanceProbe_sub_le_of_admissibleComparison D s φ hφ (c t)).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc t ht) (by positivity)) D.positive.le


/-- Extend a measured slice's distance observation by zero at missing times. -/
def sliceTripleDistanceProbe {I : Set ℝ} (P : MetricFlowPair.{u} I)
    (φ : Triple ℝ →ᵇ ℝ) (c : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if ht : t ∈ P.times then
    tripleDistanceProbe φ (c t) (P.conjugate.probability ⟨t, ht⟩) else 0

theorem abs_sliceTripleDistanceProbe_le {I : Set ℝ} (P : MetricFlowPair.{u} I)
    (φ : Triple ℝ →ᵇ ℝ) (c : ℝ → ℝ) (t : ℝ) : |sliceTripleDistanceProbe P φ c t| ≤ ‖φ‖ := by
  classical
  by_cases ht : t ∈ P.times
  · simpa [sliceTripleDistanceProbe, ht] using
      abs_tripleDistanceProbe_le φ (c t) (P.conjugate.probability ⟨t, ht⟩)
  · simp [sliceTripleDistanceProbe, ht]

/-- Integration on any finite measurable slab in the comparison window
eliminates the time exceptions in the definition of weak tangent flow.
The observation uses the actual pointed conjugate probabilities at their
actual times, including after restriction to their supports. -/
theorem tendsto_slabTripleDistanceProbe_of_isTangentFlowAlong
    {I : Set ℝ} {F : MetricFlow.{u} I} {t : I} {x : F.Slice t}
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)]
    (h : F.IsTangentFlowAlong t x Q l) {T : ℝ} (hT : 0 < T)
    {K : Set ℝ} (hK : MeasurableSet K) (hKT : K ⊆ Icc (-T) 0)
    (φ : Triple ℝ →ᵇ ℝ) {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (c : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hc : ∀ s ∈ K, |c s| ≤ M)
    (hi : ∀ n, IntegrableOn (sliceTripleDistanceProbe (F.rescaledPointedPair t x (l n)) φ c) K)
    (hQ : IntegrableOn (sliceTripleDistanceProbe Q φ c) K) :
    Tendsto (fun n => ∫ s in K, sliceTripleDistanceProbe (F.rescaledPointedPair t x (l n)) φ c s)
      atTop (𝓝 (∫ s in K, sliceTripleDistanceProbe Q φ c s)) := by
  classical
  have hKf : volume K < ∞ := (measure_mono hKT).trans_lt measure_Icc_lt_top
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let b := fun z : ℝ => (3 * (L : ℝ) * M * z) * volume.real K +
    (2 * ‖φ‖) * (z ^ 2 + z ^ 2)
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hb0 : Tendsto b (𝓝[>] 0) (𝓝 0) := by
    simpa [b] using (hb.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  obtain ⟨δ, hδ, he⟩ := (hpos.and (hb0.eventually_lt_const hε)).exists
  have hδ' : 0 < δ := hδ
  have hd := (h.2.1 T hT).eventually_lt_const (ENNReal.ofReal_pos.mpr hδ')
  have hm := (h.2.2 T hT).eventually_lt_const (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hδ'))
  filter_upwards [hd, hm] with n hn hmissing
  obtain ⟨C, r, ⟨D⟩, hr⟩ := (MetricFlowPair.fDistance_lt_iff_comparison _ _ _).mp hn
  have hrδ := (ENNReal.ofReal_lt_ofReal_iff hδ').mp hr
  have habsent : volume (K \ tangentWindow I t (l n) T) ≤ ENNReal.ofReal (δ ^ 2) :=
    (measure_mono (sdiff_subset_sdiff_left hKT)).trans hmissing.le
  have H := abs_slabIntegral_triple_sub_le_of_admissibleComparison D hK hKf
    (sq_nonneg δ) habsent φ hφ c hM hc (hi n) hQ
    (fun z _ => abs_sliceTripleDistanceProbe_le _ φ c z)
    (fun z _ => abs_sliceTripleDistanceProbe_le _ φ c z)
  have hh := H (fun s _ => by
      have ht := (C.leftTime false true (D.commonTime s)).property.2
      simp only [sliceTripleDistanceProbe, dite_eq_left ht]
      rfl) (fun s _ => by
      have ht := (C.rightTime false true (D.commonTime s)).property.2
      simp only [sliceTripleDistanceProbe, dite_eq_left ht]
      rfl)
  apply lt_of_le_of_lt hh
  apply lt_of_le_of_lt _ he
  dsimp [b]
  have hrp := D.positive.le
  gcongr

end
end BryantBlueprint.SphericalEnd

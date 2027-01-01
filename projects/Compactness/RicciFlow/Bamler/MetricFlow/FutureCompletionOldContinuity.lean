/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FutureCompletionMean
import RicciFlow.Bamler.MetricFlow.FutureContinuityRestrict
import RicciFlow.Bamler.MetricFlow.PairPrescribedMeanRepresentative
import RicciFlow.Bamler.MetricFlow.TimeContinuityCountable
import RicciFlow.MeasureTheory.Measure.ConullRightLimitTop
import Mathlib.Topology.Algebra.Module.Cardinality
/-!
# Continuity of a future completion at the old times

Journal Definition 4.15 only demands future continuity of a future completion `C` of a
metric flow `F` over `L` at the NEWLY added times (`Bamler.MetricFlow.FutureCompletion`). At an
old time `t ∈ L` the completed flow can see new times approaching `t`. We prove that
nothing is lost or gained there: for EVERY future completion and EVERY old time,

* `C.flow` is time continuous at `t` exactly when `F` is (Definition 4.7);
* likewise for future continuity and for past continuity at `t`;
* consequently `C.flow` is future continuous at every time exactly when `F` is future
  continuous at every time.

No hypothesis beyond the completion structure is needed: no concentration of `F` (the
completion's own finite concentration constant is used), no finite variance of any
distinguished flow, and no assumption that `t` is or is not a right accumulation point of
old times. The proof extends a tested conjugate flow backward to all old times below its
domain (`Bamler.MetricFlow.ConjugateHeatFlow.extendCofinal`); old-time continuity then
controls the old times, and future continuity at each new time `s`, tested on old times
approaching `s` from the right, controls the new times.

Time continuity is also shown invariant under flow isometries, every flow is future
continuous at a greatest time and past continuous at a least time, and at a least time time
continuity is future continuity.

The pair corollary
`Bamler.MetricFlowPair.exists_futureContinuous_representative_of_continuity_times` is the
representative used by journal Theorem 7.6: complete the restriction of a fully defined
H-concentrated finite-variance pair with mean `D` to the continuity times of `D` together with
the retained supremum. The result is future continuous at EVERY time, agrees with the original
pair there, and is time continuous exactly where `D` is continuous at every time having an
earlier time. At a least time it is always time continuous, so a discontinuity of `D` at
`min I` is NOT reflected by the future-continuous representative; this is exactly why its
time continuity characterization excludes a least time.
-/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace Topology
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow
universe u
variable {I : Set ℝ}

namespace FlowIsometry
variable {F G : MetricFlow.{u} I}

private theorem isTimeContinuousAt_of (φ : FlowIsometry F G) (t : I)
    (h : F.IsTimeContinuousAt t) : G.IsTimeContinuousAt t := by
  intro J hJI h₀ μ hfin
  let ψ := (φ.restrict hJI).symm
  let ν := ψ.mapConjugateHeatFlow μ
  have hp (s : J) : (ν.probability s : Measure ((F.restrict hJI).Slice s)) =
      (μ.probability s : Measure ((G.restrict hJI).Slice s)).map (ψ.slice s) :=
    ψ.mapConjugateHeatFlow_probability μ s
  have hvar (s : J) : metricVariance (ν.probability s : Measure ((F.restrict hJI).Slice s))
      (ν.probability s) = metricVariance (μ.probability s : Measure ((G.restrict hJI).Slice s))
      (μ.probability s) := by
    rw [hp]
    exact metricVariance_map_isometry _ _ (ψ.slice s).isometry
  have hmean (s : J) : metricMeanDistance
      (ν.probability s : Measure ((F.restrict hJI).Slice s)) (ν.probability s) =
      metricMeanDistance (μ.probability s : Measure ((G.restrict hJI).Slice s))
      (μ.probability s) := by
    rw [hp]
    exact metricMeanDistance_map_isometry _ _ (ψ.slice s).isometry
  have hc := h J hJI h₀ ν (fun s => (hvar s).trans_ne (hfin s))
  simpa only [hmean] using hc

/-- Time continuity at a time is invariant under flow isometries. -/
theorem isTimeContinuousAt_iff (φ : FlowIsometry F G) (t : I) :
    F.IsTimeContinuousAt t ↔ G.IsTimeContinuousAt t :=
  ⟨φ.isTimeContinuousAt_of t, φ.symm.isTimeContinuousAt_of t⟩

/-- Future continuity at a time is invariant under flow isometries. -/
theorem isFutureContinuousAt_iff (φ : FlowIsometry F G) (t : I) :
    F.IsFutureContinuousAt t ↔ G.IsFutureContinuousAt t :=
  (φ.restrict (show I ∩ Ici (t : ℝ) ⊆ I from inter_subset_left)).isTimeContinuousAt_iff
    ⟨t, t.2, mem_Ici.mpr le_rfl⟩

/-- Past continuity at a time is invariant under flow isometries. -/
theorem isPastContinuousAt_iff (φ : FlowIsometry F G) (t : I) :
    F.IsPastContinuousAt t ↔ G.IsPastContinuousAt t :=
  (φ.restrict (show I ∩ Iic (t : ℝ) ⊆ I from inter_subset_left)).isTimeContinuousAt_iff
    ⟨t, t.2, mem_Iic.mpr le_rfl⟩
end FlowIsometry

private theorem continuousAt_of_forall_val_eq {J : Set ℝ} (f : J → ℝ) (t : J)
    (h : ∀ x : J, (x : ℝ) = t) : ContinuousAt f t := by
  have hf : f = fun _ => f t := funext fun x => congrArg f (Subtype.ext (h x))
  rw [hf]
  exact continuousAt_const

/-- At a greatest time every metric flow is future continuous: its future is a point. -/
theorem isFutureContinuousAt_of_greatest (F : MetricFlow.{u} I) (t : I)
    (ht : ∀ s : I, s ≤ t) : F.IsFutureContinuousAt t := by
  intro J hJ h₀ μ _
  apply continuousAt_of_forall_val_eq
  intro x
  exact le_antisymm (show (x : ℝ) ≤ t from ht ⟨x, (hJ x.2).1⟩) (hJ x.2).2

/-- At a least time every metric flow is past continuous: its past is a point. -/
theorem isPastContinuousAt_of_least (F : MetricFlow.{u} I) (t : I)
    (ht : ∀ s : I, t ≤ s) : F.IsPastContinuousAt t := by
  intro J hJ h₀ μ _
  apply continuousAt_of_forall_val_eq
  intro x
  exact le_antisymm (hJ x.2).2 (show (t : ℝ) ≤ x from ht ⟨x, (hJ x.2).1⟩)

/-- At a least time, time continuity is exactly future continuity. -/
theorem isTimeContinuousAt_iff_isFutureContinuousAt_of_least (F : MetricFlow.{u} I) (t : I)
    (ht : ∀ s : I, t ≤ s) : F.IsTimeContinuousAt t ↔ F.IsFutureContinuousAt t :=
  ⟨IsTimeContinuousAt.future F t, fun h =>
    (isTimeContinuousAt_iff_past_future F t).mpr ⟨isPastContinuousAt_of_least F t ht, h⟩⟩

namespace FutureCompletion
variable {L : Set ℝ} {F : MetricFlow.{u} L}

/-- The core estimate. Inside an order-connected window `S` containing an old time `t`,
continuity of the completed flow along tested subsets of OLD times gives continuity along
all tested subsets of completed times. -/
private theorem continuousAt_meanDistance_of_old (C : FutureCompletion F) {S : Set ℝ}
    (hS : S.OrdConnected) (t : L)
    (hold : ∀ (K : Set ℝ) (hK : K ⊆ rightLimitClosure L), K ⊆ L → K ⊆ S →
      ∀ h₀ : (t : ℝ) ∈ K, ∀ ν : (C.flow.restrict hK).ConjugateHeatFlow,
        (∀ s, ν.variance s ≠ ∞) → ContinuousAt ν.meanDistance ⟨t, h₀⟩)
    (J : Set ℝ) (hJ : J ⊆ rightLimitClosure L) (hJS : J ⊆ S) (h₀ : (t : ℝ) ∈ J)
    (μ : (C.flow.restrict hJ).ConjugateHeatFlow) (hfin : ∀ s, μ.variance s ≠ ∞) :
    ContinuousAt μ.meanDistance ⟨t, h₀⟩ := by
  classical
  -- Enlarge the tested domain by every old time of `S` below some tested time.
  let J' : Set ℝ := J ∪ {u | u ∈ L ∧ u ∈ S ∧ ∃ j ∈ J, u ≤ j}
  have hJJ' : J ⊆ J' := subset_union_left
  have hJ'L : J' ⊆ rightLimitClosure L :=
    union_subset hJ (fun u hu => subset_rightLimitClosure L hu.1)
  have hJ'S : J' ⊆ S := union_subset hJS (fun u hu => hu.2.1)
  have hcof : ∀ s : J', ∃ j : J, (s : ℝ) ≤ j := by
    rintro ⟨s, hs | ⟨_, _, j, hj, hsj⟩⟩
    · exact ⟨⟨s, hs⟩, le_rfl⟩
    · exact ⟨⟨j, hj⟩, hsj⟩
  let G := C.flow.restrict hJ'L
  have hG : G.IsHConcentrated C.concentrationConstant := C.concentrated.restrict C.flow hJ'L
  let μ' : G.ConjugateHeatFlow := ConjugateHeatFlow.extendCofinal G hJJ' hcof μ
  have hres : μ'.restrict G hJJ' = μ := ConjugateHeatFlow.extendCofinal_restrict _ _ _ _
  have hprob (s : J) : μ'.probability ⟨s, hJJ' s.2⟩ = μ.probability s :=
    congrArg (fun ν : (G.restrict hJJ').ConjugateHeatFlow => ν.probability s) hres
  let m' : J' → ℝ := μ'.meanDistance
  have hm (s : J) : μ.meanDistance s = m' ⟨s, hJJ' s.2⟩ := by
    simp only [m']
    unfold ConjugateHeatFlow.meanDistance
    rw [hprob]
    rfl
  have hfin' (s : J') : μ'.variance s ≠ ∞ := by
    obtain ⟨j, hsj⟩ := hcof s
    have h := G.variance_le hG μ' μ' s ⟨j, hJJ' j.2⟩ hsj
    have hj : metricVariance (μ'.probability ⟨j, hJJ' j.2⟩ : Measure (G.Slice ⟨j, hJJ' j.2⟩))
        (μ'.probability ⟨j, hJJ' j.2⟩) = μ.variance j := by
      rw [hprob]
      rfl
    rw [hj] at h
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin j, ENNReal.ofReal_ne_top⟩) h
  have ht' : (t : ℝ) ∈ J' := hJJ' h₀
  -- Continuity along old times.
  have hi : ∀ ε > 0, ∃ δ > 0, ∀ (u : ℝ) (hu : u ∈ J'), u ∈ L → |u - t| < δ →
      |m' ⟨u, hu⟩ - m' ⟨t, ht'⟩| < ε := by
    intro ε hε
    let K : Set ℝ := {u | u ∈ J' ∧ u ∈ L}
    have hKJ' : K ⊆ J' := fun u hu => hu.1
    have hK : K ⊆ rightLimitClosure L := hKJ'.trans hJ'L
    have htK : (t : ℝ) ∈ K := ⟨ht', t.2⟩
    let ν : (C.flow.restrict hK).ConjugateHeatFlow := μ'.restrict G hKJ'
    have hc := hold K hK (fun u hu => hu.2) (hKJ'.trans hJ'S) htK ν
      (fun s => hfin' ⟨s, hKJ' s.2⟩)
    obtain ⟨δ, hδ, hgood⟩ := Metric.continuousAt_iff.mp hc ε hε
    refine ⟨δ, hδ, fun u hu huL hut => ?_⟩
    have h := @hgood ⟨u, hu, huL⟩ (by rw [Subtype.dist_eq]; exact hut)
    rw [Real.dist_eq] at h
    exact h
  -- Continuity from the future at every new time.
  have hii : ∀ (s : ℝ) (hs : s ∈ J'), s ∉ L → ∀ ε > 0, ∃ η > 0, ∀ (u : ℝ) (hu : u ∈ J'),
      s ≤ u → u - s < η → |m' ⟨u, hu⟩ - m' ⟨s, hs⟩| < ε := by
    intro s hs hsL ε hε
    have hfc := C.futureContinuous ⟨s, hJ'L hs⟩ hsL
    let K : Set ℝ := {u | u ∈ J' ∧ s ≤ u}
    have hKJ' : K ⊆ J' := fun u hu => hu.1
    have hK : K ⊆ rightLimitClosure L ∩ Ici s := fun u hu => ⟨hJ'L hu.1, hu.2⟩
    have hsK : s ∈ K := ⟨hs, le_rfl⟩
    let ν : ((C.flow.restrict (show rightLimitClosure L ∩ Ici s ⊆ rightLimitClosure L from
      inter_subset_left)).restrict hK).ConjugateHeatFlow := μ'.restrict G hKJ'
    have hc := hfc K hK hsK ν (fun r => hfin' ⟨r, hKJ' r.2⟩)
    obtain ⟨η, hη, hgood⟩ := Metric.continuousAt_iff.mp hc ε hε
    refine ⟨η, hη, fun u hu hsu hus => ?_⟩
    have h := @hgood ⟨u, hu, hsu⟩ (by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsu)]
      exact hus)
    rw [Real.dist_eq] at h
    exact h
  -- Points of `J'` above `t` and close to it lie below a tested time.
  obtain ⟨R, hR, hRgood⟩ : ∃ R > 0, ∀ s ∈ J', (t : ℝ) < s → s < t + R → ∃ j ∈ J, s < j := by
    by_cases hex : ∃ j ∈ J, (t : ℝ) < j
    · obtain ⟨j₀, hj₀, htj₀⟩ := hex
      exact ⟨j₀ - t, sub_pos.mpr htj₀, fun s _ _ hs => ⟨j₀, hj₀, by linarith⟩⟩
    · refine ⟨1, one_pos, fun s hs hts _ => ?_⟩
      obtain ⟨j, hsj⟩ := hcof ⟨s, hs⟩
      exact absurd ⟨j, j.2, hts.trans_le hsj⟩ hex
  have hcont : ContinuousAt m' ⟨t, ht'⟩ := by
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := hi (ε / 2) (half_pos hε)
    refine ⟨min δ₁ R, lt_min hδ₁ hR, fun {x} hx => ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at hx
    rw [Real.dist_eq]
    have hxδ₁ : |(x : ℝ) - t| < δ₁ := hx.trans_le (min_le_left _ _)
    by_cases hxL : (x : ℝ) ∈ L
    · exact (h1 x x.2 hxL hxδ₁).trans (half_lt_self hε)
    · obtain ⟨η, hη, h2⟩ := hii x x.2 hxL (ε / 2) (half_pos hε)
      have hxt : (x : ℝ) ≠ t := fun h => hxL (h ▸ t.2)
      -- An old time of `J'` just to the right of `x`, still within `δ₁` of `t`.
      obtain ⟨v, hvJ', hvL, hxv, hvx, hvt⟩ : ∃ v ∈ J', v ∈ L ∧ (x : ℝ) ≤ v ∧ v - x < η ∧
          |v - t| < min δ₁ R := by
        rcases lt_or_gt_of_ne hxt with hlt | hgt
        · obtain ⟨v, hvL, hxv, hvlt⟩ := mem_rightLimitClosure_iff.mp (hJ'L x.2)
            (min η ((t : ℝ) - x)) (lt_min hη (sub_pos.mpr hlt))
          have hvt : v ≤ t := by linarith [min_le_right η ((t : ℝ) - x)]
          have hvS : v ∈ S := hS.out (hJ'S x.2) (hJS h₀) ⟨hxv, hvt⟩
          refine ⟨v, Or.inr ⟨hvL, hvS, t, h₀, hvt⟩, hvL, hxv,
            by linarith [min_le_left η ((t : ℝ) - x)], ?_⟩
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvt)]
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hx
          linarith
        · rw [abs_of_pos (sub_pos.mpr hgt)] at hx
          obtain ⟨j, hj, hxj⟩ := hRgood x x.2 hgt (by linarith [min_le_right δ₁ R])
          have hρ : 0 < min η (min ((j : ℝ) - x) (t + min δ₁ R - x)) :=
            lt_min hη (lt_min (sub_pos.mpr hxj) (by linarith))
          obtain ⟨v, hvL, hxv, hvlt⟩ := mem_rightLimitClosure_iff.mp (hJ'L x.2) _ hρ
          have hvj : v ≤ j := by
            linarith [min_le_left ((j : ℝ) - x) (t + min δ₁ R - x),
              min_le_right η (min ((j : ℝ) - x) (t + min δ₁ R - x))]
          have hvS : v ∈ S := hS.out (hJS h₀) (hJS hj) ⟨by linarith, hvj⟩
          refine ⟨v, Or.inr ⟨hvL, hvS, j, hj, hvj⟩, hvL, hxv,
            by linarith [min_le_left η (min ((j : ℝ) - x) (t + min δ₁ R - x))], ?_⟩
          rw [abs_of_pos (by linarith)]
          linarith [min_le_right ((j : ℝ) - x) (t + min δ₁ R - x),
            min_le_right η (min ((j : ℝ) - x) (t + min δ₁ R - x))]
      have e1 := h2 v hvJ' hxv hvx
      have e2 := h1 v hvJ' hvL (hvt.trans_le (min_le_left _ _))
      calc |m' x - m' ⟨t, ht'⟩| = |(m' x - m' ⟨v, hvJ'⟩) + (m' ⟨v, hvJ'⟩ - m' ⟨t, ht'⟩)| := by
            ring_nf
        _ ≤ |m' x - m' ⟨v, hvJ'⟩| + |m' ⟨v, hvJ'⟩ - m' ⟨t, ht'⟩| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := by
            rw [abs_sub_comm] at e1
            exact add_lt_add e1 e2
        _ = ε := add_halves ε
  have hfun : μ.meanDistance = m' ∘ inclusion hJJ' := funext hm
  rw [hfun]
  exact hcont.comp (continuous_inclusion hJJ').continuousAt

/-- At an old time, the completed flow is time continuous exactly when the original flow
is. No concentration, variance or accumulation hypothesis is needed. -/
theorem isTimeContinuousAt_old_iff (C : FutureCompletion F) (t : L) :
    C.flow.IsTimeContinuousAt ⟨t, subset_rightLimitClosure L t.2⟩ ↔ F.IsTimeContinuousAt t := by
  rw [C.embedding.isTimeContinuousAt_iff t]
  constructor
  · exact IsTimeContinuousAt.restrict C.flow (subset_rightLimitClosure L) t
  · intro h J hJ h₀ μ hfin
    exact C.continuousAt_meanDistance_of_old ordConnected_univ t
      (fun K _ hKL _ h₀ ν hν => h K hKL h₀ ν hν) J hJ (subset_univ _) h₀ μ hfin

/-- At an old time, the completed flow is future continuous exactly when the original flow
is. No concentration, variance or accumulation hypothesis is needed. -/
theorem isFutureContinuousAt_old_iff (C : FutureCompletion F) (t : L) :
    C.flow.IsFutureContinuousAt ⟨t, subset_rightLimitClosure L t.2⟩ ↔
      F.IsFutureContinuousAt t := by
  rw [C.embedding.isFutureContinuousAt_iff t]
  constructor
  · exact IsFutureContinuousAt.restrict C.flow (subset_rightLimitClosure L) t
  · intro h J hJ h₀ μ hfin
    exact C.continuousAt_meanDistance_of_old ordConnected_Ici t
      (fun K _ hKL hKS h₀ ν hν => h K (fun x hx => ⟨hKL hx, hKS hx⟩) h₀ ν hν)
      J (fun x hx => (hJ hx).1) (fun x hx => (hJ hx).2) h₀ μ hfin

/-- At an old time, the completed flow is past continuous exactly when the original flow
is. No concentration, variance or accumulation hypothesis is needed. -/
theorem isPastContinuousAt_old_iff (C : FutureCompletion F) (t : L) :
    C.flow.IsPastContinuousAt ⟨t, subset_rightLimitClosure L t.2⟩ ↔
      F.IsPastContinuousAt t := by
  rw [C.embedding.isPastContinuousAt_iff t]
  constructor
  · exact IsPastContinuousAt.restrict C.flow (subset_rightLimitClosure L) t
  · intro h J hJ h₀ μ hfin
    exact C.continuousAt_meanDistance_of_old ordConnected_Iic t
      (fun K _ hKL hKS h₀ ν hν => h K (fun x hx => ⟨hKL hx, hKS hx⟩) h₀ ν hν)
      J (fun x hx => (hJ hx).1) (fun x hx => (hJ hx).2) h₀ μ hfin

/-- A future completion is future continuous at every time exactly when the original flow
is future continuous at every time. -/
theorem isFutureContinuous_iff (C : FutureCompletion F) :
    C.flow.IsFutureContinuous ↔ F.IsFutureContinuous := by
  constructor
  · intro h t
    exact (C.isFutureContinuousAt_old_iff t).mp (h _)
  · intro h s
    by_cases hs : (s : ℝ) ∈ L
    · exact (C.isFutureContinuousAt_old_iff ⟨s, hs⟩).mpr (h _)
    · exact C.futureContinuous s hs
end FutureCompletion
end Bamler.MetricFlow

namespace Bamler.MetricFlowPair
open MetricFlow
universe u

/-- A real function with the one-sided square-root modulus, agreeing with `m` on a set `A`
that approaches every point from the left and every point outside `A` from the right, is
continuous wherever `m` is, at every time having an earlier time. -/
private theorem continuousAt_of_eq_on_two_sided_dense {I A : Set ℝ} {D m : I → ℝ} {H : ℝ}
    (hmod : ∀ s u : I, s ≤ u → D s ≤ D u + Real.sqrt (H * ((u : ℝ) - s)))
    (hAm : ∀ s : I, (s : ℝ) ∈ A → m s = D s)
    (hbelow : ∀ s x : I, x < s → ∀ ε > 0,
      ∃ a : I, (a : ℝ) ∈ A ∧ (s : ℝ) - ε < a ∧ (a : ℝ) < s)
    (habove : ∀ s : I, (s : ℝ) ∉ A → ∀ ε > 0,
      ∃ a : I, (a : ℝ) ∈ A ∧ (s : ℝ) < a ∧ (a : ℝ) < s + ε)
    {t x₀ : I} (hx₀ : x₀ < t) (hm : ContinuousAt m t) : ContinuousAt D t := by
  rw [Metric.continuousAt_iff] at hm ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := hm (ε / 4) (by positivity)
  have hsq : ContinuousAt (fun η : ℝ => Real.sqrt (H * η)) 0 :=
    (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousAt
  obtain ⟨η₀, hη₀, h2⟩ := Metric.continuousAt_iff.mp hsq (ε / 4) (by positivity)
  have hsmall : ∀ η : ℝ, 0 ≤ η → η < η₀ → Real.sqrt (H * η) < ε / 4 := by
    intro η hη0 hη
    have h := @h2 η (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hη0]; exact hη)
    rw [Real.dist_eq, mul_zero, Real.sqrt_zero, sub_zero,
      abs_of_nonneg (Real.sqrt_nonneg _)] at h
    exact h
  have hx₀t : (x₀ : ℝ) < t := hx₀
  let δ := min (min δ₁ η₀) ((t : ℝ) - x₀) / 2
  have hδpos : 0 < δ := by
    have := sub_pos.mpr hx₀t
    positivity
  have hδle : δ ≤ min (min δ₁ η₀) ((t : ℝ) - x₀) / 2 := le_rfl
  have hδ1 : δ < δ₁ := by
    have := min_le_left (min δ₁ η₀) ((t : ℝ) - x₀)
    have := min_le_left δ₁ η₀
    linarith
  have hδη : δ < η₀ := by
    have := min_le_left (min δ₁ η₀) ((t : ℝ) - x₀)
    have := min_le_right δ₁ η₀
    linarith
  have hδx : δ < (t : ℝ) - x₀ := by
    have := min_le_right (min δ₁ η₀) ((t : ℝ) - x₀)
    linarith
  have hnear : ∀ a : I, |(a : ℝ) - t| < δ₁ → |m a - m t| < ε / 4 := by
    intro a ha
    have h := @h1 a (by rw [Subtype.dist_eq, Real.dist_eq]; exact ha)
    rwa [Real.dist_eq] at h
  have key : ∀ s : I, |(s : ℝ) - t| < δ → |D s - m t| < ε / 2 := by
    intro s hs
    by_cases hsA : (s : ℝ) ∈ A
    · rw [← hAm s hsA]
      linarith [hnear s (hs.trans hδ1)]
    · have hρ : 0 < δ - |(s : ℝ) - t| := sub_pos.mpr hs
      obtain ⟨a, haA, hsa, has⟩ := habove s hsA _ hρ
      have hat : |(a : ℝ) - t| < δ₁ := by
        have h := abs_sub_le (a : ℝ) s t
        rw [abs_of_pos (sub_pos.mpr hsa)] at h
        linarith
      have hma := hnear a hat
      rw [hAm a haA] at hma
      have hup := hmod s a hsa.le
      have hsq1 := hsmall ((a : ℝ) - s) (sub_nonneg.mpr hsa.le)
        (by linarith [abs_nonneg ((s : ℝ) - t)])
      have hx₀s : x₀ < s := by
        change (x₀ : ℝ) < s
        linarith [(abs_lt.mp hs).1]
      obtain ⟨b, hbA, hsb, hbs⟩ := hbelow s x₀ hx₀s _ hρ
      have hbt : |(b : ℝ) - t| < δ₁ := by
        have h := abs_sub_le (b : ℝ) s t
        rw [abs_sub_comm (b : ℝ) s, abs_of_pos (sub_pos.mpr hbs)] at h
        linarith
      have hmb := hnear b hbt
      rw [hAm b hbA] at hmb
      have hlow := hmod b s hbs.le
      have hsq2 := hsmall ((s : ℝ) - b) (sub_nonneg.mpr hbs.le)
        (by linarith [abs_nonneg ((s : ℝ) - t)])
      rw [abs_lt] at hma hmb ⊢
      constructor <;> linarith [hma.1, hma.2, hmb.1, hmb.2]
  refine ⟨δ, hδpos, fun {s} hs => ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq] at hs
  rw [Real.dist_eq]
  have k1 := key s hs
  have k2 := key t (by rw [sub_self, abs_zero]; exact hδpos)
  rw [abs_lt] at k1 k2 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

/-- The future-continuous representative needed by journal Theorem 7.6.

Let `Q` be an actual H-concentrated pair, defined at every time of an interval `I` bounded
above, with finite variances and real mean distance `D`. Restrict `Q` to the retained set
`A` of continuity times of `D` together with `sSup I` when it belongs to `I`, and fill all
other times by the actual future completion. The resulting pair `R`:

* is defined at every time of `I`, keeps the SAME `H` and has finite variances;
* is future continuous at EVERY time (old times by
  `Bamler.MetricFlow.FutureCompletion.isFutureContinuousAt_old_iff`, new times by Definition
  4.15, the retained supremum trivially);
* has mean exactly `D` on `A`, and an actual probability- and kernel-preserving almost-always
  isometry from `Q` defined at every time of `A`;
* at every time having an earlier time of `I`, is time continuous exactly where `D` is
  continuous (Theorem 4.9 together with the one-sided modulus of `D`, which is derived);
* at a least time of `I` is ALWAYS time continuous. So when `D` is discontinuous at `min I`,
  the time continuity sets of `R` and `Q` differ exactly at `min I`.

The countability of the discontinuities of `D` and its modulus are derived from
H-concentration and the finite variances; they are not hypotheses. -/
theorem exists_futureContinuous_representative_of_continuity_times
    {I : Set ℝ} (Q : MetricFlowPair.{u} I) {H : NNReal} (hH : Q.flow.IsHConcentrated H)
    (hI : OrdConnected I) (hbdd : BddAbove I) (hQ : Q.times = I)
    (hfin : ∀ t, Q.conjugate.variance t ≠ ∞) (D : I → ℝ)
    (hm : ∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩) :
    ∃ R : MetricFlowPair.{u} I, R.times = I ∧ R.flow.IsHConcentrated H ∧
      (∀ t, R.conjugate.variance t ≠ ∞) ∧ R.flow.IsFutureContinuous ∧
      (∀ t : R.times, ((∃ h : (t : ℝ) ∈ I, ContinuousAt D ⟨t, h⟩) ∨ (t : ℝ) = sSup I) →
        R.conjugate.meanDistance t = D ⟨t, R.subset t.2⟩) ∧
      (∀ t : R.times, (∃ s ∈ I, s < (t : ℝ)) →
        (R.flow.IsTimeContinuousAt t ↔ ContinuousAt D ⟨t, R.subset t.2⟩)) ∧
      (∀ t : R.times, (∀ s ∈ I, (t : ℝ) ≤ s) → R.flow.IsTimeContinuousAt t) ∧
      ∃ e : Q.AEIsometry R,
        e.IsFullyDefinedOn ({t | ∃ h : t ∈ I, ContinuousAt D ⟨t, h⟩} ∪ (I ∩ {sSup I})) := by
  classical
  have hIQ : I ⊆ Q.times := hQ.symm.subset
  let toQ : I → Q.times := fun t => ⟨t, hIQ t.2⟩
  have hQc (t : I) : Q.flow.IsTimeContinuousAt (toQ t) ↔ ContinuousAt D t :=
    (Q.isTimeContinuousAt_iff_continuousAt_meanDistance hH hfin (toQ t)).trans
      (Q.continuousAt_meanDistance_iff_of_times_eq hQ D hm (toQ t))
  -- Countably many discontinuities of `D`.
  have hsupp : ∀ t : Q.times, Q.flow.sliceSupport t = univ := by
    intro t
    by_cases h : ∃ s : Q.times, t < s
    · obtain ⟨s, hs⟩ := h
      rw [← Q.conjugate.support_eq_sliceSupport Q.flow t s hs]
      exact Q.fullSupport t
    · exact Q.flow.sliceSupport_eq_univ_of_greatest t (fun s => not_lt.mp fun h' => h ⟨s, h'⟩)
  have hcQ := Q.flow.countable_not_isTimeContinuousAt_of_fullSupport hH hsupp
  let E : Set ℝ := {t | ∃ h : t ∈ I, ¬ ContinuousAt D ⟨t, h⟩}
  have hE : E.Countable := by
    apply (hcQ.image Subtype.val).mono
    rintro t ⟨h, hc⟩
    exact ⟨⟨t, hIQ h⟩, fun hq => hc ((hQc ⟨t, h⟩).mp hq), rfl⟩
  -- The retained set and its density.
  let A : Set ℝ := {t | ∃ h : t ∈ I, ContinuousAt D ⟨t, h⟩} ∪ (I ∩ {sSup I})
  have hAI : A ⊆ I := union_subset (fun _ ⟨h, _⟩ => h) inter_subset_left
  have hdiff : I \ A ⊆ E := fun t ht => ⟨ht.1, fun hc => ht.2 (Or.inl ⟨ht.1, hc⟩)⟩
  have hnull : volume (I \ A) = 0 := measure_mono_null hdiff (hE.measure_zero volume)
  have hIC : I ⊆ rightLimitClosure A :=
    hI.subset_rightLimitClosure_of_conull_of_top_retained hbdd hnull
      (fun h => Or.inr ⟨h, rfl⟩)
  have hdense : Dense Eᶜ := hE.dense_compl ℝ
  have hgood : ∀ a b : ℝ, a < b → a ∈ I → b ∈ I → ∃ c ∈ A, a < c ∧ c < b := by
    intro a b hab ha hb
    obtain ⟨c, ⟨hac, hcb⟩, hcE⟩ :=
      hdense.inter_open_nonempty (Ioo a b) isOpen_Ioo (nonempty_Ioo.mpr hab)
    have hcI : c ∈ I := hI.out ha hb ⟨hac.le, hcb.le⟩
    refine ⟨c, Or.inl ⟨hcI, ?_⟩, hac, hcb⟩
    by_contra hnc
    exact hcE ⟨hcI, hnc⟩
  have hbelow : ∀ s x : I, x < s → ∀ ε > 0,
      ∃ a : I, (a : ℝ) ∈ A ∧ (s : ℝ) - ε < a ∧ (a : ℝ) < s := by
    intro s x hxs ε hε
    have hxs' : (x : ℝ) < s := hxs
    have ha₀ : max (x : ℝ) (s - ε) ∈ I :=
      hI.out x.2 s.2 ⟨le_max_left _ _, max_le hxs'.le (by linarith)⟩
    obtain ⟨c, hcA, hc1, hc2⟩ := hgood _ s (max_lt hxs' (by linarith)) ha₀ s.2
    exact ⟨⟨c, hAI hcA⟩, hcA, lt_of_le_of_lt (le_max_right _ _) hc1, hc2⟩
  have habove : ∀ s : I, (s : ℝ) ∉ A → ∀ ε > 0,
      ∃ a : I, (a : ℝ) ∈ A ∧ (s : ℝ) < a ∧ (a : ℝ) < s + ε := by
    intro s hsA ε hε
    have hne : (s : ℝ) ≠ sSup I := fun h => hsA (Or.inr ⟨s.2, h⟩)
    have hlt : (s : ℝ) < sSup I := lt_of_le_of_ne (le_csSup hbdd s.2) hne
    obtain ⟨y, hyI, hsy⟩ := exists_lt_of_lt_csSup (⟨s, s.2⟩ : I.Nonempty) hlt
    have hb₀ : min y (s + ε) ∈ I :=
      hI.out s.2 hyI ⟨le_min hsy.le (by linarith), min_le_left _ _⟩
    obtain ⟨c, hcA, hc1, hc2⟩ := hgood s _ (lt_min hsy (by linarith)) s.2 hb₀
    exact ⟨⟨c, hAI hcA⟩, hcA, hc1, lt_of_lt_of_le hc2 (min_le_right _ _)⟩
  -- The derived one-sided modulus of `D`.
  have hmod : ∀ s u : I, s ≤ u → D s ≤ D u + Real.sqrt ((H : ℝ) * ((u : ℝ) - s)) := by
    intro s u hsu
    have h := Q.conjugate.meanDistance_le_add hH (toQ s) (toQ u) hsu (hfin (toQ u))
    rw [hm, hm] at h
    exact h
  -- The restriction to `A` and its future completion.
  have hAQ : A ⊆ Q.times := hAI.trans hIQ
  let P₀ : MetricFlowPair.{u} I :=
    { times := A
      subset := hAI
      null_compl := hnull
      flow := Q.flow.restrict hAQ
      conjugate := Q.conjugate.restrict Q.flow hAQ
      fullSupport := fun t => Q.fullSupport ⟨t, hAQ t.2⟩ }
  have hP₀H : P₀.flow.IsHConcentrated H := hH.restrict Q.flow hAQ
  have hP₀fin : ∀ t, P₀.conjugate.variance t ≠ ∞ := fun t => hfin ⟨t, hAQ t.2⟩
  obtain ⟨C, hC, -⟩ := P₀.flow.exists_futureCompletion hP₀H
  have hCH : C.flow.IsHConcentrated H := hC ▸ C.concentrated
  let R : MetricFlowPair.{u} I := P₀.futureCompletionPair C Subset.rfl hIC (by simp)
  have hRH : R.flow.IsHConcentrated H := fun s t hst x y =>
    hCH ⟨s, hIC s.2⟩ ⟨t, hIC t.2⟩ hst x y
  have hRfin (t : R.times) : R.conjugate.variance t ≠ ∞ :=
    C.extendConjugate_variance_ne_top P₀.conjugate hP₀fin ⟨t, hIC t.2⟩
  have hP₀fut : P₀.flow.IsFutureContinuous := by
    intro t
    rcases t.2 with ⟨hI', hc⟩ | ⟨hI', htop⟩
    · exact IsTimeContinuousAt.future _ t
        (IsTimeContinuousAt.restrict Q.flow hAQ t ((hQc ⟨t, hI'⟩).mpr hc))
    · apply isFutureContinuousAt_of_greatest
      intro s
      change (s : ℝ) ≤ t
      rw [mem_singleton_iff.mp htop]
      exact le_csSup hbdd (hAI s.2)
  have hRfut : R.flow.IsFutureContinuous := fun t =>
    IsFutureContinuousAt.restrict C.flow hIC t (C.isFutureContinuous_iff.mpr hP₀fut _)
  have hRmA (t : R.times) (htA : (t : ℝ) ∈ A) :
      R.conjugate.meanDistance t = D ⟨t, R.subset t.2⟩ :=
    (C.extendConjugate_meanDistance_old P₀.conjugate ⟨t, htA⟩).trans (hm ⟨t, hAQ htA⟩)
  have hRiff (t : R.times) :
      R.flow.IsTimeContinuousAt t ↔ ContinuousAt R.conjugate.meanDistance t :=
    R.isTimeContinuousAt_iff_continuousAt_meanDistance hRH hRfin t
  let e₀ := P₀.futureCompletionPairIsometry C Subset.rfl hIC (by simp)
  let e : Q.AEIsometry R :=
    { times := e₀.times
      subset_left := e₀.subset_left.trans hAQ
      subset_right := e₀.subset_right
      null_left := measure_mono_null (show Q.times \ e₀.times ⊆ I \ A from
        fun t ht => ⟨Q.subset ht.1, fun h => ht.2 ⟨h, hAI h⟩⟩) hnull
      null_right := e₀.null_right
      iso := e₀.iso
      map_probability := e₀.map_probability }
  refine ⟨R, rfl, hRH, hRfin, hRfut, fun t ht => hRmA t ?_, fun t ⟨x₀, hx₀I, hx₀t⟩ => ?_,
    fun t ht => ?_, e, fun t ht => ⟨ht, hAI ht⟩⟩
  · rcases ht with ⟨h, hc⟩ | heq
    · exact Or.inl ⟨h, hc⟩
    · exact Or.inr ⟨R.subset t.2, heq⟩
  · constructor
    · intro hc
      have hmc := (hRiff t).mp hc
      let m : I → ℝ := fun s => R.conjugate.meanDistance s
      have hAm : ∀ s : I, (s : ℝ) ∈ A → m s = D s := fun s hs => hRmA s hs
      exact continuousAt_of_eq_on_two_sided_dense (A := A) (m := m) hmod hAm hbelow habove
        (t := ⟨t, R.subset t.2⟩) (x₀ := ⟨x₀, hx₀I⟩) hx₀t hmc
    · intro hc
      have htA : (t : ℝ) ∈ A := Or.inl ⟨R.subset t.2, hc⟩
      have h1 : P₀.flow.IsTimeContinuousAt ⟨t, htA⟩ :=
        IsTimeContinuousAt.restrict Q.flow hAQ ⟨t, htA⟩ ((hQc ⟨t, R.subset t.2⟩).mpr hc)
      exact IsTimeContinuousAt.restrict C.flow hIC t
        ((C.isTimeContinuousAt_old_iff ⟨t, htA⟩).mpr h1)
  · exact (isTimeContinuousAt_iff_isFutureContinuousAt_of_least R.flow t
      (fun s => ht s s.2)).mpr (hRfut t)
end Bamler.MetricFlowPair

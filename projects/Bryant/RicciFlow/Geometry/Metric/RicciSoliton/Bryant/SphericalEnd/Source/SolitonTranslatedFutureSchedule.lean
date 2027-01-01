/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedTimeDiagonal
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedRadiusMass
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequenceCompact
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientUniverse

/-! # Measured original slices approaching a prescribed reference time from above -/
noncomputable section
open Set Filter MeasureTheory ProbabilityMeasure Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
open SteadyTranslation
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
local notation "V" => ofConjugateHeatFlowSupport μ
local notation "𝒞" => D.correspondence
local notation "Πst" => B.subsequencePairs D.index

/-- Every negative reference time is a limit of a decreasing sequence of true
retained times. The original curvature-radius correspondence is kept throughout. -/
theorem RadiusAtlas.exists_retained_future_schedule (s : ℝ) (hs : s < 0) :
    ∃ t : ℕ → ℝ, StrictAnti t ∧ (∀ k, t k ∈ Ioo s 0) ∧ Tendsto t atTop (𝓝 s) ∧
      ∀ k, ∃ κ : ℕ → ℕ, StrictMono κ ∧
        (∀ o : Option ℕ, t k ∈ (𝒞).times (o.map κ)) ∧
        ConvergesWithinOnCompacts (fun o => Πst (o.map κ)) ((𝒞).reindex (Option.map κ)) {t k} := by
  obtain ⟨σ,hσ,E,_,_,_,hE,_,_,hg⟩ :=
    D.converges.exists_subsequence_timewise (D.ordConnected none)
  obtain ⟨a,ha,haI,halim⟩ := exists_seq_strictAnti_tendsto' hs
  have hex (k : ℕ) : ∃ t ∈ Ioo (a (k+1)) (a k), t ∉ ⋂ i, E i := by
    apply Measure.exists_mem_of_measure_ne_zero_of_ae
    · rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (ha (Nat.lt_succ_self k)))).ne'
    · exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hE)
  choose t hta hmem using hex
  have htI k : t k ∈ Ioo s 0 := ⟨(haI (k+1)).1.trans (hta k).1,(hta k).2.trans (haI k).2⟩
  refine ⟨t,strictAnti_nat_of_succ_lt (fun k => (hta (k+1)).2.trans (hta k).1),htI,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (halim.comp (tendsto_add_atTop_nat 1)) halim
      (Eventually.of_forall fun k => (hta k).1.le) (Eventually.of_forall fun k => (hta k).2.le),?_⟩
  intro k
  have hc : ConvergesWithinOnCompacts (fun o => Πst (o.map σ))
      ((𝒞).reindex (Option.map σ)) {t k} := by
    simpa only [empty_union] using hg (t k) ⟨(htI k).2.le,hmem k⟩
  have hall := (hc (t k) (t k) (by rw [Icc_self]; exact singleton_subset_iff.mpr (htI k).2.le)).2.1
  obtain ⟨N,hN⟩ := eventually_atTop.mp hall
  let ρ (n : ℕ) := N+n
  have hρ : StrictMono ρ := fun _ _ h => Nat.add_lt_add_left h N
  refine ⟨σ ∘ ρ,hσ.comp hρ,?_,hc.comp_tendsto hρ.tendsto_atTop⟩
  have ht n (hn : N ≤ n) := (hN n hn).2 (show t k ∈ {t k} ∩ Icc (t k) (t k) from
    ⟨rfl,le_rfl,le_rfl⟩)
  intro o
  cases o with
  | none => exact (ht N le_rfl).2
  | some n => exact (ht (ρ n) (Nat.le_add_right N n)).1

/-- Native intrinsic measured distance to the retained limit slice tends to zero. -/
theorem RadiusAtlas.tendsto_retained_slice_cost {s : ℝ} {κ : ℕ → ℕ}
    (hs : ∀ o, s ∈ (𝒞).times (o.map κ)) {J : Set ℝ} (hsJ : s ∈ J)
    (hJ : ConvergesWithinOnCompacts (fun o => Πst (o.map κ)) ((𝒞).reindex (Option.map κ)) J) :
    Tendsto (fun n => gromovWassersteinOne
      ((Πst (some (κ n))).conjugate.probability ⟨s, (𝒞).subset_domain _ (hs (some n))⟩)
      ((V).conjugate.probability ⟨s, (𝒞).subset_domain none (hs none)⟩)) atTop (𝓝 0) := by
  have h := hJ.strictlyConvergesWithin_probability hs hsJ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun n => gromovWassersteinOne_le_of_isometries_any_universe _ _
      ((𝒞).isometry_embedding (some (κ n)) ⟨s,hs (some n)⟩)
      ((𝒞).isometry_embedding none ⟨s,hs none⟩))

end BryantBlueprint.PhysicalSourceSlabs

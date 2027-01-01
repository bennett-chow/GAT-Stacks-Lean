/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairFiniteNearbyModelsReal
import RicciFlow.Bamler.MetricFlow.CorrespondenceNearbyComparison
import RicciFlow.Bamler.MetricFlow.PairPartialComparison
import RicciFlow.Bamler.MetricFlow.PairFiniteCompactness
import RicciFlow.Analysis.Order.TwoSqrtTimeBudget
/-! # Compact continuity-set intrinsic approximation -/
open Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace Bamler.MetricFlowPair
universe u
/-- Journal Lemma7.12, compact-set assertion, for the actual controlled
representatives: construct one subsequence whose EVERY pair obeys the exact
square-root exceptional-volume bound plus epsilon. The proof uses actual
finite-time comparisons and actual nearby models, including the terminal strip. -/
theorem exists_subseq_fDistance_le_of_compact_mean_continuity
    {I K : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : OrdConnected I) (hbounded : BddAbove I) (hr : 0 < r)
    (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds I H V b r)
    (hK : IsCompact K) (hKI : K ⊆ I) (D : I → ℝ)
    (hD : ContinuousOn D {t : I | (t : ℝ) ∈ K})
    (hlim : ∀ t : K, Tendsto (fun n => (P n).conjugate.meanDistance
      ⟨t, (hP n).fully (hKI t.2)⟩) atTop (𝓝 (D ⟨t,hKI t.2⟩)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ i j,
      fDistance (P (κ i)) (P (κ j)) K ≤
        volume (I \ K) ^ (1 / (2 : ℝ)) + ENNReal.ofReal ε := by
  classical
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨δ,hδ,htime⟩ := ENNReal.exists_two_sqrt_time_budget H hε4
  obtain ⟨S,hS,τ,hτ,hge,hfix,hgap,hmodels⟩ := exists_eventual_finite_nearby_models_on_real_set
    hI hbounded hr (fun a ha => hb a ⟨ha.1,ha.2.le⟩) P hP hK hKI D hD hlim
    (div_pos hε4 hr) hδ
  let A : Set ℝ := S
  have hAK : A ⊆ K := hS
  have hAI : A ⊆ I := hAK.trans hKI
  let : Finite A := S.finite_toSet.to_subtype
  obtain ⟨φ,hφ,C,_,_,htimes,hcauchy⟩ :=
    exists_finite_correspondence_cauchy_of_compactnessBounds hI hbounded hAI P hr hb hP
  have hC : C.IsFullyDefinedOn A := by
    intro n t ht
    rw [htimes n]
    exact ht
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hmodels
  obtain ⟨N₁,hN₁⟩ := hcauchy (ε / 8) (by positivity)
  let N := max N₀ N₁
  have hall (i : ℕ) (hi : N ≤ i) (j : ℕ) (hj : N ≤ j) :
      fDistance (P (φ i)) (P (φ j)) K ≤
        volume (I \ K) ^ (1 / (2 : ℝ)) + ENNReal.ofReal ε := by
    let f : Bool → ℕ := fun q => if q then j else i
    let Q (q : Bool) := P (φ (f q))
    let C' := C.reindex f
    have hQ (q : Bool) : (Q q).CompactnessBounds I H V b r := hP _
    have hCQ : C'.IsFullyDefinedOn A := hC.reindex f
    have hidx (q : Bool) : N₀ ≤ φ (f q) := by
      apply (le_max_left N₀ N₁).trans
      apply le_trans _ (hφ.id_le _)
      cases q
      · exact hi
      · exact hj
    have hdist : C.fDistanceWithin i j (P (φ i)).conjugate (P (φ j)).conjugate A <
        ENNReal.ofReal (ε / 4) :=
      (hN₁ i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hε4).mpr (by linarith))
    obtain ⟨ρ,⟨B⟩,hρ⟩ := MetricFlow.Correspondence.fDistanceWithin_lt_iff.mp hdist
    let B' : C'.AdmissibleComparison false true (Q false).conjugate (Q true).conjugate A ρ :=
      B.reindex f
    have hQA (q : Bool) : K ⊆ (Q q).times := hKI.trans (hQ q).fully
    let m (q : Bool) (t : (K \ A : Set ℝ)) :=
      Classical.choose (hN₀ (φ (f q)) (hidx q) ⟨t,t.2.1⟩)
    have hm (q : Bool) (t : (K \ A : Set ℝ)) :
        (∫⁻ y, ∫⁻ x, edist ((m q t).left x) ((m q t).right y)
          ∂(Q q).flow.kernel ⟨t,hQA q t.2.1⟩
            ⟨τ ⟨t,t.2.1⟩,C'.subset_domain q (hCQ q (τ ⟨t,t.2.1⟩).2)⟩ (hge ⟨t,t.2.1⟩) y
          ∂((Q q).conjugate.probability
            ⟨τ ⟨t,t.2.1⟩,C'.subset_domain q (hCQ q (τ ⟨t,t.2.1⟩).2)⟩ : Measure _)) ≤
            ENNReal.ofReal (ε / 4) := by
      have hh := Classical.choose_spec (hN₀ (φ (f q)) (hidx q) ⟨t,t.2.1⟩)
      simpa only [div_mul_cancel₀ _ hr.ne'] using hh
    have hsmall : ENNReal.ofReal (ε / 4) + ENNReal.ofReal ρ +
        ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) ≤ ENNReal.ofReal ε := by
      calc
        _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) +
            ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := by gcongr
        _ = _ := by
          rw [← ENNReal.ofReal_add hε4.le hε4.le,
            ← ENNReal.ofReal_add (by positivity) hε4.le,
            ← ENNReal.ofReal_add (by positivity) hε4.le]
          congr 1
          ring
    obtain ⟨E,_,_,B'',hB'',_⟩ := C'.exists_extension_comparison_of_nearby_models
      (fun q => (Q q).conjugate) hAK hQA hCQ τ hτ hge hfix
      (fun _ => H) (fun q => (hQ q).concentrated) m (fun _ => ENNReal.ofReal (ε / 4)) hm
      (fun t => htime ((τ t : ℝ) - t) (sub_nonneg.mpr (hge t)) (hgap t)) B' hε hsmall
    exact fDistance_le_of_partial_comparison Q hKI E B'' hB''
      (hI.measurableSet.diff hK.measurableSet).nullMeasurableSet
  refine ⟨fun n => φ (n + N),hφ.comp (fun _ _ h => Nat.add_lt_add_right h N),?_⟩
  intro i j
  exact hall (i + N) (Nat.le_add_left _ _) (j + N) (Nat.le_add_left _ _)
end Bamler.MetricFlowPair

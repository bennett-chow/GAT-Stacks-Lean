/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairVaryingConullLimit
import RicciFlow.Bamler.MetricFlow.PairConvergenceRealizationCompact
import RicciFlow.Bamler.MetricFlow.PairPrescribedMeanRepresentative
import RicciFlow.MeasureTheory.Measure.ConullRightLimitTop
/-!
# An actual all-times controlled limit over varying intervals (W-4)

Journal Theorem 7.7 over varying intervals (Inventiones 2023, p. 1225; standing assumptions
p. 1224; arXiv label `Thm_compactness_CF_conv_timewise`, l. 4252-4262 of the pinned TeX, proof
l. 4615-4700), windowed route, step W-4: the varying analogue of P-A's
`exists_alltime_subsequence_limit_with_mean_of_full_bounds`.

The ORIGINAL pairs are fully defined over intervals `I^i ⊆ (-∞, t_max]` converging to the
interval `I^∞` (bounded above, possibly with an UNBOUNDED past and a non-attained top with
`sup I^i < t_max`) by pointwise eventual membership, in
`F^{I^∞ ∩ {t_max}}_{I^i}(H, V, b, r)`. For any countable `S ⊆ I^∞`, after passing to ONE
subsequence there are:

* the limit `D` of the original total means at EVERY limit time, with the selected bound, the
  `√H` modulus and countably many discontinuities;
* increasing compact windows exhausting `I^∞` and increasing compact continuity stages
  `K k ⊆ W k` with `volume (W k \ K k) → 0`, retaining `S`, the attained top, every rational
  time and every discontinuity of `D`; their union is conull and `I^∞` lies in its right-limit
  closure;
* an actual limit pair `Q` defined at EVERY time of `I^∞`, in `F^{I^∞}_{I^∞}(H, V, b, r)` and in
  the printed class `F_{I^∞}(H, V, b, r) = F^∅_{I^∞}`, with the affine variance bound and mean
  EXACTLY `D` at every time, time continuous exactly where `D` is continuous (Theorem 4.9);
* ONE complete separable correspondence of the ORIGINAL subsequence and `Q`, embedding all of
  `I^∞` for the limit, realizing convergence on compact time-intervals retaining EVERY stage.

Route. The varying conull producer `exists_varying_conull_subsequence_limit_with_mean` (W-3)
gives the limit on `⋃ k, K k`; P-A's `exists_full_representative_with_prescribed_mean` fills the
missing null set of times by the actual future completion with prescribed mean; the stage
convergence is transported across the actual isometry (`ConvergesWithinOnCompacts.transportLimit`),
read as intrinsic window distances (`fDistance_restrict_le_fDistanceWithin`), and re-realized in
ONE correspondence embedding all of `I^∞` by main's journal Theorem 6.6
(`exists_convergesWithinOnCompacts_increasing`). The terminal bound passes through convergence at
a stage retaining the top; the left-limit bound comes from the transferred affine variance bound.

Honest boundary. The union `⋃ k, K k` is only conull. Convergence at the times outside it, on the
empty set and at single times in general, uniformly on arbitrary compact continuity sets, and
whole-domain convergence for a bounded limit interval (the remaining clauses of the reserved
contract) are NOT asserted here (step W-5).
-/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
universe u

/-- **All-times representative over varying intervals (W-4).** Journal Theorem 7.7 over varying
intervals, windowed route: for ORIGINAL pairs fully defined over intervals `I n ⊆ Iic T`,
`T = sSup Iinf`, converging to the interval `Iinf` (bounded above; the past may be unbounded and
the top need not be attained) by pointwise eventual membership, in
`F^{Iinf ∩ {T}}_{I n}(H, V, b, r)`, and any countable `S ⊆ Iinf`: ONE strict subsequence, the
pointwise limit `D` of the original total means at every limit time, compact windows and
compact continuity stages as in W-3 (with conull union whose right-limit closure contains
`Iinf`), ONE actual limit pair `Q` with `Q.times = Iinf`, in `F^{Iinf}_{Iinf}(H, V, b, r)` and in
the printed class `F^∅_{Iinf}(H, V, b, r)`, with the affine variance bound, mean EXACTLY `D` and
time continuous exactly where `D` is continuous, and ONE complete separable correspondence of the
original subsequence and `Q`, embedding all of `Iinf` for the limit, realizing convergence on
compact time-intervals retaining EVERY stage `K k`. Convergence at other times, on arbitrary
compact continuity sets and in the whole-domain sense is NOT asserted. -/
theorem exists_varying_alltime_subsequence_limit_with_mean
    {I : ℕ → Set ℝ} {Iinf S : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : ∀ n, (I n).OrdConnected) (hIinf : Iinf.OrdConnected) (hbdd : BddAbove Iinf)
    (hsup : ∀ n, I n ⊆ Iic (sSup Iinf))
    (hmem : ∀ t, t ∈ Iinf ↔ ∀ᶠ n in atTop, t ∈ I n)
    (hS : S.Countable) (hSI : S ⊆ Iinf)
    (hr : 0 < r) (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ∀ n, MetricFlowPair.{u} (I n)) (hfull : ∀ n, (P n).IsFullyDefinedOn (I n))
    (hP : ∀ n, (P n).CompactnessBounds (Iinf ∩ {sSup Iinf}) H V b r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : Iinf → ℝ,
      (∀ t : Iinf, Tendsto (fun n => (P (φ n)).meanDistanceAt t) atTop (𝓝 (D t))) ∧
      (∀ t, 0 ≤ D t ∧ D t ≤ Real.sqrt ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup Iinf - t))) ∧
      (∀ s t : Iinf, s ≤ t → D s ≤ D t + Real.sqrt ((H : ℝ) * ((t : ℝ) - s))) ∧
      {t | ¬ ContinuousAt D t}.Countable ∧
      ∃ W K : ℕ → Set ℝ, Monotone W ∧
        (∀ k, IsCompact (W k) ∧ (W k).OrdConnected ∧ W k ⊆ Iinf) ∧
        (∀ a c : ℝ, Icc a c ⊆ Iinf → ∃ k, Icc a c ⊆ W k) ∧
        (∀ k, ∀ᶠ n in atTop, W k ⊆ I (φ n)) ∧
        Monotone K ∧ (∀ k, IsCompact (K k) ∧ K k ⊆ W k ∧ ContinuousOn D {t | (t : ℝ) ∈ K k}) ∧
        Tendsto (fun k => volume (W k \ K k)) atTop (𝓝 0) ∧
        S ∪ (Iinf ∩ {sSup Iinf}) ∪ (Iinf ∩ range ((↑) : ℚ → ℝ)) ∪
          ((↑) '' {t | ¬ ContinuousAt D t}) ⊆ ⋃ k, K k ∧
        volume (Iinf \ ⋃ k, K k) = 0 ∧ Iinf ⊆ rightLimitClosure (⋃ k, K k) ∧
        ∃ Q : MetricFlowPair.{u} Iinf, Q.times = Iinf ∧
          Q.CompactnessBounds Iinf H V b r ∧ Q.CompactnessBounds ∅ H V b r ∧
          (∀ t, Q.conjugate.variance t ≤
            ENNReal.ofReal ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup Iinf - t))) ∧
          (∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩) ∧
          (∀ t : Q.times, Q.flow.IsTimeContinuousAt t ↔ ContinuousAt D ⟨t, Q.subset t.2⟩) ∧
          ∃ C : MetricFlow.Correspondence.{u, u}
              (fun o => (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q o).flow) Iinf,
            (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
            C.times none = Iinf ∧
            ∀ k, ConvergesWithinOnCompacts
              (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C (K k) := by
  have hmem' : ∀ t ∈ Iinf, ∀ᶠ n in atTop, t ∈ I n := fun t ht => (hmem t).mp ht
  obtain ⟨φ, hφ, D, hlim, hDb, hDm, hDc, W, K, hW, hWc, hexh, hWev, hK, hKc, hKv, hret, Q₀, hQ₀,
      hQ₀H, hQ₀v, hQ₀m, C₀, -, -, -, hconv₀⟩ :=
    exists_varying_conull_subsequence_limit_with_mean hI hIinf hbdd hsup hmem hS hSI hr hb P
      hfull hP
  have hnull : volume (Iinf \ ⋃ k, K k) = 0 := hQ₀ ▸ Q₀.null_compl
  have htop (hT : sSup Iinf ∈ Iinf) : sSup Iinf ∈ ⋃ k, K k :=
    hret (Or.inl (Or.inl (Or.inr ⟨hT, rfl⟩)))
  have hIC : Iinf ⊆ rightLimitClosure (⋃ k, K k) :=
    hIinf.subset_rightLimitClosure_of_conull_of_top_retained hbdd hnull htop
  have hfin₀ (t : Q₀.times) : Q₀.conjugate.variance t ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hQ₀v t)
  have hDnew (t : Iinf) (ht : (t : ℝ) ∉ Q₀.times) : ContinuousAt D t := by
    by_contra hc
    exact ht (hQ₀ ▸ hret (Or.inr ⟨t, hc, rfl⟩))
  -- fill the missing null set of times with prescribed mean
  obtain ⟨Q, hQ, hQH, -, hQm, -, hQc, hQv, e, he⟩ :=
    Q₀.exists_full_representative_with_prescribed_mean hQ₀H (hQ₀ ▸ hIC) hfin₀ D hQ₀m hDnew
  -- transport the stage convergence across the actual isometry
  have hconv₁ (k : ℕ) : ConvergesWithinOnCompacts
      (withLimit (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q₀) Q) (transportLimit C₀ e)
      (K k) :=
    (hconv₀ k).transportLimit e fun t ht => he (hQ₀ ▸ mem_iUnion_of_mem k ht)
  -- intrinsic window distances of the actual restricted pairs
  have hlimint : ∀ (k : ℕ) (a c : ℝ) (hac : Icc a c ⊆ Iinf) (ε : ℝ≥0∞), 0 < ε →
      ∀ᶠ n in atTop, ∃ h : Icc a c ⊆ I (φ n),
        fDistance ((P (φ n)).restrict h) (Q.restrict hac) (K k ∩ Icc a c) < ε := by
    intro k a c hac ε hε
    obtain ⟨hnull', hev, hl⟩ := (convergesWithinOnCompacts_iff _ _ _).mp (hconv₁ k) a c hac
    filter_upwards [hev, hl.eventually_lt_const hε] with n hn hn'
    exact ⟨hn, (fDistance_restrict_le_fDistanceWithin _ (transportLimit C₀ e) n hn hac
      hnull').trans_lt hn'⟩
  -- ONE correspondence embedding all of `Iinf` (journal Theorem 6.6)
  obtain ⟨C, hCc, hCs, hCn, hconv⟩ := exists_convergesWithinOnCompacts_increasing
    (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) hIinf K hK hlimint
  have := hCc
  have := hCs
  -- the controlled bounds of the representative
  have hB : 0 ≤ (V : ℝ) * r ^ 2 := mul_nonneg V.property (sq_nonneg r)
  have hQb : Q.CompactnessBounds Iinf H V b r := by
    refine ⟨hQ.symm.subset, hQH, fun hT => ?_, fun _ => ?_⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.mp (htop hT)
      refine (hconv k).hasVarianceMassBounds ⟨sSup Iinf, hQ.symm.subset hT⟩ hk ?_
      filter_upwards [hφ.tendsto_atTop.eventually (hmem' _ hT)] with n hn ht
      have hsupn : sSup (I (φ n)) = sSup Iinf :=
        le_antisymm (csSup_le ⟨_, hn⟩ fun _ hs => hsup _ hs)
          (le_csSup ⟨sSup Iinf, fun _ hs => hsup _ hs⟩ hn)
      have hJ : sSup (I (φ n)) ∈ Iinf ∩ {sSup Iinf} := by
        rw [hsupn]
        exact ⟨hT, rfl⟩
      have heq : (⟨sSup Iinf, ht⟩ : (P (φ n)).times) = ⟨sSup (I (φ n)), (hP (φ n)).fully hJ⟩ :=
        Subtype.ext hsupn.symm
      change Compactness.HasVarianceMassBounds
        ((P (φ n)).conjugate.probability ⟨sSup Iinf, ht⟩) r V b
      rw [heq]
      exact (hP (φ n)).terminal hJ
    · exact Q.conjugate.leftVarianceLimsup_le_of_variance_bound
        (hQv (sSup Iinf) _ hB fun t _ => hQ₀v t)
  refine ⟨φ, hφ, D, hlim, hDb, hDm, hDc, W, K, hW, hWc, hexh, hWev, hK, hKc, hKv, hret, hnull,
    hIC, Q, hQ, hQb, compactnessBounds_empty_of_variance_le hQH fun t =>
      hQb.variance_le hIinf hbdd t, fun t => hQb.variance_le hIinf hbdd t, hQm, hQc, C, hCc, hCs,
    hCn.trans hQ, hconv⟩

end Bamler.MetricFlowPair

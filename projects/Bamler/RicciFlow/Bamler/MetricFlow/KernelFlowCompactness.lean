/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelFlowCompactnessTools
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepoint
import RicciFlow.Order.StrictMonoDiagonal
/-! # Compactness of sequences of points
Journal Theorem 6.20 (Bamler, Invent. Math. 233, 2023, pp. 1219–1221). Let metric flow pairs
over an interval limit domain converge within a correspondence on compact time-intervals,
uniformly over `J`, all flows being `H`-concentrated. Let points `xᵢ` at times `tᵢ → t∞` stay
within primal transport distance `D` of the distinguished conjugate heat flows. If the limit
domain has a time before `t∞`, then after passing to a subsequence there is a conjugate heat
flow on the open past of `t∞` in the limit flow with variance at most `H (t∞ - s)` at every time
`s` (journal (6.29)), and the backward kernel flows of the points on their open pasts converge
to it within the reindexed correspondence on compact time-intervals, uniformly over `J`
(journal (6.30)).

As in the journal, the limit time `t∞` is a real number of the limit ambient domain `I none`; it
need not be a time of the limit pair (the terminal time of a pointed past pair is not). The
theorem is stated for a time function `τ` of the indices agreeing with the times of the points
(`ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_indexed`), and specialized to a real
limit time (`ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit`) and to an actual limit time
(`ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_of_mem_times`).

The journal uses the transport bound only through Markov's inequality, in Claim 6.20.1, to obtain
`μⁱ_{tᵢ}(B(xᵢ, 2D)) ≥ 1/2`. The proofs here assume only a ball-mass bound, eventually
`μⁱ_{tᵢ}(B(xᵢ, R)) ≥ m > 0` (`exists_kernelRowsTendsto_of_ballMass`,
`ConvergesWithinOnCompacts.exists_kernelFlows_limit_of_ballMass`); the forms with the transport
bound are their corollaries (`eventually_le_measure_ball_of_wassersteinOnePrimal_le`). The
ball-mass forms of the theorem are stated in `KernelFlowCompactnessBallMass`.

The proof follows the journal: Lemma 6.3 gives one subsequence along which the pairs converge
time-wise outside a null set; at times `T k ↗ t∞` outside it, Claim 6.20.1 gives strict limits
of the kernel rows, combined over `k` by the diagonal argument; Theorem 6.13 at each `T k` gives
convergence on the closed past of `T k`; two limits agree at the earlier time by the ambient
`W₁` triangle inequality, hence at all earlier times by reproduction, and the glued flow is
compared with the kernel flows on each compact window.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
noncomputable section

namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}

/-- Convergence of conjugate heat flows on compact time-intervals depends only on the flows,
not on how the family of flows is written. -/
theorem ConjugateFlowConvergesWithinOnCompacts.congr_flows {C : Correspondence.{u, v} F A}
    {S : Option ℕ → Set ℝ} {hS : ∀ o, S o ⊆ I o}
    {μ μ' : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow} {J : Set ℝ}
    (h : ConjugateFlowConvergesWithinOnCompacts C S hS μ J) (hμ : ∀ o, μ o = μ' o) :
    ConjugateFlowConvergesWithinOnCompacts C S hS μ' J :=
  funext hμ ▸ h
end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair

/-- Journal (6.29) as a limit: quantities bounded by `H (T - s)` at the times `s` of a set tend
to zero as `s ↗ T` within the set. -/
theorem tendsto_zero_of_le_ofReal_mul_sub {S : Set ℝ} {H : ℝ≥0} {T : ℝ} (V : S → ℝ≥0∞)
    (hV : ∀ s, V s ≤ ENNReal.ofReal (H * (T - s))) :
    Tendsto V (comap ((↑) : S → ℝ) (𝓝[<] T)) (𝓝 0) := by
  have hval : Tendsto ((↑) : S → ℝ) (comap ((↑) : S → ℝ) (𝓝[<] T)) (𝓝 T) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hlim : Tendsto (fun s : S => ENNReal.ofReal (H * (T - s)))
      (comap ((↑) : S → ℝ) (𝓝[<] T)) (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (((tendsto_const_nhds (x := T)).sub hval).const_mul (H : ℝ))
    simpa only [sub_self, mul_zero, ENNReal.ofReal_zero] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hV
end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)

/-- The embedded backward kernel rows at `T` of the points `x (g n)` at the times `ts (g n)`
converge in the ambient primal transport distance to the embedded image of a probability `ρ` on
the limit slice at `T`: for every positive `ε`, eventually, whenever `T` is embedded for the
source flow and not after the time of its point, the distance is at most `ε`. -/
def KernelRowsTendsto (ts : ∀ n, (P (some n)).times) (x : ∀ n, (P (some n)).flow.Slice (ts n))
    {T : ℝ} (hT : T ∈ C.times none) (g : ℕ → ℕ)
    (ρ : ProbabilityMeasure ((P none).flow.Slice ⟨T, C.subset_domain none hT⟩)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ (hc : T ∈ C.times (some (g n)))
    (hle : T ≤ (ts (g n) : ℝ)),
      wassersteinOnePrimal
        (((P (some (g n))).flow.kernelProbability ⟨T, C.subset_domain _ hc⟩ (ts (g n))
          hle (x (g n))).map (C.embedding (some (g n)) ⟨T, hc⟩))
        (ρ.map (C.embedding none ⟨T, hT⟩)) ≤ ε

variable {C}

/-- Convergence of the embedded kernel rows passes to subsequences. -/
theorem KernelRowsTendsto.comp {ts : ∀ n, (P (some n)).times}
    {x : ∀ n, (P (some n)).flow.Slice (ts n)} {T : ℝ} {hT : T ∈ C.times none}
    {g : ℕ → ℕ} {ρ : ProbabilityMeasure ((P none).flow.Slice ⟨T, C.subset_domain none hT⟩)}
    (h : KernelRowsTendsto C ts x hT g ρ) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    KernelRowsTendsto C ts x hT (fun n => g (ψ n)) ρ :=
  fun ε hε => hψ.eventually (h ε hε)

variable (C)

/-- The backward kernel rows at a time `T`, embedded for every index of the reindexed
correspondence, of the points along `g`, with a probability on the limit slice at `T`. -/
def terminalRows (ts : ∀ n, (P (some n)).times) (x : ∀ n, (P (some n)).flow.Slice (ts n))
    {T : ℝ} (g : ℕ → ℕ) (hT : ∀ o, T ∈ (C.reindex (Option.map g)).times o)
    (hTt : ∀ n, T ≤ (ts (g n) : ℝ))
    (ρ : ProbabilityMeasure ((P none).flow.Slice ⟨T, C.subset_domain none (hT none)⟩)) :
    ∀ o, ProbabilityMeasure
      ((P (o.map g)).flow.Slice ⟨T, (C.reindex (Option.map g)).subset_domain o (hT o)⟩)
  | none => ρ
  | some n => (P (some (g n))).flow.kernelProbability ⟨T, C.subset_domain _ (hT (some n))⟩
      (ts (g n)) (hTt n) (x (g n))

/-- The backward kernel flows of the points on the open pasts of their times, together with a
conjugate heat flow on the open past of the limit time. The times form a function `τ` of the
indices, equal to the time of the point at every source index; at the limit index it is any real
number, not necessarily a time of the limit pair. -/
def kernelFlows (ts : ∀ n, (P (some n)).times) (x : ∀ n, (P (some n)).flow.Slice (ts n))
    {τ : Option ℕ → ℝ} (hτ : ∀ n, τ (some n) = ts n)
    (μ : ((P none).flow.restrict
      (inter_subset_left : (P none).times ∩ Iio (τ none) ⊆ (P none).times)).ConjugateHeatFlow) :
    ∀ o, ((P o).flow.restrict
      (inter_subset_left : (P o).times ∩ Iio (τ o) ⊆ (P o).times)).ConjugateHeatFlow
  | none => μ
  | some n => kernelFlowFrom (P (some n)).flow (ts n) (x n) inter_subset_left
      fun _ hs => (hs.2.trans_eq (hτ n)).le

variable {C}

/-- Journal Claim 6.20.1 with the variance bound, under a ball-mass bound. Along a sequence of
indices for which the pairs converge on compact time-intervals uniformly over a set containing a
time `T` before the limit time `tlim`, if the points eventually carry mass at least `m > 0` of the
distinguished probabilities in the balls of radius `R`, a subsequence of the embedded backward
kernel rows at `T` converges to the embedded image of a probability on the limit slice whose
variance is at most `H (tlim - T)`. -/
theorem exists_kernelRowsTendsto_of_ballMass {f : ℕ → ℕ} {L : Set ℝ}
    (h : ConvergesWithinOnCompacts (fun o => P (o.map f)) (C.reindex (Option.map f)) L)
    (hf : Tendsto f atTop atTop) {H : ℝ≥0} (hH : ∀ n, (P (some n)).flow.IsHConcentrated H)
    (ts : ∀ n, (P (some n)).times) {tlim : ℝ}
    (ht : Tendsto (fun n => (ts n : ℝ)) atTop (𝓝 tlim))
    (x : ∀ n, (P (some n)).flow.Slice (ts n)) {R : ℝ} {m : ℝ≥0∞} (hm : 0 < m)
    (hball : ∀ᶠ n in atTop, m ≤ ((P (some n)).conjugate.probability (ts n) :
      Measure ((P (some n)).flow.Slice (ts n))) (Metric.ball (x n) R))
    {T : ℝ} (hTL : T ∈ L) (hT : T ∈ C.times none) (hTt : T < tlim) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ ρ : ProbabilityMeasure ((P none).flow.Slice ⟨T, C.subset_domain none hT⟩),
        metricVariance ρ.toMeasure ρ.toMeasure ≤ ENNReal.ofReal (H * (tlim - T)) ∧
        KernelRowsTendsto C ts x hT (fun n => f (ψ n)) ρ := by
  classical
  have hTP : T ∈ (P none).times := C.subset_domain none hT
  have hTA : T ∈ A := C.subset_ambient none hT
  -- the pair probabilities at `T` converge strictly (Lemma 6.9 on the window `[T, T]`)
  have hwin : Icc T T ⊆ (P (Option.map f none)).times := by
    rw [Icc_self]
    exact singleton_subset_iff.mpr hTP
  obtain ⟨hev, hW⟩ :=
    (h.conjugateFlowConvergesWithinOnCompacts T T hwin).eventually_wassersteinOnePrimal_le
      (t := T) ⟨hTL, left_mem_Icc.mpr le_rfl⟩
  have htf : Tendsto (fun n => (ts (f n) : ℝ)) atTop (𝓝 tlim) := ht.comp hf
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (htf.eventually (lt_mem_nhds hTt)))
  have hcN (n : ℕ) : T ∈ C.times (some (f (n + N))) := (hN (n + N) le_add_self).1.2.1.1
  have hlt (n : ℕ) : T < ts (f (n + N)) := (hN (n + N) le_add_self).2
  let g : ℕ → ℕ := fun n => f (n + N)
  let C' := C.reindex (Option.map g)
  have hT' : ∀ o, T ∈ C'.times o := by
    rintro (_ | n)
    · exact hT
    · exact hcN n
  have hg : Tendsto g atTop atTop := hf.comp (tendsto_add_atTop_nat N)
  have htg : Tendsto (fun n => (ts (g n) : ℝ)) atTop (𝓝 tlim) := ht.comp hg
  have hpair : Tendsto (fun n => wassersteinOnePrimal
      (((P (some (g n))).conjugate.probability ⟨T, C.subset_domain _ (hcN n)⟩).map
        (C.embedding (some (g n)) ⟨T, hcN n⟩))
      (((P none).conjugate.probability ⟨T, hTP⟩).map (C.embedding none ⟨T, hT⟩))) atTop
      (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [(tendsto_add_atTop_nat N).eventually (hW ε hε)] with n hn
    exact hn (C.subset_domain _ (hcN n)) hTP
      ⟨⟨hcN n, hTA, left_mem_Icc.mpr le_rfl⟩, ⟨hT, hTA, left_mem_Icc.mpr le_rfl⟩⟩
  have hgap : ∀ᶠ n in atTop, (tlim - T) / 2 ≤ (ts (g n) : ℝ) - T := by
    filter_upwards [htg.eventually (lt_mem_nhds (show (tlim + T) / 2 < tlim by linarith))]
      with n hn
    linarith
  -- the assumed ball-mass bound replaces the Markov step of the journal
  have hball' : ∀ᶠ n in atTop, m ≤
      ((P (some (g n))).conjugate.probability (ts (g n)) :
        Measure ((P (some (g n))).flow.Slice (ts (g n))))
        (Metric.ball (x (g n)) (max R 0)) :=
    (hg.eventually hball).mono fun _ hn =>
      hn.trans (measure_mono (Metric.ball_subset_ball (le_max_left R 0)))
  have hvar : ∀ᶠ n in atTop, metricVariance
      ((P (some (g n))).flow.kernel ⟨T, C.subset_domain _ (hcN n)⟩ (ts (g n))
        (hlt n).le (x (g n)))
      ((P (some (g n))).flow.kernel ⟨T, C.subset_domain _ (hcN n)⟩ (ts (g n))
        (hlt n).le (x (g n))) ≤ ((Real.toNNReal (H * (tlim - T + 1)) : ℝ≥0) : ℝ≥0∞) := by
    filter_upwards [htg.eventually (gt_mem_nhds (show tlim < tlim + 1 by linarith))]
      with n hn
    refine (hH (g n) _ _ _ (x (g n)) (x (g n))).trans ?_
    rw [edist_self, zero_pow two_ne_zero, zero_add]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) H.2)
  obtain ⟨κ', hκ', μt, hμt⟩ := C'.exists_subseq_tendsto_kernelProbability
    (fun o => (P (o.map g)).conjugate) hT' hpair (fun n => ts (g n)) hlt
    (fun n => x (g n)) (le_max_right R 0) (half_pos (sub_pos.mpr hTt)) hgap hm hball' hvar
  have hvarμ : metricVariance μt.toMeasure μt.toMeasure ≤ ENNReal.ofReal (H * (tlim - T)) := by
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    have hlim : Tendsto (fun k => (H : ℝ) * ((ts (g (κ' k)) : ℝ) - T)) atTop
        (𝓝 (H * (tlim - T))) :=
      ((htg.comp hκ'.tendsto_atTop).sub_const T).const_mul _
    refine metricVariance_le_of_tendsto_wassersteinOnePrimal_map C' hT' κ' _ μt hμt ?_
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη))] with k hk
    refine (hH (g (κ' k)) _ _ _ (x (g (κ' k))) (x (g (κ' k)))).trans ?_
    rw [edist_self, zero_pow two_ne_zero, zero_add, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (mul_nonneg H.coe_nonneg (sub_nonneg.mpr hTt.le)) η.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hk.le
  refine ⟨fun j => κ' j + N, fun a b hab => Nat.add_lt_add_right (hκ' hab) N, μt, hvarμ,
    fun ε hε => ?_⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hμt ε hε] with k hk hc hle
  exact hk

/-- Journal Claim 6.20.1 with the variance bound. Along a sequence of indices for which the
pairs converge on compact time-intervals uniformly over a set containing a time `T` before the
limit time `tlim`, a subsequence of the embedded backward kernel rows at `T` converges to the
embedded image of a probability on the limit slice whose variance is at most `H (tlim - T)`.
The limit time `tlim` is any real number. This is `exists_kernelRowsTendsto_of_ballMass` with
the mass `1/2` in the balls of radius `2 max D 0 + 1` (Markov's inequality). -/
theorem exists_kernelRowsTendsto {f : ℕ → ℕ} {L : Set ℝ}
    (h : ConvergesWithinOnCompacts (fun o => P (o.map f)) (C.reindex (Option.map f)) L)
    (hf : Tendsto f atTop atTop) {H : ℝ≥0} (hH : ∀ n, (P (some n)).flow.IsHConcentrated H)
    (ts : ∀ n, (P (some n)).times) {tlim : ℝ}
    (ht : Tendsto (fun n => (ts n : ℝ)) atTop (𝓝 tlim))
    (x : ∀ n, (P (some n)).flow.Slice (ts n)) {D : ℝ}
    (hD : ∀ n, wassersteinOnePrimal (Measure.dirac (x n)).toProbabilityMeasure
      ((P (some n)).conjugate.probability (ts n)) ≤ ENNReal.ofReal D)
    {T : ℝ} (hTL : T ∈ L) (hT : T ∈ C.times none) (hTt : T < tlim) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ ρ : ProbabilityMeasure ((P none).flow.Slice ⟨T, C.subset_domain none hT⟩),
        metricVariance ρ.toMeasure ρ.toMeasure ≤ ENNReal.ofReal (H * (tlim - T)) ∧
        KernelRowsTendsto C ts x hT (fun n => f (ψ n)) ρ :=
  exists_kernelRowsTendsto_of_ballMass h hf hH ts ht x (by norm_num : (0 : ℝ≥0∞) < 2⁻¹)
    (Eventually.of_forall fun n =>
      inv_two_le_measure_ball_of_wassersteinOnePrimal_dirac_le (x n) _ (hD n)) hTL hT hTt

/-- Journal Theorem 6.13 at a time `T` embedded for every index of the reindexed correspondence:
backward kernel rows at `T` converging strictly to a probability of finite variance generate
flows on the closed pasts of `T` converging within the reindexed correspondence on compact
time-intervals, uniformly over the retained times not after `T`. -/
theorem conjugateFlowConvergesWithinOnCompacts_terminalRows (hI : (I none).OrdConnected)
    {g : ℕ → ℕ} {L : Set ℝ}
    (h : ConvergesWithinOnCompacts (fun o => P (o.map g)) (C.reindex (Option.map g)) L)
    (ts : ∀ n, (P (some n)).times) (x : ∀ n, (P (some n)).flow.Slice (ts n)) {T : ℝ}
    (hTL : T ∈ L) (hT : ∀ o, T ∈ (C.reindex (Option.map g)).times o)
    (hTt : ∀ n, T ≤ (ts (g n) : ℝ))
    (ρ : ProbabilityMeasure ((P none).flow.Slice ⟨T, C.subset_domain none (hT none)⟩))
    (hρ : KernelRowsTendsto C ts x (hT none) g ρ)
    (hvar : metricVariance ρ.toMeasure ρ.toMeasure ≠ ∞) :
    ConjugateFlowConvergesWithinOnCompacts (C.reindex (Option.map g))
      (fun o => (P (o.map g)).times ∩ Iic T) (fun _ => inter_subset_left)
      ((C.reindex (Option.map g)).terminalFlow hT (terminalRows C ts x g hT hTt ρ))
      (L ∩ Iic T) := by
  obtain ⟨x₀, hx₀⟩ := exists_wassersteinOnePrimal_dirac_ne_top_of_metricVariance_ne_top ρ hvar
  refine h.conjugateFlowConvergesWithinOnCompacts_terminalFlow hI hT hTL _ ?_ (x₀ := x₀) hx₀
  rw [StrictlyConvergesWithin, ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [hρ ε hε] with n hn
  exact hn (hT (some n)) (hTt n)

/-- Compatibility of the limits at two times (journal p. 1221). If the flows generated from the
strict limit `ρ` at `T` converge on the closed pasts of `T`, uniformly over a set containing an
earlier time `T'`, and the kernel rows at `T'` converge strictly to `ρ'`, then `ρ'` is the
backward kernel mixture of `ρ` from `T` to `T'`. -/
theorem toMeasure_eq_kernel_comp {g : ℕ → ℕ} {L : Set ℝ} (ts : ∀ n, (P (some n)).times)
    (x : ∀ n, (P (some n)).flow.Slice (ts n)) {T : ℝ}
    (hT : ∀ o, T ∈ (C.reindex (Option.map g)).times o) (hTt : ∀ n, T ≤ (ts (g n) : ℝ))
    (ρ : ProbabilityMeasure ((P none).flow.Slice ⟨T, C.subset_domain none (hT none)⟩))
    (hconv : ConjugateFlowConvergesWithinOnCompacts (C.reindex (Option.map g))
      (fun o => (P (o.map g)).times ∩ Iic T) (fun _ => inter_subset_left)
      ((C.reindex (Option.map g)).terminalFlow hT (terminalRows C ts x g hT hTt ρ)) (L ∩ Iic T))
    {T' : ℝ} (hT'L : T' ∈ L) (hT'T : T' ≤ T) (hT' : T' ∈ C.times none)
    (ρ' : ProbabilityMeasure ((P none).flow.Slice ⟨T', C.subset_domain none hT'⟩))
    (hρ' : KernelRowsTendsto C ts x hT' g ρ') :
    ρ'.toMeasure = (P none).flow.kernel ⟨T', C.subset_domain none hT'⟩
      ⟨T, C.subset_domain none (hT none)⟩ hT'T ∘ₘ ρ.toMeasure := by
  classical
  have hT'P : T' ∈ (P none).times := C.subset_domain none hT'
  have hwin : Icc T' T' ⊆ (P (Option.map g none)).times ∩ Iic T := by
    rw [Icc_self]
    exact singleton_subset_iff.mpr ⟨hT'P, hT'T⟩
  obtain ⟨hev, hW⟩ := (hconv T' T' hwin).eventually_wassersteinOnePrimal_le (t := T')
    ⟨⟨hT'L, hT'T⟩, left_mem_Icc.mpr le_rfl⟩
  let K : ProbabilityMeasure ((P none).flow.Slice ⟨T', C.subset_domain none hT'⟩) :=
    ((P none).flow.kernel ⟨T', C.subset_domain none hT'⟩ ⟨T, C.subset_domain none (hT none)⟩
      hT'T ∘ₘ ρ.toMeasure).toProbabilityMeasure
  let e := C.embedding none ⟨T', hT'⟩
  have he : Isometry e := C.isometry_embedding none _
  have hsmall (ε : ℝ≥0∞) (hε : 0 < ε) :
      wassersteinOnePrimal (ρ'.map e) (K.map e) ≤ ε + ε := by
    obtain ⟨n, ⟨hnS, hnc⟩, hn1, hn2⟩ := (hev.and ((hW ε hε).and (hρ' ε hε))).exists
    have hc : T' ∈ C.times (some (g n)) := hnc.1.1
    have hle : T' ≤ (ts (g n) : ℝ) := hT'T.trans (hTt n)
    let row := (P (some (g n))).flow.kernelProbability ⟨T', C.subset_domain _ hc⟩
      (ts (g n)) hle (x (g n))
    have hen : Isometry (C.embedding (some (g n)) ⟨T', hc⟩) := C.isometry_embedding _ _
    have hrow : ((C.reindex (Option.map g)).terminalFlow hT (terminalRows C ts x g hT hTt ρ)
        (some n)).probability ⟨T', hnS⟩ = row :=
      Subtype.ext (congrArg (fun κ => κ (x (g n))) ((P (some (g n))).flow.kernel_comp
        ⟨T', C.subset_domain _ hc⟩ ⟨T, C.subset_domain _ (hT (some n))⟩ (ts (g n)) hnS.2
        (hTt n)))
    have h1 : wassersteinOnePrimal (row.map (C.embedding (some (g n)) ⟨T', hc⟩)) (K.map e) ≤
        ε := by
      have := hn1 hnS ⟨hT'P, hT'T⟩ hnc
      rw [hrow] at this
      exact this
    have h2 : wassersteinOnePrimal (row.map (C.embedding (some (g n)) ⟨T', hc⟩)) (ρ'.map e) ≤
        ε := hn2 hc hle
    calc wassersteinOnePrimal (ρ'.map e) (K.map e)
        ≤ wassersteinOnePrimal (ρ'.map e) (row.map (C.embedding (some (g n)) ⟨T', hc⟩)) +
          wassersteinOnePrimal (row.map (C.embedding (some (g n)) ⟨T', hc⟩)) (K.map e) :=
          wassersteinOnePrimal_map_triangle _ _ _ he hen he
      _ = wassersteinOnePrimal (row.map (C.embedding (some (g n)) ⟨T', hc⟩)) (ρ'.map e) +
          wassersteinOnePrimal (row.map (C.embedding (some (g n)) ⟨T', hc⟩)) (K.map e) := by
          rw [wassersteinOnePrimal_map_comm _ _ he hen]
      _ ≤ ε + ε := add_le_add h2 h1
  have hzero : wassersteinOnePrimal ρ' K = 0 := by
    rw [← wassersteinOnePrimal_map_eq_of_complete_source ρ' K he]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_) bot_le
    rw [zero_add]
    have := hsmall ((η : ℝ≥0∞) / 2) (ENNReal.half_pos (by exact_mod_cast hη.ne'))
    rwa [ENNReal.add_halves] at this
  exact congrArg ProbabilityMeasure.toMeasure ((wassersteinOnePrimal_eq_zero_iff ρ' K).mp hzero)

/-- The window step of journal (6.30). Convergence of the flows generated at `T` on the closed
pasts gives, on a compact window before `T`, convergence of the backward kernel flows of the
points on their open pasts to any conjugate heat flow on the open past of the limit time that
agrees before `T` with the limit flow generated at `T`, uniformly over the window part of `J`.
The limit time `τ none` is any real number after `T`. -/
theorem conjugateFlowConvergesWithin_kernelFlows {g : ℕ → ℕ} {L J : Set ℝ}
    (ts : ∀ n, (P (some n)).times) (x : ∀ n, (P (some n)).flow.Slice (ts n))
    {τ : Option ℕ → ℝ} (hτ : ∀ n, τ (some n) = ts n) {T : ℝ}
    (hT : ∀ o, T ∈ (C.reindex (Option.map g)).times o) (hTt : ∀ n, T < (ts (g n) : ℝ))
    (hTtn : T < τ none)
    (ρ : ProbabilityMeasure ((P none).flow.Slice ⟨T, C.subset_domain none (hT none)⟩))
    (hconv : ConjugateFlowConvergesWithinOnCompacts (C.reindex (Option.map g))
      (fun o => (P (o.map g)).times ∩ Iic T) (fun _ => inter_subset_left)
      ((C.reindex (Option.map g)).terminalFlow hT
        (terminalRows C ts x g hT (fun n => (hTt n).le) ρ)) (L ∩ Iic T))
    (μ : ((P none).flow.restrict
      (inter_subset_left : (P none).times ∩ Iio (τ none) ⊆ (P none).times)).ConjugateHeatFlow)
    (hμ : ∀ s (hs : s ∈ (P none).times ∩ Iio (τ none)) (hsT : s ≤ T),
      (μ.probability ⟨s, hs⟩).toMeasure = (P none).flow.kernel ⟨s, hs.1⟩
        ⟨T, C.subset_domain none (hT none)⟩ hsT ∘ₘ ρ.toMeasure)
    {a b : ℝ} (hab : Icc a b ⊆ (P none).times ∩ Iic T) (hJ : J ∩ Icc a b ⊆ L ∩ A) :
    ConjugateFlowConvergesWithin
      ((C.reindex (Option.map g)).restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A))
      (fun o => (P (o.map g)).times ∩ Iio (τ (o.map g))) (fun _ => inter_subset_left)
      (fun o => kernelFlows ts x hτ μ (o.map g)) (J ∩ Icc a b) := by
  have h1 := hconv a b hab
  refine ConjugateFlowConvergesWithin.restrictWindow (C.reindex (Option.map g))
    (A' := A ∩ Icc a b) (W := Icc a b) inter_subset_left inter_subset_left subset_rfl
    inter_subset_right (fun s hs => hs.1) measurableSet_Icc h1 (fun o => ?_)
    (fun o s h' h => ?_) (fun s hs => ⟨⟨(hJ hs).1, (hab hs.2).2⟩, hs.2⟩)
    (fun s hs => ⟨(hJ hs).2, hs.2⟩) (fun s hs => ⟨(hab hs.2).1, ((hab hs.2).2).trans_lt hTtn⟩)
  · have hlt : T < τ (o.map g) := by
      cases o
      · exact hTtn
      · exact (hTt _).trans_eq (hτ _).symm
    ext s
    constructor
    · rintro ⟨⟨hs, -⟩, hB⟩
      exact ⟨⟨hs, (hab hB.2).2⟩, hB⟩
    · rintro ⟨⟨hs, -⟩, hB⟩
      exact ⟨⟨hs, ((hab hB.2).2).trans_lt hlt⟩, hB⟩
  · cases o with
    | none => exact Subtype.ext (hμ s h' h.2)
    | some n =>
      exact Subtype.ext (congrArg (fun κ => κ (x (g n))) ((P (some (g n))).flow.kernel_comp
        ⟨s, h.1⟩ ⟨T, C.subset_domain _ (hT (some n))⟩ (ts (g n)) h.2 (hTt n).le)).symm

/-- The journal's transport bound gives the ball-mass bound: if every point is within primal
transport distance `D` of the distinguished probability at its time, then (Markov) every point
carries at least half of that probability in the ball of radius `2 max D 0 + 1`. -/
theorem eventually_le_measure_ball_of_wassersteinOnePrimal_le (ts : ∀ n, (P (some n)).times)
    (x : ∀ n, (P (some n)).flow.Slice (ts n)) {D : ℝ}
    (hD : ∀ n, wassersteinOnePrimal (Measure.dirac (x n)).toProbabilityMeasure
      ((P (some n)).conjugate.probability (ts n)) ≤ ENNReal.ofReal D) :
    ∀ᶠ n in atTop, (2⁻¹ : ℝ≥0∞) ≤ ((P (some n)).conjugate.probability (ts n) :
      Measure ((P (some n)).flow.Slice (ts n))) (Metric.ball (x n) (2 * max D 0 + 1)) :=
  Eventually.of_forall fun n =>
    inv_two_le_measure_ball_of_wassersteinOnePrimal_dirac_le (x n) _ (hD n)

/-- **Journal Theorem 6.20 under a ball-mass bound, for the family `kernelFlows`**: the single
proof of the repository's forms of journal Theorem 6.20 (compactness of sequences of points). Let
metric flow pairs over an interval limit domain converge within a correspondence on compact
time-intervals, uniformly over `J`, all flows being `H`-concentrated. Let points `x n` at times
`ts n → τ none` eventually carry mass at least `m > 0` of the distinguished probabilities in the
balls of a fixed radius `R`, where `τ (some n) = ts n`, the limit time `τ none` lies in the limit
domain `I none` (it need not be a time of the limit pair), and the limit domain contains a time
before `τ none`. Then along a subsequence `κ` there is a conjugate heat flow `μ` on the open past
of `τ none` in the limit flow such that
* (6.29) its variance at every time `s` is at most `H (τ none - s)`;
* (6.30) the family `kernelFlows ts x hτ μ` (the backward kernel flows of the points on the open
  pasts of their times, and `μ` at the limit index), reindexed along `κ`, converges within the
  reindexed correspondence on compact time-intervals, uniformly over `J`.

The journal's transport bound `d_{W₁}(δ_{xᵢ}, μⁱ_{tᵢ}) ≤ D` gives the ball-mass bound with
`m = 1/2` (`eventually_le_measure_ball_of_wassersteinOnePrimal_le`):
`ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_indexed`. The ball-mass form with the
family written by cases on the index is
`ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_indexed_of_ballMass`
(`KernelFlowCompactnessBallMass`). -/
theorem ConvergesWithinOnCompacts.exists_kernelFlows_limit_of_ballMass
    (hI : (I none).OrdConnected) {J : Set ℝ} (h : ConvergesWithinOnCompacts P C J) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) (ts : ∀ n, (P (some n)).times)
    {τ : Option ℕ → ℝ} (hτ : ∀ n, τ (some n) = ts n)
    (ht : Tendsto (fun n => (ts n : ℝ)) atTop (𝓝 (τ none))) (hτI : τ none ∈ I none)
    (hpast : ∃ s ∈ I none, s < τ none) (x : ∀ n, (P (some n)).flow.Slice (ts n))
    {R : ℝ} {m : ℝ≥0∞} (hm : 0 < m)
    (hball : ∀ᶠ n in atTop, m ≤ ((P (some n)).conjugate.probability (ts n) :
      Measure ((P (some n)).flow.Slice (ts n))) (Metric.ball (x n) R)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μ : ((P none).flow.restrict (inter_subset_left :
        (P none).times ∩ Iio (τ none) ⊆ (P none).times)).ConjugateHeatFlow,
      (∀ s, metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure ≤
        ENNReal.ofReal (H * (τ none - s))) ∧
      ConjugateFlowConvergesWithinOnCompacts (C.reindex (Option.map κ))
        (fun o => (P (o.map κ)).times ∩ Iio (τ (o.map κ))) (fun _ => inter_subset_left)
        (fun o => kernelFlows ts x hτ μ (o.map κ)) J := by
  classical
  obtain ⟨s₀, hs₀I, hs₀t⟩ := hpast
  -- Lemma 6.3: one subsequence converging time-wise outside a null set
  obtain ⟨κ₀, hκ₀, E, hEanti, hE, -, hEnull, -, hconvE, -⟩ := h.exists_subsequence_timewise hI
  -- times `T k ↗ τ none` of the limit flow outside that null set
  have hZ : volume ((I none \ (P none).times) ∪ ⋂ N, E N) = 0 :=
    measure_union_null (P none).null_compl hEnull
  have hTex (k : ℕ) : ∃ T ∈ Ioo (max s₀ (τ none - 1 / ((k : ℝ) + 1))) (τ none),
      T ∉ (I none \ (P none).times) ∪ ⋂ N, E N := by
    refine exists_mem_Ioo_notMem_of_null (max_lt hs₀t ?_) hZ
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  choose T hTIoo hTZ using hTex
  have hTI (k : ℕ) : T k ∈ I none :=
    hI.out hs₀I hτI ⟨(le_max_left _ _).trans (hTIoo k).1.le, (hTIoo k).2.le⟩
  have hTP (k : ℕ) : T k ∈ (P none).times := by
    by_contra hn
    exact hTZ k (Or.inl ⟨hTI k, hn⟩)
  have hTE (k : ℕ) : ∃ N, T k ∉ E N := by
    by_contra hn
    push Not at hn
    exact hTZ k (Or.inr (mem_iInter.mpr hn))
  choose M hM using hTE
  have hTL (k : ℕ) {N : ℕ} (hN : M k ≤ N) : T k ∈ I none \ E N :=
    ⟨hTI k, fun h' => hM k (hEanti hN h')⟩
  have hTlt (k : ℕ) : T k < τ none := (hTIoo k).2
  have hTlim : Tendsto T atTop (𝓝 (τ none)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun k => (le_max_right _ _).trans (hTIoo k).1.le) fun k => (hTlt k).le
    simpa using (tendsto_const_nhds (x := τ none)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hTw (k : ℕ) : Icc (T k) (T k) ⊆ I none := by
    rw [Icc_self]
    exact singleton_subset_iff.mpr (hTI k)
  have hTC (k : ℕ) : T k ∈ C.times none := by
    obtain ⟨n, hn⟩ := ((hconvE (M k)) (T k) (T k) (hTw k)).2.1.exists
    exact (hn.2 ⟨hTL k le_rfl, left_mem_Icc.mpr le_rfl⟩).2
  -- Claim 6.20.1 at every `T k`, combined by the diagonal argument
  let Q : ℕ → (ℕ → ℕ) → Prop := fun k ψ =>
    ∃ ρ : ProbabilityMeasure ((P none).flow.Slice ⟨T k, C.subset_domain none (hTC k)⟩),
      metricVariance ρ.toMeasure ρ.toMeasure ≤ ENNReal.ofReal (H * (τ none - T k)) ∧
      KernelRowsTendsto C ts x (hTC k) (fun n => κ₀ (ψ n)) ρ
  obtain ⟨d, hd, hdQ⟩ := exists_strictMono_diagonal (P := Q)
    (fun k ψ hψ => by
      obtain ⟨ψ', hψ', ρ, hρv, hρ⟩ := exists_kernelRowsTendsto_of_ballMass
        ((hconvE (M k)).comp_tendsto hψ.tendsto_atTop) (hκ₀.comp hψ).tendsto_atTop
        (fun n => hH (some n)) ts ht x hm hball (hTL k le_rfl) (hTC k) (hTlt k)
      exact ⟨ψ', hψ', ρ, hρv, hρ⟩)
    (fun k f _ hQ ψ hψ => by
      obtain ⟨ρ, hρv, hρ⟩ := hQ
      exact ⟨ρ, hρv, hρ.comp hψ.tendsto_atTop⟩)
  let κ : ℕ → ℕ := fun n => κ₀ (d n)
  have hκ : StrictMono κ := hκ₀.comp hd
  have hQ (k : ℕ) : ∃ ρ : ProbabilityMeasure
      ((P none).flow.Slice ⟨T k, C.subset_domain none (hTC k)⟩),
      metricVariance ρ.toMeasure ρ.toMeasure ≤ ENNReal.ofReal (H * (τ none - T k)) ∧
      KernelRowsTendsto C ts x (hTC k) κ ρ := by
    obtain ⟨ρ, hρv, hρ⟩ := hdQ k
    exact ⟨ρ, hρv, fun ε hε => eventually_of_eventually_add k (hρ ε hε)⟩
  choose ρ hρv hρ using hQ
  -- Theorem 6.13 at every `T k`, along a tail of the subsequence embedding `T k`
  have hB (k N₀ : ℕ) (hN₀ : M k ≤ N₀) : ∃ N : ℕ,
      ∃ hT : ∀ o, T k ∈ (C.reindex (Option.map fun n => κ (n + N))).times o,
      ∃ hTt : ∀ n, T k < (ts (κ (n + N)) : ℝ),
      ConjugateFlowConvergesWithinOnCompacts (C.reindex (Option.map fun n => κ (n + N)))
        (fun o => (P (o.map fun n => κ (n + N))).times ∩ Iic (T k))
        (fun _ => inter_subset_left)
        ((C.reindex (Option.map fun n => κ (n + N))).terminalFlow hT
          (terminalRows C ts x (fun n => κ (n + N)) hT (fun n => (hTt n).le) (ρ k)))
        ((I none \ E N₀) ∩ Iic (T k)) := by
    have hev1 : ∀ᶠ n in atTop, T k ∈ C.times (some (κ n)) :=
      (((hconvE N₀).comp_tendsto hd.tendsto_atTop) (T k) (T k) (hTw k)).2.1.mono
        fun n hn => (hn.2 ⟨hTL k hN₀, left_mem_Icc.mpr le_rfl⟩).1
    have hev2 : ∀ᶠ n in atTop, T k < (ts (κ n) : ℝ) :=
      (ht.comp hκ.tendsto_atTop).eventually (lt_mem_nhds (hTlt k))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and hev2)
    have hT : ∀ o, T k ∈ (C.reindex (Option.map fun n => κ (n + N))).times o := by
      rintro (_ | n)
      · exact hTC k
      · exact (hN (n + N) le_add_self).1
    have hTt : ∀ n, T k < (ts (κ (n + N)) : ℝ) := fun n => (hN (n + N) le_add_self).2
    exact ⟨N, hT, hTt, conjugateFlowConvergesWithinOnCompacts_terminalRows hI
      ((hconvE N₀).comp_tendsto (hd.tendsto_atTop.comp (tendsto_add_atTop_nat N))) ts x
      (hTL k hN₀) hT (fun n => (hTt n).le) (ρ k) ((hρ k).comp (tendsto_add_atTop_nat N))
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hρv k))⟩
  -- compatibility of the limits at two times
  have hcons (j k : ℕ) (hjk : T j ≤ T k) : (ρ j).toMeasure =
      (P none).flow.kernel ⟨T j, hTP j⟩ ⟨T k, hTP k⟩ hjk ∘ₘ (ρ k).toMeasure := by
    obtain ⟨N, hT, hTt, hconv⟩ := hB k (max (M j) (M k)) (le_max_right _ _)
    exact toMeasure_eq_kernel_comp ts x hT (fun n => (hTt n).le) (ρ k) hconv
      (hTL j (le_max_left _ _)) hjk (hTC j) (ρ j) ((hρ j).comp (tendsto_add_atTop_nat N))
  have hwd (s : ℝ) (hs : s ∈ (P none).times) (j k : ℕ) (hj : s ≤ T j) (hk : s ≤ T k) :
      (P none).flow.kernel ⟨s, hs⟩ ⟨T j, hTP j⟩ hj ∘ₘ (ρ j).toMeasure =
        (P none).flow.kernel ⟨s, hs⟩ ⟨T k, hTP k⟩ hk ∘ₘ (ρ k).toMeasure := by
    rcases le_total (T j) (T k) with hjk | hkj
    · rw [hcons j k hjk, Measure.comp_assoc, (P none).flow.kernel_comp]
    · rw [hcons k j hkj, Measure.comp_assoc, (P none).flow.kernel_comp]
  -- the glued conjugate heat flow on the open past of `τ none`
  have hex (s : ((P none).times ∩ Iio (τ none) : Set ℝ)) : ∃ k, (s : ℝ) ≤ T k :=
    (hTlim.eventually (lt_mem_nhds s.2.2)).exists.imp fun _ h => h.le
  choose kk hkk using hex
  let μ : ((P none).flow.restrict (inter_subset_left :
      (P none).times ∩ Iio (τ none) ⊆ (P none).times)).ConjugateHeatFlow :=
    { probability := fun s => ((P none).flow.kernel ⟨s, s.2.1⟩ ⟨T (kk s), hTP (kk s)⟩ (hkk s) ∘ₘ
        (ρ (kk s)).toMeasure).toProbabilityMeasure
      reproduction := fun s r hsr => by
        change (P none).flow.kernel ⟨s, s.2.1⟩ ⟨T (kk s), hTP (kk s)⟩ (hkk s) ∘ₘ
            (ρ (kk s)).toMeasure = (P none).flow.kernel ⟨s, s.2.1⟩ ⟨r, r.2.1⟩ hsr ∘ₘ
            ((P none).flow.kernel ⟨r, r.2.1⟩ ⟨T (kk r), hTP (kk r)⟩ (hkk r) ∘ₘ
              (ρ (kk r)).toMeasure)
        rw [Measure.comp_assoc, (P none).flow.kernel_comp]
        exact hwd s s.2.1 _ _ (hkk s) ((show (s : ℝ) ≤ r from hsr).trans (hkk r)) }
  -- (6.29), by journal Proposition 3.23 for the kernel mixtures
  have hvar (s : ((P none).times ∩ Iio (τ none) : Set ℝ)) :
      metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure ≤
        ENNReal.ofReal (H * (τ none - s)) := by
    have hsk := hkk s
    calc metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure
        = metricVariance ((P none).flow.kernel ⟨s, s.2.1⟩ ⟨T (kk s), hTP (kk s)⟩ hsk ∘ₘ
            (ρ (kk s)).toMeasure) ((P none).flow.kernel ⟨s, s.2.1⟩ ⟨T (kk s), hTP (kk s)⟩ hsk ∘ₘ
            (ρ (kk s)).toMeasure) := rfl
      _ ≤ metricVariance (ρ (kk s)).toMeasure (ρ (kk s)).toMeasure +
          ENNReal.ofReal (H * (T (kk s) - s)) :=
        metricVariance_comp_kernel_le _ _ _ _ fun y z =>
          hH none ⟨s, s.2.1⟩ ⟨T (kk s), hTP (kk s)⟩ hsk y z
      _ ≤ ENNReal.ofReal (H * (τ none - T (kk s))) + ENNReal.ofReal (H * (T (kk s) - s)) :=
        add_le_add (hρv (kk s)) le_rfl
      _ = ENNReal.ofReal (H * (τ none - s)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg H.coe_nonneg (sub_nonneg.mpr (hTlt _).le))
          (mul_nonneg H.coe_nonneg (sub_nonneg.mpr hsk))]
        congr 1
        ring
  -- (6.30), window by window
  refine ⟨κ, hκ, μ, hvar, ?_⟩
  intro a b hab
  obtain ⟨k, hk⟩ : ∃ k, Icc a b ⊆ Iic (T k) := by
    by_cases hab' : a ≤ b
    · obtain ⟨k, hk⟩ := (hTlim.eventually (lt_mem_nhds (hab ⟨hab', le_rfl⟩).2)).exists
      exact ⟨k, fun s hs => hs.2.trans hk.le⟩
    · exact ⟨0, fun s hs => absurd (hs.1.trans hs.2) hab'⟩
  obtain ⟨N, hT, hTt, hconv⟩ := hB k (M k) le_rfl
  have habI : Icc a b ⊆ I none := fun s hs => (P none).subset (hab hs).1
  have hJ : J ∩ Icc a b ⊆ (I none \ E (M k)) ∩ A := by
    obtain ⟨n, hn⟩ := (h a b habI).2.1.exists
    intro s hs
    exact ⟨(hE (M k)).2 ⟨hs.1, habI hs.2⟩, C.subset_ambient none (hn.2 hs).2⟩
  exact ConjugateFlowConvergesWithin.of_reindex_add C inter_subset_left
    (S := fun o => (P o).times ∩ Iio (τ o)) (fun _ => inter_subset_left)
    (kernelFlows ts x hτ μ) N
    (conjugateFlowConvergesWithin_kernelFlows ts x hτ hT hTt (hTlt k) (ρ k) hconv μ
      (fun s hs hsT => hwd s hs.1 _ _ (hkk ⟨s, hs⟩) hsT) (fun s hs => ⟨(hab hs).1, hk hs⟩) hJ)

/-- **Journal Theorem 6.20** (compactness of sequences of points), for a time function `τ` of
the indices. Let metric flow pairs over an interval limit domain converge within a
correspondence on compact time-intervals, uniformly over `J`, all flows being `H`-concentrated.
Let points `x n` at times `ts n → τ none` have primal transport distance at most `D` from the
distinguished conjugate heat flows, where `τ (some n) = ts n`, the limit time `τ none` lies in
the limit domain `I none` (it need not be a time of the limit pair), and the limit domain
contains a time before `τ none`. Then along a subsequence `κ` there is a conjugate heat flow
`μ` on the open past of `τ none` in the limit flow such that
* (6.29) its variance at every time `s` is at most `H (τ none - s)`;
* (6.30) the backward kernel flows of the points `x (κ k)` on the open pasts of their times
  converge to `μ` within the reindexed correspondence on compact time-intervals, uniformly
  over `J`.

The transport bound gives the ball-mass bound with mass `1/2` (Markov's inequality,
`eventually_le_measure_ball_of_wassersteinOnePrimal_le`), so this is the special case of
`ConvergesWithinOnCompacts.exists_kernelFlows_limit_of_ballMass`. -/
theorem ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_indexed
    (hI : (I none).OrdConnected) {J : Set ℝ} (h : ConvergesWithinOnCompacts P C J) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) (ts : ∀ n, (P (some n)).times)
    {τ : Option ℕ → ℝ} (hτ : ∀ n, τ (some n) = ts n)
    (ht : Tendsto (fun n => (ts n : ℝ)) atTop (𝓝 (τ none))) (hτI : τ none ∈ I none)
    (hpast : ∃ s ∈ I none, s < τ none) (x : ∀ n, (P (some n)).flow.Slice (ts n))
    {D : ℝ} (hD : ∀ n, wassersteinOnePrimal (Measure.dirac (x n)).toProbabilityMeasure
      ((P (some n)).conjugate.probability (ts n)) ≤ ENNReal.ofReal D) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μ : ((P none).flow.restrict (inter_subset_left :
        (P none).times ∩ Iio (τ none) ⊆ (P none).times)).ConjugateHeatFlow,
      (∀ s, metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure ≤
        ENNReal.ofReal (H * (τ none - s))) ∧
      ConjugateFlowConvergesWithinOnCompacts (C.reindex (Option.map κ))
        (fun o => (P (o.map κ)).times ∩ Iio (τ (o.map κ))) (fun _ => inter_subset_left)
        (fun o => match o with
          | none => μ
          | some k => kernelFlowFrom (P (some (κ k))).flow (ts (κ k)) (x (κ k))
              inter_subset_left fun _ hs => (hs.2.trans_eq (hτ (κ k))).le) J := by
  obtain ⟨κ, hκ, μ, hvar, hconv⟩ := h.exists_kernelFlows_limit_of_ballMass hI hH ts hτ ht hτI
    hpast x (by norm_num : (0 : ℝ≥0∞) < 2⁻¹)
    (eventually_le_measure_ball_of_wassersteinOnePrimal_le ts x hD)
  exact ⟨κ, hκ, μ, hvar, hconv.congr_flows fun o => by cases o <;> rfl⟩

/-- **Journal Theorem 6.20** (compactness of sequences of points). Let metric flow pairs over an
interval limit domain converge within a correspondence on compact time-intervals, uniformly
over `J`, all flows being `H`-concentrated. Let points `x n` at times `ts n → tlim` have primal
transport distance at most `D` from the distinguished conjugate heat flows, where the limit time
`tlim` lies in the limit domain `I none` (it need not be a time of the limit pair), and let the
limit domain contain a time before `tlim`. Then along a subsequence `κ` there is a conjugate
heat flow `μ` on the open past of `tlim` in the limit flow such that
* (6.29) its variance at every time `s` is at most `H (tlim - s)`, so it tends to zero as
  `s ↗ tlim`;
* (6.30) the backward kernel flows of the points `x (κ k)` on the open pasts of their times
  converge to `μ` within the reindexed correspondence on compact time-intervals, uniformly
  over `J`. -/
theorem ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit (hI : (I none).OrdConnected)
    {J : Set ℝ} (h : ConvergesWithinOnCompacts P C J) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) (ts : ∀ n, (P (some n)).times) {tlim : ℝ}
    (ht : Tendsto (fun n => (ts n : ℝ)) atTop (𝓝 tlim)) (htlim : tlim ∈ I none)
    (hpast : ∃ s ∈ I none, s < tlim) (x : ∀ n, (P (some n)).flow.Slice (ts n))
    {D : ℝ} (hD : ∀ n, wassersteinOnePrimal (Measure.dirac (x n)).toProbabilityMeasure
      ((P (some n)).conjugate.probability (ts n)) ≤ ENNReal.ofReal D) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μ : ((P none).flow.restrict (inter_subset_left :
        (P none).times ∩ Iio tlim ⊆ (P none).times)).ConjugateHeatFlow,
      (∀ s, metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure ≤
        ENNReal.ofReal (H * (tlim - s))) ∧
      ConjugateFlowConvergesWithinOnCompacts (C.reindex (Option.map κ))
        (fun o => (P (o.map κ)).times ∩ Iio ((o.map κ).elim tlim fun n => (ts n : ℝ)))
        (fun _ => inter_subset_left)
        (fun o => match o with
          | none => μ
          | some k => kernelFlowFrom (P (some (κ k))).flow (ts (κ k)) (x (κ k))
              inter_subset_left fun _ hs => hs.2.le) J :=
  h.exists_kernelFlowFrom_limit_indexed hI hH ts (τ := fun o => o.elim tlim fun n => (ts n : ℝ))
    (fun _ => rfl) ht htlim hpast x hD

/-- **Journal Theorem 6.20** when the limit time is an actual time `t none` of the limit pair:
the special case of `ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit` with
`tlim = t none` and `ts n = t (some n)`. -/
theorem ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_of_mem_times
    (hI : (I none).OrdConnected) {J : Set ℝ} (h : ConvergesWithinOnCompacts P C J) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) (t : ∀ o, (P o).times)
    (ht : Tendsto (fun n => (t (some n) : ℝ)) atTop (𝓝 (t none)))
    (hpast : ∃ s ∈ I none, s < t none) (x : ∀ n, (P (some n)).flow.Slice (t (some n)))
    {D : ℝ} (hD : ∀ n, wassersteinOnePrimal (Measure.dirac (x n)).toProbabilityMeasure
      ((P (some n)).conjugate.probability (t (some n))) ≤ ENNReal.ofReal D) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μ : ((P none).flow.restrict (inter_subset_left :
        (P none).times ∩ Iio (t none : ℝ) ⊆ (P none).times)).ConjugateHeatFlow,
      (∀ s, metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure ≤
        ENNReal.ofReal (H * (t none - s))) ∧
      ConjugateFlowConvergesWithinOnCompacts (C.reindex (Option.map κ))
        (fun o => (P (o.map κ)).times ∩ Iio (t (o.map κ) : ℝ)) (fun _ => inter_subset_left)
        (fun o => match o with
          | none => μ
          | some k => kernelFlowFrom (P (some (κ k))).flow (t (some (κ k))) (x (κ k))
              inter_subset_left fun _ hs => hs.2.le) J :=
  h.exists_kernelFlowFrom_limit_indexed hI hH (fun n => t (some n)) (τ := fun o => (t o : ℝ))
    (fun _ => rfl) ht ((P none).subset (t none).2) hpast x hD

/-- **Journal Theorem 6.20**, with (6.29) stated literally as the limit of the variances of the
limit flow as `s ↗ tlim` within its domain, together with (6.30). The limit time `tlim` lies in
the limit domain `I none`; it need not be a time of the limit pair. -/
theorem ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_tendsto
    (hI : (I none).OrdConnected) {J : Set ℝ} (h : ConvergesWithinOnCompacts P C J) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) (ts : ∀ n, (P (some n)).times) {tlim : ℝ}
    (ht : Tendsto (fun n => (ts n : ℝ)) atTop (𝓝 tlim)) (htlim : tlim ∈ I none)
    (hpast : ∃ s ∈ I none, s < tlim) (x : ∀ n, (P (some n)).flow.Slice (ts n))
    {D : ℝ} (hD : ∀ n, wassersteinOnePrimal (Measure.dirac (x n)).toProbabilityMeasure
      ((P (some n)).conjugate.probability (ts n)) ≤ ENNReal.ofReal D) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μ : ((P none).flow.restrict (inter_subset_left :
        (P none).times ∩ Iio tlim ⊆ (P none).times)).ConjugateHeatFlow,
      Tendsto (fun s => metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure)
        (comap ((↑) : ((P none).times ∩ Iio tlim : Set ℝ) → ℝ) (𝓝[<] tlim)) (𝓝 0) ∧
      ConjugateFlowConvergesWithinOnCompacts (C.reindex (Option.map κ))
        (fun o => (P (o.map κ)).times ∩ Iio ((o.map κ).elim tlim fun n => (ts n : ℝ)))
        (fun _ => inter_subset_left)
        (fun o => match o with
          | none => μ
          | some k => kernelFlowFrom (P (some (κ k))).flow (ts (κ k)) (x (κ k))
              inter_subset_left fun _ hs => hs.2.le) J := by
  obtain ⟨κ, hκ, μ, hvar, hconv⟩ := h.exists_kernelFlowFrom_limit hI hH ts ht htlim hpast x hD
  exact ⟨κ, hκ, μ, tendsto_zero_of_le_ofReal_mul_sub _ hvar, hconv⟩

/-- **Journal Theorem 6.20** with (6.29) as a limit, when the limit time is an actual time
`t none` of the limit pair: the special case of
`ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_tendsto` with `tlim = t none`. -/
theorem ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_tendsto_of_mem_times
    (hI : (I none).OrdConnected) {J : Set ℝ} (h : ConvergesWithinOnCompacts P C J) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) (t : ∀ o, (P o).times)
    (ht : Tendsto (fun n => (t (some n) : ℝ)) atTop (𝓝 (t none)))
    (hpast : ∃ s ∈ I none, s < t none) (x : ∀ n, (P (some n)).flow.Slice (t (some n)))
    {D : ℝ} (hD : ∀ n, wassersteinOnePrimal (Measure.dirac (x n)).toProbabilityMeasure
      ((P (some n)).conjugate.probability (t (some n))) ≤ ENNReal.ofReal D) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μ : ((P none).flow.restrict (inter_subset_left :
        (P none).times ∩ Iio (t none : ℝ) ⊆ (P none).times)).ConjugateHeatFlow,
      Tendsto (fun s => metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure)
        (comap ((↑) : ((P none).times ∩ Iio (t none : ℝ) : Set ℝ) → ℝ) (𝓝[<] (t none : ℝ)))
        (𝓝 0) ∧
      ConjugateFlowConvergesWithinOnCompacts (C.reindex (Option.map κ))
        (fun o => (P (o.map κ)).times ∩ Iio (t (o.map κ) : ℝ)) (fun _ => inter_subset_left)
        (fun o => match o with
          | none => μ
          | some k => kernelFlowFrom (P (some (κ k))).flow (t (some (κ k))) (x (κ k))
              inter_subset_left fun _ hs => hs.2.le) J := by
  obtain ⟨κ, hκ, μ, hvar, hconv⟩ :=
    h.exists_kernelFlowFrom_limit_of_mem_times hI hH t ht hpast x hD
  exact ⟨κ, hκ, μ, tendsto_zero_of_le_ofReal_mul_sub _ hvar, hconv⟩
end Bamler.MetricFlowPair

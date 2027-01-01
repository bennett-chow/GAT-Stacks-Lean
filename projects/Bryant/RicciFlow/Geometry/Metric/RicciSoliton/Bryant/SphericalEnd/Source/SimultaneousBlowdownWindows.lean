/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ActualBlowdownWindow
import RicciFlow.Bamler.MetricFlow.TangentFlowConvergence
import RicciFlow.Bamler.MetricFlow.PairQuotientMetric
import RicciFlow.Bamler.MetricFlow.PairSingletonTerminal

/-! # A single blowdown sequence across all integral depths -/

noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology NNReal ENNReal
namespace BryantBlueprint.SphericalEnd
universe u

/-- A diagonal subsequence for countably many convergences with limits
in possibly different classes. The tail at each stage remains in the range
of that stage and its index within the stage tends to infinity. -/
theorem exists_simultaneous_subsequential_limits {X : ℕ → Type*}
    (D : ∀ k, ℕ → X k → ℝ≥0∞) (B : ∀ k, X k → Prop)
    (hex : ∀ k (a : ℕ → ℕ), StrictMono a → ∃ b : ℕ → ℕ, StrictMono b ∧
      ∃ x : X k, B k x ∧ Tendsto (fun i => D k (a (b i)) x) atTop (𝓝 0)) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ k, ∃ x : X k, B k x ∧
      Tendsto (fun i => D k (d i) x) atTop (𝓝 0) := by
  classical
  let S := {a : ℕ → ℕ // StrictMono a}
  have hx (k : ℕ) (a : S) : ∃ b : S, ∃ x : X k, B k x ∧
      Tendsto (fun i => D k (a.val (b.val i)) x) atTop (𝓝 0) := by
    obtain ⟨b, hb, x, hx⟩ := hex k a.val a.2
    exact ⟨⟨b, hb⟩, x, hx⟩
  choose next model good conv using hx
  let seq : ℕ → S := Nat.rec ⟨id, strictMono_id⟩
    (fun k a => ⟨a.val ∘ (next k a).val, a.2.comp (next k a).2⟩)
  have hstep (k n : ℕ) : (seq (k+1)).val n = (seq k).val ((next k (seq k)).val n) := rfl
  have nested {k i : ℕ} (hki : k ≤ i) : range (seq i).val ⊆ range (seq k).val := by
    induction i, hki using Nat.le_induction with
    | base => exact subset_rfl
    | succ i _ hi =>
      rintro _ ⟨n,rfl⟩
      exact hi ⟨(next i (seq i)).val n,rfl⟩
  let d (i : ℕ) := (seq (i+1)).val i
  have hd : StrictMono d := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact ((seq (i+1)).2 (Nat.lt_succ_self i)).trans_le
      ((seq (i+1)).2.monotone ((next (i+1) (seq (i+1))).2.id_le (i+1)))
  refine ⟨d, hd, fun k => ⟨model k (seq k), good k (seq k), ?_⟩⟩
  let a := (seq (k+1)).val
  let b := fun i => Function.invFun a (d i)
  have heq : ∀ᶠ i in atTop, a (b i) = d i := by
    filter_upwards [eventually_ge_atTop k] with i hi
    exact Function.invFun_eq (nested (Nat.succ_le_succ hi) (mem_range_self i))
  have hb : Tendsto b atTop atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    filter_upwards [heq, hd.tendsto_atTop.eventually (eventually_ge_atTop (a N))] with i hi hN
    exact (seq (k+1)).2.le_iff_le.mp (hN.trans_eq hi.symm)
  have hlim : Tendsto (fun i => D k (a i) (model k (seq k))) atTop (𝓝 0) := conv k (seq k)
  exact (hlim.comp hb).congr' (heq.mono fun _ h => congrArg (fun n => D k n _) h)

/-- The closed past of integral depth `k+1` avoids a degenerate first interval. -/
abbrev blowdownWindow (k : ℕ) := Icc (-((k : ℝ) + 1)) 0

theorem monotone_blowdownWindow : Monotone blowdownWindow := by
  intro k n hkn
  exact Icc_subset_Icc (neg_le_neg (add_le_add_left (Nat.cast_le.mpr hkn) 1)) le_rfl

/-- For any scale sequence one subsequence realizes actual concentrated
finite-window limits at *all* positive integral depths simultaneously. -/
theorem exists_simultaneous_blowdownWindows {I : Set ℝ} (F : MetricFlow.{u} I)
    (t : I) (ht : Iic (t : ℝ) ⊆ I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (x : F.Slice t) (l : ℕ → ℝ≥0) [h : ∀ i, NeZero (l i)] :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ Q : ∀ k, MetricFlowPair.{u} (blowdownWindow k),
      ∀ k, (Q k).HasSingletonSlice 0 ∧ (Q k).flow.IsHConcentrated H ∧
        (∀ v, (Q k).conjugate.variance v ≤ ENNReal.ofReal ((H : ℝ) * -(v : ℝ))) ∧
        Tendsto (fun n => fDistance
          (actualBlowdownPair F t ht (l (σ n)) x ((k : ℝ) + 1)) (Q k) ∅) atTop (𝓝 0) := by
  classical
  let B (k : ℕ) (Q : MetricFlowPair.{u} (blowdownWindow k)) :=
    Q.HasSingletonSlice 0 ∧ Q.flow.IsHConcentrated H ∧
      ∀ v, Q.conjugate.variance v ≤ ENNReal.ofReal ((H : ℝ) * -(v : ℝ))
  let D (k i : ℕ) (Q : MetricFlowPair.{u} (blowdownWindow k)) :=
    fDistance (actualBlowdownPair F t ht (l i) x ((k : ℝ) + 1)) Q ∅
  have hx (k : ℕ) (a : ℕ → ℕ) (_ : StrictMono a) : ∃ b : ℕ → ℕ, StrictMono b ∧
      ∃ Q, B k Q ∧ Tendsto (fun i => D k (a (b i)) Q) atTop (𝓝 0) := by
    let la := l ∘ a
    let : ∀ n, NeZero (la n) := fun n => h (a n)
    obtain ⟨b, hb, Q, hQ, _, hH, hv, hc⟩ := exists_actualBlowdownWindow_limit F t ht x hF la
      (show 0 < (k : ℝ) + 1 by positivity) countable_empty (empty_subset _)
    exact ⟨b, hb, Q, ⟨hQ, hH, hv⟩, hc⟩
  obtain ⟨σ,hσ,hmodels⟩ := exists_simultaneous_subsequential_limits D B hx
  choose Q hQ hconv using hmodels
  exact ⟨σ,hσ,Q,fun k => ⟨(hQ k).1,(hQ k).2.1,(hQ k).2.2,hconv k⟩⟩

end BryantBlueprint.SphericalEnd

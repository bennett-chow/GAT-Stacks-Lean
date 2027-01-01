/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeTangent

/-! # Fixed good times without prior retained-time convergence

Select intrinsic comparisons with summable error from one weak tangent.
Both missing-domain times and the individual exceptional sets enter the
Borel--Cantelli estimate. Almost every fixed time in the original test
window is eventually an actual good time of these comparisons.
-/
open Set Filter MeasureTheory Bamler MetricFlow
open scoped NNReal ENNReal Topology
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (p : F.Slice t)
  (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (l : ℝ≥0) [NeZero l] (T : ℝ)

abbrev staticLeft := (F.rescaledPointedPair t p l).restrict (tangentWindow_subset_domain I t l T)
abbrev staticRight := Q.restrict (tangentWindow_subset_Iic I t l T)

/-- A packaged genuine comparison at one scale and window, with the
chosen radius in the type. No times are initially retained. -/
structure StaticPastComparison (r : ℝ) where
  C : MetricFlowPair.BinaryCorrespondence.{u,u} (staticLeft F t p l T) (staticRight t Q l T)
  D : C.AdmissibleComparison false true (staticLeft F t p l T).conjugate
    (staticRight t Q l T).conjugate ∅ r

variable {F t p Q l T}

def StaticPastComparison.good {r : ℝ} (B : StaticPastComparison F t p Q l T r) : Set ℝ :=
  tangentWindow I t l T \ B.D.exceptional

/-- From the very definition of a native weak tangent one can pass to
a subsequence with arbitrarily small genuine comparisons at almost every
fixed time of a prescribed finite window. -/
theorem exists_comparison_good_ae_of_tangent
    {scale : ℕ → ℝ≥0} [∀ n, NeZero (scale n)] (ht : F.IsTangentFlowAlong t p Q scale)
    (hT : 0 < T) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ B : ∀ n : ℕ, StaticPastComparison F t p Q (scale (σ n)) T ((1/2 : ℝ)^n),
        ∀ᵐ u : ℝ, u ∈ Icc (-T) 0 → ∀ᶠ n in atTop, u ∈ (B n).good := by
  let r := fun n : ℕ => (1/2 : ℝ)^n
  have hr (n : ℕ) : 0 < r n := pow_pos (by norm_num) _
  have hall (n : ℕ) : ∀ᶠ k in atTop,
      F.tangentDistance t p Q (scale k) T < ENNReal.ofReal (r n) ∧
      volume (Icc (-T) 0 \ tangentWindow I t (scale k) T) < ENNReal.ofReal (r n) :=
    ((ht.2.1 T hT).eventually_lt_const (ENNReal.ofReal_pos.mpr (hr n))).and
      ((ht.2.2 T hT).eventually_lt_const (ENNReal.ofReal_pos.mpr (hr n)))
  obtain ⟨σ, hσ, h⟩ := Filter.extraction_forall_of_frequently (fun n => (hall n).frequently)
  have hb (n : ℕ) : Nonempty (StaticPastComparison F t p Q (scale (σ n)) T (r n)) := by
    obtain ⟨C, s, ⟨D⟩, hs⟩ := (MetricFlowPair.fDistance_lt_iff_comparison _ _ _).mp (h n).1
    exact ⟨⟨C, D.monoRadius ((ENNReal.ofReal_lt_ofReal_iff (hr n)).mp hs).le⟩⟩
  let B := fun n => Classical.choice (hb n)
  let Z := fun n => (Icc (-T) 0 \ tangentWindow I t (scale (σ n)) T) ∪ (B n).D.exceptional
  have hmass (n : ℕ) : volume (Z n) ≤ ENNReal.ofReal (r n) + ENNReal.ofReal (r n) := by
    apply (measure_union_le ..).trans (add_le_add (h n).2.le _)
    apply (B n).D.volume_le.trans (ENNReal.ofReal_le_ofReal _)
    have hle : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [hr n]
  have hsum : (∑' n, ENNReal.ofReal (r n)) ≠ ⊤ := by
    simp only [r, ENNReal.ofReal_pow (by norm_num : 0 ≤ (1/2 : ℝ))]
    rw [ENNReal.tsum_geometric]
    apply ENNReal.inv_ne_top.mpr
    apply (tsub_pos_iff_lt.mpr _).ne'
    simp
  have hZ : volume (limsup Z atTop) = 0 := by
    apply measure_limsup_atTop_eq_zero
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hmass)
    rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨hsum,hsum⟩
  refine ⟨σ, hσ, B, ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr hZ] with u hu hwin
  have hh : ∀ᶠ n in atTop, u ∉ Z n := not_frequently.mp fun hN =>
    hu ((mem_limsup_iff_frequently_mem).mpr hN)
  filter_upwards [hh] with n hn
  exact ⟨by by_contra h'; exact hn (Or.inl ⟨hwin,h'⟩), fun h' => hn (Or.inr h')⟩

end
end BryantBlueprint.SphericalEnd

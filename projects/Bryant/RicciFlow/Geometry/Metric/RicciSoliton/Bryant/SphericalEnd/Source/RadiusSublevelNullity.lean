/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.WeakParabolicNullity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.TerminalParabolicExhaustion

/-! # Nullity of the zero-curvature-radius set on the entire tangent

We use the codimension-one sublevel covering exponent with error one half.
All centers in a covering belong to the same terminal neighborhood. This
allows one mass constant on each compact time band for all the coverings.
-/
noncomputable section
open Set Filter MeasureTheory Bamler
open scoped ENNReal NNReal Topology
namespace BryantBlueprint
universe u
variable {F : MetricFlow.{u} (Iic (0 : ℝ))}

/-- The dimension-four, splitting-codimension-one part of the original
radius sublevel covers, localized on the integer terminal neighborhoods. -/
def HasTerminalSublevelCovers (p : F.Slice ⟨0, mem_Iic.mpr le_rfl⟩)
    (R : F.SpaceTime → ℝ≥0∞) : Prop :=
  ∀ m n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ A : ℝ, ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) ε →
    let V := {z : F.SpaceTime | (z.time : ℝ) < 0 ∧ R z ≤ (r : ℝ≥0∞)} ∩
      F.terminalNeighborhood p m n
    ∃ c : Finset F.SpaceTime, (c : Set _) ⊆ V ∧
      (c.card : ℝ) ≤ A * (r : ℝ) ^ (-5 - 1 / 2 : ℝ) ∧
      ∀ z ∈ V, ∃ q ∈ c, ∃ hq : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Iic (0 : ℝ),
        z ∈ F.parabolicBall q r hq

/-- Uniform four-dimensional mass bound on every strictly negative time band. -/
def HasLocalFourthPowerMass (ν : F.ConjugateHeatFlow) : Prop :=
  ∀ u v q : ℝ, u ≤ v → v < 0 → ∃ D : ℝ, 0 ≤ D ∧
    ∀ (z : F.SpaceTime), q ≤ (z.time : ℝ) →
    ∀ (s : Iic (0 : ℝ)), (s : ℝ) ∈ Icc u v → ∀ r : ℝ≥0, (r : ℝ)^2 ≤ 1 / 4 →
    ∀ hb : (z.time : ℝ) - (r^2 : ℝ≥0) ∈ Iic (0 : ℝ),
      (ν.probability s).toMeasure.real (parabolicBallSlice F s z r hb) ≤ D * (r : ℝ)^4

private theorem exists_positive_small_scales (ε : ℝ) (he : 0 < ε) :
    ∃ r : ℕ → ℝ≥0, (∀ i, (r i : ℝ) ∈ Ioc (0 : ℝ) ε ∧ (r i : ℝ)^2 ≤ 1 / 4) ∧
      Tendsto (fun i => (r i : ℝ)) atTop (𝓝 0) := by
  let b := min ε (1/2 : ℝ)
  have hb : 0 < b := lt_min he (by norm_num)
  let r (i : ℕ) : ℝ≥0 := ⟨b / ((i : ℝ) + 1), by positivity⟩
  refine ⟨r, ?_, ?_⟩
  · intro i
    have hpos : 0 < (r i : ℝ) := div_pos hb (by positivity)
    have hle : (r i : ℝ) ≤ b :=
      (div_le_iff₀ (by positivity : 0 < (i : ℝ) + 1)).mpr
        (le_mul_of_one_le_right hb.le (by linarith [Nat.cast_nonneg (α := ℝ) i]))
    refine ⟨⟨hpos, hle.trans (min_le_left _ _)⟩, ?_⟩
    have hhalf := hle.trans (min_le_right ε (1/2 : ℝ))
    nlinarith [mul_nonneg (sub_nonneg.mpr hhalf) (show 0 ≤ 1/2 + (r i : ℝ) by positivity)]
  · change Tendsto (fun i : ℕ => b / ((i : ℝ) + 1)) atTop (𝓝 0)
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul b

/-- Codimension one suffices for almost-every-time kernel nullity on each
compact strictly negative band, at every later pole, with the original radius. -/
theorem ae_kernel_null_zero_radius_on_band {H : ℝ≥0} (hc : F.IsHConcentrated H)
    (ν : F.ConjugateHeatFlow) (p : F.Slice ⟨0, mem_Iic.mpr le_rfl⟩)
    (R : F.SpaceTime → ℝ≥0∞) (hcover : HasTerminalSublevelCovers p R)
    (hmass : HasLocalFourthPowerMass ν) (u v : ℝ) (huv : u ≤ v) (hv : v < 0) :
    ∀ᵐ t : ℝ, ∀ ht : t ∈ Iic (0 : ℝ), t ∈ Icc u v →
      ∀ (s : Iic (0 : ℝ)) (x : F.Slice s) (hts : (⟨t,ht⟩ : Iic (0 : ℝ)) < s),
        (F.kernelProbability ⟨t,ht⟩ s hts.le x).toMeasure
          {y | R ⟨⟨t,ht⟩,y⟩ = 0} = 0 := by
  let E : Set F.SpaceTime := {z | R z = 0}
  let t₀ : Iic (0 : ℝ) := ⟨0, mem_Iic.mpr le_rfl⟩
  have hloc (m n : ℕ) : ∀ᵐ t : ℝ, ∀ ht : t ∈ Iic (0 : ℝ), t ∈ Icc u v →
      ∀ (s : Iic (0 : ℝ)) (x : F.Slice s) (hts : (⟨t,ht⟩ : Iic (0 : ℝ)) < s),
        (F.kernelProbability ⟨t,ht⟩ s hts.le x).toMeasure
          {y | (⟨⟨t,ht⟩,y⟩ : F.SpaceTime) ∈ E ∩ F.terminalNeighborhood p m n} = 0 := by
    obtain ⟨ε, hε, A, hA⟩ := hcover m n
    obtain ⟨D, hD, hd⟩ := hmass u v (-(m : ℝ)) huv hv
    obtain ⟨r, hr, hr0⟩ := exists_positive_small_scales ε hε
    apply (ae_time_all_later_kernel_null_of_conjugate_parabolic_covers F ν t₀
      (E ∩ F.terminalNeighborhood p m n) (Icc u v) (1 / 2) A D (by norm_num) hD
      r (fun i => (hr i).1.1) hr0 ?_).mono
    · intro t h ht hband s x hts
      exact h ht hband (show t < 0 from hband.2.trans_lt hv) s x hts
    · intro i
      obtain ⟨c, hcV, hcard, hcov⟩ := hA (r i) (hr i).1
      have htq (q : c) : (q.val.time : ℝ) - (r i ^ 2 : ℝ≥0) ∈ Iic (0 : ℝ) :=
        (sub_le_self _ (NNReal.coe_nonneg _)).trans q.val.time.2
      refine ⟨c, htq, hcard, ?_, ?_⟩
      · intro z hz _ hzt
        have hrz : R z ≤ (r i : ℝ≥0∞) := by rw [show R z = 0 from hz.1]; exact bot_le
        obtain ⟨q, hq, _, hmem⟩ := hcov z ⟨⟨hzt, hrz⟩, hz.2⟩
        exact ⟨⟨q, hq⟩, hmem⟩
      · intro s hs _ q
        have hlow := (hcV q.property).2.choose
        change (0 : ℝ) - (m : ℝ≥0) ≤ (q.val.time : ℝ) at hlow
        have hm : -(m : ℝ) ≤ (q.val.time : ℝ) := by
          simpa only [zero_sub, NNReal.coe_natCast] using hlow
        exact hd q.val hm s hs (r i) (hr i).2 (htq q)
  have hall := (ae_all_iff.mpr fun m : ℕ => ae_all_iff.mpr (hloc m))
  filter_upwards [hall] with t h
  intro ht hband s x hts
  exact F.slice_null_of_terminalNeighborhoods hc p E ⟨t,ht⟩ _
    (fun m n => h m n ht hband s x hts)

/-- There is one conull set of negative times that works simultaneously for
every later pole of the flow. -/
theorem ae_kernel_null_zero_radius {H : ℝ≥0} (hc : F.IsHConcentrated H)
    (ν : F.ConjugateHeatFlow) (p : F.Slice ⟨0, mem_Iic.mpr le_rfl⟩)
    (R : F.SpaceTime → ℝ≥0∞) (hcover : HasTerminalSublevelCovers p R)
    (hmass : HasLocalFourthPowerMass ν) :
    ∀ᵐ t : ℝ, ∀ ht : t ∈ Iic (0 : ℝ), t < 0 →
      ∀ (s : Iic (0 : ℝ)) (x : F.Slice s) (hts : (⟨t, ht⟩ : Iic (0 : ℝ)) < s),
        (F.kernelProbability ⟨t, ht⟩ s hts.le x).toMeasure {y | R ⟨⟨t, ht⟩, y⟩ = 0} = 0 := by
  have h (a b : ℚ) : ∀ᵐ t : ℝ, ∀ ht : t ∈ Iic (0 : ℝ),
      (a : ℝ) ≤ b → (b : ℝ) < 0 → t ∈ Icc (a : ℝ) (b : ℝ) →
      ∀ (s : Iic (0 : ℝ)) (x : F.Slice s) (hts : (⟨t, ht⟩ : Iic (0 : ℝ)) < s),
        (F.kernelProbability ⟨t, ht⟩ s hts.le x).toMeasure {y | R ⟨⟨t, ht⟩, y⟩ = 0} = 0 := by
    by_cases hab : (a : ℝ) ≤ b
    · by_cases hb : (b : ℝ) < 0
      · filter_upwards [ae_kernel_null_zero_radius_on_band hc ν p R hcover hmass a b hab hb]
          with t hgood
        exact fun ht _ _ => hgood ht
      · exact Eventually.of_forall fun _ _ _ hb' => (hb hb').elim
    · exact Eventually.of_forall fun _ _ hab' => (hab hab').elim
  have hall := ae_all_iff.mpr fun a : ℚ => ae_all_iff.mpr (h a)
  filter_upwards [hall] with t hgood
  intro ht hneg
  obtain ⟨a, ha, hat⟩ := exists_rat_btwn (show t - 1 < t by linarith)
  obtain ⟨b, htb, hb⟩ := exists_rat_btwn hneg
  exact hgood a b ht (hat.le.trans htb.le) hb ⟨hat.le, htb.le⟩

end BryantBlueprint

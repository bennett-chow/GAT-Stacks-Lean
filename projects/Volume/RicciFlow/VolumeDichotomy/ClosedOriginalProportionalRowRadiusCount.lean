/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalRowCover
import RicciFlow.VolumeDichotomy.ClosedCoverStratumCount
import RicciFlow.VolumeDichotomy.ClosedSliceNashWindow

/-! # Uniform proportional thresholds for the physical radius on a terminal window -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Both the counting constant and the fraction of the covering scale used as the
physical curvature threshold are uniform on the original window, for all smaller radii. -/
theorem original_row_proportional_radius_power_covers (hdim : Module.finrank ℝ E = 4)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (s : Iio h) (A d : ℝ≥0) (hd : 2 < d) :
    ∃ K : ℝ, 0 < K ∧ ∃ c : ℝ≥0, 0 < c ∧
      ∀ r : ℝ≥0, 0 < r → r < 1 → ∃ k : ℕ,
        (k : ℝ) ≤ K * (r : ℝ) ^ (-(d : ℝ)) ∧ P.RowWindowCover s A r k
          (fun n => {z | P.rowCurvatureRadius n z ≤ (c * r : ℝ≥0)}) := by
  let T : ℝ≥0 := ⟨h-s, sub_nonneg.mpr s.2.le⟩
  let R : ℝ≥0 := A+T+3
  have hR1 : 1 ≤ R := by dsimp [R]; linarith only [(bot_le : 0 ≤ A), (bot_le : 0 ≤ T)]
  have hR : 0 < (R : ℝ) := by exact_mod_cast zero_lt_one.trans_le hR1
  have hA : A+1 ≤ R := by dsimp [R]; linarith only [(bot_le : 0 ≤ T)]
  have hTR : T+1 ≤ R := by dsimp [R]; linarith only [(bot_le : 0 ≤ A)]
  have hR2 : R ≤ R^2 := by simpa only [pow_two, mul_one] using
    mul_le_mul_of_nonneg_left hR1 (bot_le : 0 ≤ R)
  have hR1' : (1 : ℝ) ≤ (R : ℝ)^2 := by exact_mod_cast hR1.trans hR2
  obtain ⟨B, hB⟩ := P.eventually_fixed_scale_nash_lower
    (s := h-(R : ℝ)^2) (by linarith only [hR1'])
  let Y := -B
  obtain ⟨η₀, hη₀, hunit⟩ := closedPast_exists_unit_twoBranch_radius h17 hthree hdim
    (le_max_left 0 (parabolicBallNashLowerBudget 4 Y))
  let η := min η₀ (min (1/4 : ℝ) ((d : ℝ)-2))
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  have hηpos : 0 < η := lt_min hη₀ (lt_min (by norm_num) (sub_pos.mpr hd'))
  have hηsmall : η ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hηd : η ≤ (d : ℝ)-2 := (min_le_right _ _).trans (min_le_right _ _)
  have hη : η ∈ Ioo (0 : ℝ) (1/2) := ⟨hηpos, by linarith⟩
  let e : ℝ≥0 := ⟨η, hηpos.le⟩
  let fraction : ℝ≥0 := e/(16*R)
  have he : 0 < e := hηpos
  have hRn : 0 < R := by exact_mod_cast hR
  have hfrac : 0 < fraction := div_pos he (mul_pos (by norm_num) hRn)
  have hfrace : fraction ≤ e := div_le_self (bot_le : 0 ≤ e) (by nlinarith)
  let C := strongStratificationCoverConstant 4 Y η
  let K := C*(fraction : ℝ)^(-2-η)
  have hCp : 0 < C := strongStratificationCoverConstant_pos 4 Y hηpos
  have hfrac' : 0 < (fraction : ℝ) := by exact_mod_cast hfrac
  have hK : 0 < K := mul_pos hCp (Real.rpow_pos_of_pos hfrac' _)
  let c := (e / 2) * (fraction * R)
  refine ⟨K, hK, c, mul_pos (half_pos he) (mul_pos hfrac hRn), ?_⟩
  intro r hr hr1
  let σ := fraction*r
  have hσn : 0 < σ := mul_pos hfrac hr
  have hσ : (σ : ℝ) ∈ Ioo (0 : ℝ) η := by
    constructor
    · exact_mod_cast hσn
    · change σ < e
      exact (mul_lt_of_lt_one_right hfrac hr1).trans_le hfrace
  have he1 : e ≤ 1 := by change η ≤ 1; linarith
  have hσr : σ*R ≤ r/16 := by
    calc
      _ = (e*r)/16 := by dsimp [σ, fraction]; field_simp [hRn.ne']
      _ ≤ r/16 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right he1 (bot_le : 0 ≤ r)
  have hrR : r/16 ≤ R := (div_le_self (bot_le : 0 ≤ r) (by norm_num)).trans (hr1.le.trans hR1)
  let τ : ℝ≥0 := (e/2)*(σ*R)
  have thresh : c * r = τ := by dsimp only [c, τ, σ]; ring
  have hrr : 0 < (r : ℝ) := by exact_mod_cast hr
  let k := ⌊K*(r : ℝ)^(-(d : ℝ))⌋₊
  rw [thresh]
  refine ⟨k, Nat.floor_le (mul_nonneg hK.le (Real.rpow_pos_of_pos hrr _).le), ?_⟩
  apply P.rowWindowCover_of_physical_low_radius
  have htail := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp P.depth_tendsto).eventually
    (eventually_ge_atTop (2*(R : ℝ)^2-h))
  filter_upwards [hB, htail] with n hn hdeep
  let a := -((P.depth n : ℝ)+1)
  let D := closedPoleSlab (P.depth n) h hh
  let S := toSolutionOn (P.metric n) D
  have hah : a < h := by dsimp [a]; have := Nat.cast_nonneg (α := ℝ) (P.depth n); linarith
  have hsol : IsSolutionOn S := (P.ricciFlow n).isSolutionOn_closed hah Subset.rfl
  have hg := (P.ricciFlow n).locallySmooth a (left_mem_Icc.mpr hah.le)
    h (right_mem_Icc.mpr hah.le) hah.le
  have hreg : interior D.carrier ⊆ D.regular := by
    change interior (Icc a h) ⊆ Ioo a h
    rw [interior_Icc]
  have hbuf : a ≤ h-2*(R : ℝ)^2 := by
    change 2*(R : ℝ)^2-h ≤ (P.depth n : ℝ) at hdeep
    dsimp [a]; linarith
  obtain ⟨D', hcard, hcov⟩ := exists_physical_radius_sublevel_window_cover hdim hη
    (hunit η ⟨hηpos, min_le_left _ _⟩) S hsol
    ordConnected_Icc hreg (P.originalKernel_on_slab n) hg Subset.rfl Subset.rfl
    (P.pole n, h) (A+1) (T+1) R σ (r/16) hR hA (hTR.trans hR2) hσ hσr hrR hbuf
    (by simpa only [Y, neg_neg, S, toSolutionOn, originalKernel] using hn)
  refine ⟨D', Nat.le_floor (hcard.trans ?_), ?_⟩
  · change C*((fraction : ℝ)*(r : ℝ))^(-2-η) ≤ K*(r : ℝ)^(-(d : ℝ))
    rw [Real.mul_rpow hfrac'.le hrr.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hrr
      (show (r : ℝ) ≤ 1 by exact_mod_cast hr1.le) (by linarith only [hηd])) hK.le
  · intro z hz hradius
    apply hcov z hz
    have heq : ENNReal.ofReal ((η/2)*((σ : ℝ)*R)) = (τ : ℝ≥0∞) := by
      change ENNReal.ofReal (τ : ℝ) = (τ : ℝ≥0∞)
      exact ENNReal.ofReal_coe_nnreal
    rw [heq]
    exact hradius

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

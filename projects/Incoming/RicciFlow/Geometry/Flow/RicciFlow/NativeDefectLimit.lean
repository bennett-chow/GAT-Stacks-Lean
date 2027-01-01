/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelContractions

/-! # Small residuals with a bounded integral action -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

/-- A mixed pairing error can be absorbed up to an arbitrarily small
multiple of a uniformly bounded action. Only the action densities need
to be measurable for identification of an existing pointwise limit. -/
def nativePairingDefect (A : ℕ → X → ℝ) : Prop :=
  ∃ (w : ℕ → X → ℝ) (B : ℝ),
    (∀ j, Integrable (w j) ν ∧ (∀ᵐ t ∂ν, 0 ≤ w j t) ∧ (∫ t, w j t ∂ν) ≤ B) ∧
    ∀ δ : ℝ, 0 < δ →
      (∃ W : X → ℝ, Integrable W ν ∧
        ∀ j, ∀ᵐ t ∂ν, |A j t| ≤ δ * w j t + W t) ∧
      ∀ᵐ t ∂ν, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, |A j t| ≤ δ * w j t + ε

/-- An integrable error estimate when measurable, and uniqueness of
a pointwise limit even for a pairing without a measurability witness. -/
def nativeDefectLimitContract : Prop :=
  ∀ A : ℕ → X → ℝ, nativePairingDefect ν A →
    ((∀ j, AEStronglyMeasurable (A j) ν) →
      (∀ j, Integrable (A j) ν) ∧
      Tendsto (fun j => ∫ t, |A j t| ∂ν) atTop (𝓝 0)) ∧
    ∀ a : X → ℝ, (∀ᵐ t ∂ν, Tendsto (fun j => A j t) atTop (𝓝 (a t))) →
      ∀ᵐ t ∂ν, a t = 0

private lemma residual_limit (A w : ℕ → X → ℝ) (ha : ∀ j, Integrable (A j) ν)
    (hw : ∀ j, Integrable (w j) ν) (δ : ℝ)
    (hdom : ∃ W : X → ℝ, Integrable W ν ∧
      ∀ j, ∀ᵐ t ∂ν, |A j t| ≤ δ * w j t + W t)
    (hl : ∀ᵐ t ∂ν, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, |A j t| ≤ δ * w j t + ε) :
    Tendsto (fun j => ∫ t, max (|A j t| - δ * w j t) 0 ∂ν) atTop (𝓝 0) := by
  obtain ⟨W, hW, hb⟩ := hdom
  let R := fun j t => max (|A j t| - δ * w j t) 0
  have hi (j) : Integrable (R j) ν :=
    ((ha j).abs.sub ((hw j).const_mul δ)).sup (integrable_zero _ _ _)
  change Tendsto (fun j => ∫ t, R j t ∂ν) atTop (𝓝 0)
  rw [← integral_zero X ℝ (μ := ν)]
  refine tendsto_integral_of_dominated_convergence (F := R) (fun t => |W t|)
    (fun j => (hi j).aestronglyMeasurable) hW.abs ?_ ?_
  · intro j
    filter_upwards [hb j] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ R j t from le_max_right _ _)]
    exact max_le (by linarith only [ht, le_abs_self (W t)]) (abs_nonneg _)
  filter_upwards [hl] with t ht
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [ht (ε / 2) (half_pos he)] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ R j t from le_max_right _ _)]
  exact max_lt (by linarith only [hj, he]) he

private lemma integrated_defect (A : ℕ → X → ℝ) (h : nativePairingDefect ν A)
    (hm : ∀ j, AEStronglyMeasurable (A j) ν) :
    (∀ j, Integrable (A j) ν) ∧ Tendsto (fun j => ∫ t, |A j t| ∂ν) atTop (𝓝 0) := by
  obtain ⟨w, B, hw, he⟩ := h
  have hi (j) : Integrable (A j) ν := by
    obtain ⟨W, hW, hb⟩ := (he 1 one_pos).1
    refine (((hw j).1.const_mul 1).add hW).mono' (hm j) ?_
    filter_upwards [hb j] with t ht
    rw [Real.norm_eq_abs]
    exact ht
  refine ⟨hi, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hB : 0 ≤ B := (integral_nonneg_of_ae (hw 0).2.1).trans (hw 0).2.2
  let δ := ε / 2 / (B + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ * B < ε / 2 := by
    have hh : δ * (B + 1) = ε / 2 := div_mul_cancel₀ _ (by positivity)
    linarith only [hh, hd]
  have hl := residual_limit ν A w hi (fun j => (hw j).1) δ (he δ hd).1 (he δ hd).2
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos hε))] with j hj
  let R := fun t => max (|A j t| - δ * w j t) 0
  have hr : Integrable R ν :=
    ((hi j).abs.sub ((hw j).1.const_mul δ)).sup (integrable_zero _ _ _)
  have hle := integral_mono ((hi j).abs.sub ((hw j).1.const_mul δ)) hr
    (fun _ => le_max_left _ _)
  simp only [Pi.sub_apply] at hle
  rw [integral_sub (hi j).abs ((hw j).1.const_mul δ), integral_const_mul] at hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  change (∫ t, R t ∂ν) < ε / 2 at hj
  linarith only [hj, hle, hd', mul_le_mul_of_nonneg_left (hw j).2.2 hd.le]

open scoped ENNReal
open private time_fatou from RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher

/-- Use a countable family of coefficients before choosing a subsequence
at each good time. Fatou ensures a finite lower limit of the actions. -/
theorem native_defect_limit : nativeDefectLimitContract ν := by
  intro A h
  refine ⟨integrated_defect ν A h, ?_⟩
  intro a ha
  obtain ⟨w, B, hw, he⟩ := h
  obtain ⟨hfin, _⟩ := time_fatou ν w (fun j => (hw j).1) (fun j => (hw j).2.1)
    (tendsto_const_nhds (x := B)) (fun j => (hw j).2.2)
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n) : 0 < δ n := by unfold δ; positivity
  filter_upwards [hfin, ha, ae_all_iff.mpr (fun j => (hw j).2.1),
    ae_all_iff.mpr (fun n => (he (δ n) (hp n)).2)] with t hf ht hn hb
  let L := liminf (fun j => ENNReal.ofReal (w j t)) atTop
  obtain ⟨σ, hσ, hs⟩ := exists_seq_tendsto_liminf
    (u := fun j => ENNReal.ofReal (w j t)) (f := atTop)
  have hl : Tendsto (fun i => w (σ i) t) atTop (𝓝 L.toReal) := by
    simpa only [Function.comp_def, L, ENNReal.toReal_ofReal (hn _)] using
      (ENNReal.tendsto_toReal hf.ne).comp hσ
  have hle (n) : |a t| ≤ δ n * L.toReal + δ n := by
    apply le_of_tendsto_of_tendsto (ht.abs.comp hs) ((hl.const_mul (δ n)).add_const (δ n))
    exact hs.eventually (hb n (δ n) (hp n))
  have h0 := ge_of_tendsto' ((hd.mul_const L.toReal).add hd) hle
  rw [zero_mul, zero_add] at h0
  exact abs_nonpos_iff.mp h0

end DifferentialGeometry.PDE.RicciFlow
end

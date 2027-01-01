/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeProjectedControl

/-! # Time measurability from the action of a pairing error -/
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

/-- A signed limit inherits measurability from the tested approximations.
No joint version of the limiting integrands is required. -/
def nativeDefectMeasurabilityContract : Prop :=
  ∀ (Q : ℕ → X → ℝ) (q : X → ℝ), (∀ j, AEStronglyMeasurable (Q j) ν) →
    nativePairingDefect ν (fun j t => Q j t - q t) → AEStronglyMeasurable q ν

open scoped ENNReal
open private time_fatou from RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher

private lemma discard_large {w Q : ℕ → ℝ} {B q : ℝ}
    (hf : ∃ᶠ j in atTop, w j ≤ B)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, w j ≤ B → |Q j - q| ≤ ε) :
    liminf (fun j => if w j ≤ B then Q j else (j : ℝ)) atTop = q := by
  let V := fun j => if w j ≤ B then Q j else (j : ℝ)
  have hl (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, q - ε ≤ V j := by
    filter_upwards [he ε hε, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (q - ε))] with j hj hj'
    unfold V
    split_ifs with h
    · linarith only [(abs_le.mp (hj h)).1]
    exact hj'
  have hu (ε : ℝ) (hε : 0 < ε) : ∃ᶠ j in atTop, V j ≤ q + ε := by
    refine (hf.and_eventually (he ε hε)).mono fun j hj => ?_
    dsimp only [V]
    rw [ite_eq_left hj.1]
    linarith only [(abs_le.mp (hj.2 hj.1)).2]
  have hb : IsBoundedUnder (· ≥ ·) atTop V := ⟨q - 1, hl 1 one_pos⟩
  have hc := IsCoboundedUnder.of_frequently_le (u := V) (hu 1 one_pos)
  apply le_antisymm
  · exact le_of_forall_pos_le_add fun ε hε => liminf_le_of_frequently_le (hu ε hε) hb
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact sub_le_iff_le_add.mp (le_liminf_of_le hc (hl ε hε))

/-- Keep levels of action at most one above the lower limit. They recur
at almost every clock, and on them the errors vanish. On the other levels
an increasing scalar replaces the pairing when computing the lower limit. -/
theorem native_defect_measurability : nativeDefectMeasurabilityContract ν := by
  intro Q q hQ h
  obtain ⟨w, B, hw, he⟩ := h
  let L := fun t => liminf (fun j => ENNReal.ofReal (w j t)) atTop
  have hm : AEMeasurable L ν := AEMeasurable.liminf fun j =>
    (hw j).1.1.aemeasurable.ennreal_ofReal
  obtain ⟨hfin, _⟩ := time_fatou ν w (fun j => (hw j).1) (fun j => (hw j).2.1)
    (tendsto_const_nhds (x := B)) (fun j => (hw j).2.2)
  let R := fun t => (L t).toReal + 1
  have hr : AEStronglyMeasurable R ν :=
    hm.ennreal_toReal.aestronglyMeasurable.add aestronglyMeasurable_const
  let V := fun j t => if w j t ≤ R t then Q j t else (j : ℝ)
  have hv (j) : AEMeasurable (V j) ν := by
    have hs := (hw j).1.1.nullMeasurableSet_le hr
    have h₁ := (hQ j).indicator₀ hs
    have h₂ := (aestronglyMeasurable_const (b := (j : ℝ))).indicator₀ hs.compl
    refine (h₁.add h₂).aemeasurable.congr (ae_of_all _ fun t => ?_)
    by_cases hx : w j t ≤ R t <;> simp [V, hx, Set.indicator]
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n) : 0 < δ n := by unfold δ; positivity
  refine (AEMeasurable.liminf hv).aestronglyMeasurable.congr ?_
  filter_upwards [hfin, ae_all_iff.mpr (fun j => (hw j).2.1),
    ae_all_iff.mpr (fun n => (he (δ n) (hp n)).2)] with t hf hn hb
  apply discard_large (w := fun j => w j t) (B := R t) (Q := fun j => Q j t)
  · obtain ⟨σ, hσ, hs⟩ := exists_seq_tendsto_liminf
      (u := fun j => ENNReal.ofReal (w j t)) (f := atTop)
    have hl : Tendsto (fun i => w (σ i) t) atTop (𝓝 (L t).toReal) := by
      simpa only [Function.comp_def, L, ENNReal.toReal_ofReal (hn _)] using
        (ENNReal.tendsto_toReal hf.ne).comp hσ
    exact hs.frequently (hl.eventually (ge_mem_nhds (lt_add_one _))).frequently
  intro ε hε
  have hlim : Tendsto (fun n => δ n * R t + δ n) atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero] using (hd.mul_const (R t)).add hd
  obtain ⟨n, hn'⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  filter_upwards [hb n (δ n) (hp n)] with j hj
  exact fun hle => hj.trans ((add_le_add_left
    (mul_le_mul_of_nonneg_left hle (hp n).le) _).trans hn'.le)

end DifferentialGeometry.PDE.RicciFlow
end

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowShiftKernelSameFlowGeneric
import RicciFlow.Bamler.Structure.RowBridgeShiftKernelChildren
import RicciFlow.Bamler.Structure.LimitRowRegularStarParabolic
import RicciFlow.Bamler.Structure.Box210RowFloorTransport

/-! # Child (A) of Lemma 19.1: the kernel step on one shifted flow

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_slight_timeshift`, first display
(l.7384). `rowShiftKernelSameFlow` proves `RowShiftKernelSameFlowStatement`.

For a bridge row with pole `(y, t)` and a window `W ⊆ [-ε⁻¹, 0]`, both the slab pair `P` and the
shifted row pair `Q = R^{-t, 1}` have, at `τ ∈ W`, slices inside `(M_i, d_{g_{i, t + τ}})`: the
supports of `ν_{y,t; t + τ}` and of `μ_{i, t + τ}`. We embed both into that slice of the row
flow `G` (at the time `parabolicPreTime τ = t + τ` of `Q`), identify both backward kernels with
those of `G`, and apply `fDistanceOn_le_of_slice_embeddings`: kernel contraction
(`wassersteinOnePrimal_kernel_le_edist`) and the reproduction bound
`d_{W_1}(μ_{t+τ}, ν_{y,t;t+τ}) ≤ d_{W_1}(μ_t, δ_y)`
(`wassersteinOnePrimal_conjugate_kernel_le_of_dirac`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Topology
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.Evolving DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

namespace RowShiftKernelSameFlow

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
  (i : ℕ) (t : limitTimes (L.toSmoothSeq.T i))

/-- The time shift `t₀ = -(1² t)` of the shifted row pair `R^{-t, 1}`. -/
abbrev shift : ℝ := -(((1 : ℝ≥0) : ℝ) ^ 2 * (t : ℝ))

/-- The original row time `t + τ` of a time `τ` of the shifted row pair. -/
def preTime {τ : ℝ} (h : τ ∈ parabolicTimes (limitTimes (L.toSmoothSeq.T i)) 1 (shift L i t)) :
    limitTimes (L.toSmoothSeq.T i) :=
  parabolicPreTime (I := limitTimes (L.toSmoothSeq.T i)) (c := 1) (t₀ := shift L i t) ⟨τ, h⟩

theorem coe_preTime {τ : ℝ}
    (h : τ ∈ parabolicTimes (limitTimes (L.toSmoothSeq.T i)) 1 (shift L i t)) :
    (preTime L i t h : ℝ) = t + τ := by
  change (τ - -(((1 : ℝ≥0) : ℝ) ^ 2 * (t : ℝ))) / ((1 : ℝ≥0) : ℝ) ^ 2 = t + τ
  rw [NNReal.coe_one, one_pow, one_mul, div_one, sub_neg_eq_add, add_comm]

end RowShiftKernelSameFlow

open RowShiftKernelSameFlow in
/-- **Child (A) of Lemma 19.1, proved** (Bamler III, arXiv:2009.03243v2,
`Lem_slight_timeshift`, first display l.7384). See `RowShiftKernelSameFlowStatement`. -/
theorem rowShiftKernelSameFlow : RowShiftKernelSameFlowStatement := by
  intro n _ Y₀ τ₀ Tinf L i t y Y ε hε hwin hent W hW
  let Z := L.bridgeRow Y i t ε hε hwin y hent
  let G := L.toSmoothSeq.rowFlow i
  let μ := L.toSmoothSeq.μ i
  let Q := ((L.toSmoothSeq.pair i).shiftRescale (t : ℝ) 1)
  have hss : Z.shiftStart = -ε⁻¹ := by
    change splittingStart 0 ε 1 = -ε⁻¹
    simp [splittingStart]
  have h₁ : W ⊆ Z.slabPair.times := fun τ hτ => by
    change τ ∈ Icc Z.shiftStart 0
    rw [hss]
    exact hW hτ
  have h₂ : W ⊆ parabolicTimes (limitTimes (L.toSmoothSeq.T i)) 1 (shift L i t) := by
    intro τ hτ
    change (τ - -(((1 : ℝ≥0) : ℝ) ^ 2 * (t : ℝ))) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈
      limitTimes (L.toSmoothSeq.T i)
    rw [NNReal.coe_one, one_pow, one_mul, div_one, sub_neg_eq_add]
    exact hwin ⟨by linarith [(hW hτ).1], by linarith [(hW hτ).2]⟩
  -- the ambient slices: the row slices at the times `t + τ`
  let T : W → limitTimes (L.toSmoothSeq.T i) := fun τ => preTime L i t (h₂ τ.2)
  have hT : ∀ τ : W, (T τ : ℝ) = t + τ := fun τ => coe_preTime L i t (h₂ τ.2)
  have hle : ∀ s τ : W, s ≤ τ → T s ≤ T τ := fun s τ hst => by
    change (T s : ℝ) ≤ T τ
    rw [hT s, hT τ]
    linarith [show (s : ℝ) ≤ τ from hst]
  have hTt : ∀ τ : W, T τ ≤ t := fun τ => by
    change (T τ : ℝ) ≤ t
    rw [hT τ]
    linarith [(hW τ.2).2]
  let eP : ∀ τ : W, Z.slabPair.flow.Slice ⟨τ, h₁ τ.2⟩ → G.Slice (T τ) := fun τ x =>
    (show G.Slice (T τ) from
      ((show ↥((Z.slabConjugate.probability ⟨τ, h₁ τ.2⟩ :
        Measure (Z.slabFlow.Slice ⟨τ, h₁ τ.2⟩))).support from x) :
          Z.slabFlow.Slice ⟨τ, h₁ τ.2⟩))
  let eQ : ∀ τ : W, Q.flow.Slice ⟨τ, h₂ τ.2⟩ → G.Slice (T τ) := fun τ z =>
    ((ScaledMetric.val z : ↥((μ.probability (T τ) : Measure (G.Slice (T τ)))).support) :
      G.Slice (T τ))
  have hPiso : ∀ τ, Isometry (eP τ) := by
    intro τ x x'
    change riemannianEDistOf (L.g i (T τ)) (eP τ x) (eP τ x') =
      riemannianEDistOf (Z.shiftMetric τ) (eP τ x) (eP τ x')
    rw [LimitRow.shiftMetric_apply, hT τ]
    rfl
  have hQiso : ∀ τ, Isometry (eQ τ) := by
    intro τ z z'
    change _ = ((1 : ℝ≥0) : ℝ≥0∞) * edist (ScaledMetric.val z) (ScaledMetric.val z')
    rw [ENNReal.coe_one, one_mul]
    rfl
  -- the two backward kernels are those of the row flow
  have hPk : ∀ (s τ : W) (hst : s ≤ τ) (x : Z.slabPair.flow.Slice ⟨τ, h₁ τ.2⟩),
      (Z.slabPair.flow.kernelProbability ⟨s, h₁ s.2⟩ ⟨τ, h₁ τ.2⟩ hst x).map (eP s) =
        G.kernelProbability (T s) (T τ) (hle s τ hst) (eP τ x) := by
    intro s τ hst x
    apply Subtype.ext
    refine (ofConjugateHeatFlowSupport_map_kernel Z.slabConjugate _ _ hst x).trans ?_
    refine ((metricFlowOfRicciFlowOn_kernel ordConnected_Icc Z.shift_isRicciFlowOn
      Z.shift_isEvolvingHeatKernelOn hst (eP τ x)).trans
        (Z.shift_conjugateKernelMeasure_gen τ _ s)).trans ?_
    refine Eq.trans ?_ (metricFlowOfRicciFlowOn_kernel (limitTimes_ordConnected _)
      (L.toSmoothSeq.isRicciFlowOn i) (L.toSmoothSeq.isKernel i) (hle s τ hst)
      (show L.toSmoothSeq.M i from eP τ x)).symm
    rw [hT s, hT τ]
    rfl
  have hQk : ∀ (s τ : W) (hst : s ≤ τ) (z : Q.flow.Slice ⟨τ, h₂ τ.2⟩),
      (Q.flow.kernelProbability ⟨s, h₂ s.2⟩ ⟨τ, h₂ τ.2⟩ hst z).map (eQ s) =
        G.kernelProbability (T s) (T τ) (hle s τ hst) (eQ τ z) := by
    intro s τ hst z
    apply Subtype.ext
    let e := (L.toSmoothSeq.pair i).flow.parabolicRescaleEquiv 1 (shift L i t) ⟨s, h₂ s.2⟩
    refine ((Measure.map_map measurable_subtype_coe e.symm.measurable).symm.trans ?_).trans
      (ofConjugateHeatFlowSupport_map_kernel μ _ _ _ _)
    exact congrArg _ (map_symm_parabolicRescale_kernel (L.toSmoothSeq.pair i).flow 1
      (shift L i t) (s' := ⟨s, h₂ s.2⟩) (t' := ⟨τ, h₂ τ.2⟩) hst z)
  have hPp : ∀ τ : W, (Z.slabPair.conjugate.probability ⟨τ, h₁ τ.2⟩).map (eP τ) =
      G.kernelProbability (T τ) t (hTt τ) y := by
    intro τ
    apply Subtype.ext
    refine (ofConjugateHeatFlowSupport_map_probability Z.slabConjugate ⟨τ, h₁ τ.2⟩).trans ?_
    refine (LimitRow.slabConjugate_probability Z ⟨τ, h₁ τ.2⟩).trans ?_
    refine Eq.trans ?_ (metricFlowOfRicciFlowOn_kernel (limitTimes_ordConnected _)
      (L.toSmoothSeq.isRicciFlowOn i) (L.toSmoothSeq.isKernel i) (hTt τ)
      (show L.toSmoothSeq.M i from y)).symm
    rw [hT τ]
    rfl
  have hQp : ∀ τ : W,
      (Q.conjugate.probability ⟨τ, h₂ τ.2⟩).map (eQ τ) = μ.probability (T τ) := by
    intro τ
    apply Subtype.ext
    refine (Measure.map_map (hQiso τ).continuous.measurable (MeasurableEquiv.measurable
      ((L.toSmoothSeq.pair i).flow.parabolicRescaleEquiv 1 (shift L i t) ⟨τ, h₂ τ.2⟩))).trans ?_
    exact ofConjugateHeatFlowSupport_map_probability μ (T τ)
  refine fDistanceOn_le_of_slice_embeddings Z.slabPair Q h₁ h₂ (fun τ => G.Slice (T τ))
    eP eQ hPiso hQiso (fun s τ hst x z => ?_) (fun τ => ?_)
  · exact (congrArg₂ wassersteinOnePrimal (hPk s τ hst x) (hQk s τ hst z)).trans_le
      (G.wassersteinOnePrimal_kernel_le_edist _ _ _ _ _)
  · exact (congrArg₂ wassersteinOnePrimal (hPp τ) (hQp τ)).trans_le
      ((wassersteinOnePrimal_comm _ _).trans_le
        (wassersteinOnePrimal_conjugate_kernel_le_of_dirac G μ (T τ) t (hTt τ) y le_rfl))

end RicciFlow.Bamler.Structure

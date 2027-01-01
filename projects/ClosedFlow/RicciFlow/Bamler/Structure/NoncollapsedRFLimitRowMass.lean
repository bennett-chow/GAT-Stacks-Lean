/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPoleMass
import RicciFlow.Bamler.MetricFlow.RicciFlowParabolicMass
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodSlice

/-! # The row form of `Lem_nu_Pstar_bound`, over one Nash child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_nu_Pstar_bound` (l.4668–4673) on the
smooth rows of Subsection 2.3 (l.640–671): the frozen `NoncollapsedRFLimitRowMassStatement`
(`NoncollapsedRFLimitPoleMass.lean`).

## Route

No weak limit is needed. For `τ ≤ t'` the reproduction formula writes
`μ_{i,τ}(U) = ∫ ν_{y,t';τ}(U) dμ_{i,t'}(y)`. At every pole `(y, t')` with
`𝒩_{y,t'}(t' - u) ≥ -Y` the proved `kernel_parabolicNeighborhood_le_of_ricciFlowOn` on the
slab `[a, t']` (with `L = -u`, `δ = u - a`, `m = -v/2`) bounds `ν_{y,t';τ}(U)` by `B r^n`;
elsewhere `ν_{y,t';τ}(U) ≤ 1`. So `μ_{i,τ}(U) ≤ B r^n + μ_{i,t'}(bad)`, and the child makes
`μ_{i,t'}(bad)` as small as we like for `t'` close to `0`.

## Child (statement only)

* `NoncollapsedRFLimitRowNashStatement`: for `a < u < 0` there is one `Y` such that on every row
  with `a ∈ (-T_i, 0)`, arbitrarily close to `0` there are times `t'` at which the
  `μ_{i,t'}`-mass of the poles `y` with `𝒩_{y,t'}(t' - u) < -Y` is as small as we like.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open DifferentialGeometry.Geometry.Curvature
open scoped ENNReal NNReal Topology Manifold

namespace RicciFlow.Bamler.Structure

/-- **Child: Nash lower bounds at almost every late pole of a row.** Given `a < u < 0`, one `Y`
works on every row `i` with `a ∈ (-T_i, 0)`: for every `s < 0` and `ε > 0` there is a time
`t' ∈ (s, 0)` with `μ_{i,t'}{y | 𝒩_{y,t'}(t' - u) < -Y} ≤ ε`.

*Why true.* `Var(μ_{i,t'}) → 0` (`SmoothSeq.variance_tendsto`) and Markov's inequality give sets
`G_{t'}` with `μ_{i,t'}(G_{t'}) → 1` and `sup_{y ∈ G_{t'}} d_{W_1}(δ_y, μ_{i,t'}) → 0`. Along any
such poles `𝒩_{y,t'}(τ₀ + t') → 𝒩_{(μ_{i,t})}(τ₀) ≥ -Y₀` (Bamler III l.661–662, with (2.13),
`L.noncollapsed`), so `𝒩_{y,t'}(τ₀ + t') ≥ -Y₀ - 1` on `G_{t'}` for `t'` near `0`. Passing from
scale `τ₀ + t'` to `t' - u`: monotonicity of `𝒩` in the scale if `-u ≤ τ₀`; otherwise the
two-scale lower bound (Bamler I, `NN_monotone` corollaries) with `R ≥ -n / (2(t - a))` on
`[a, 0)` (maximum principle on the compact `M_i`). `Y` depends only on `n, Y₀, τ₀, a, u`. -/
def NoncollapsedRFLimitRowNashStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (a u : ℝ), a < u → u < 0 → ∃ Y : ℝ,
      ∀ i : ℕ, a ∈ limitTimes (L.toSmoothSeq.T i) → ∀ s : ℝ, s < 0 → ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ t' : limitTimes (L.toSmoothSeq.T i), s < (t' : ℝ) ∧
          ((L.toSmoothSeq.μ i).probability t' : Measure ((L.toSmoothSeq.rowFlow i).Slice t'))
            {y | pointedNashEntropy (L.toSmoothSeq.g i) (L.toSmoothSeq.K i) u t'
              (show L.toSmoothSeq.M i from y) < -Y} ≤ ε

namespace SmoothSeq

variable {n : ℕ} [NeZero n] (S : SmoothSeq n)

/-- The time domain `(-T_i, 0)` of a row, with initial time `a`. -/
def rowDomain (i : ℕ) {a : ℝ} (ha : a ∈ limitTimes (S.T i)) : RealTimeInterval where
  carrier := limitTimes (S.T i)
  regular := interior (limitTimes (S.T i))
  initial := a
  initial_mem := ha
  regular_subset := interior_subset
  regular_isOpen := isOpen_interior
  regular_mem_nhds := fun ht => mem_interior_iff_mem_nhds.mp ht

/-- The row metrics as a solution on `rowDomain`. -/
def rowSolution (i : ℕ) {a : ℝ} (ha : a ∈ limitTimes (S.T i)) :
    DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := 𝓡 n) (M := S.M i) (S.rowDomain i ha) :=
  ⟨⟨S.g i⟩⟩

end SmoothSeq

/-- **The row form of `Lem_nu_Pstar_bound`, over the Nash child.** -/
theorem noncollapsedRFLimitRowMass_of_nash (hnash : NoncollapsedRFLimitRowNashStatement) :
    NoncollapsedRFLimitRowMassStatement := by
  intro n _ Y₀ τ₀ Tinf L a u v α hau huv hv hα A Tm Tp
  obtain ⟨Y, hY⟩ := hnash L a u hau (huv.trans_lt hv)
  refine ⟨transportSliceKernelMassConstant n Y (-u) (u - a) (-v / 2) A Tm Tp α, ?_⟩
  intro i hai q r hr hpast hb ⟨τ, hτmem⟩ hτ
  refine (measure_parabolicNeighborhood_ofConjugateHeatFlowSupport (L.toSmoothSeq.μ i) q
    (A * r) (Tm * r ^ 2) (Tp * r ^ 2) hb ⟨τ, hτmem⟩).trans_le ?_
  have hU := (isOpen_parabolicNeighborhood_slice (L.toSmoothSeq.rowFlow i)
    ⟨q.time, q.point.val⟩ (A * r) (Tm * r ^ 2) (Tp * r ^ 2) hb ⟨τ, hτmem⟩).measurableSet
  have hq0 : (q.time : ℝ) < 0 := ((L.pairs (some i)).subset q.time.2).1
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨t', hst', hbad⟩ := hY i hai (max (v / 2) q.time) (max_lt (by linarith) hq0) ε
    (by exact_mod_cast hε)
  have ht'v : v / 2 < (t' : ℝ) := (le_max_left _ _).trans_lt hst'
  have hqt' : (q.time : ℝ) ≤ t' := ((le_max_right _ _).trans_lt hst').le
  have hτt' : (⟨τ, hτmem⟩ : limitTimes (L.toSmoothSeq.T i)) ≤ t' := by
    change τ ≤ (t' : ℝ)
    linarith [hτ.2]
  have hslab : Icc a t' ⊆ limitTimes (L.toSmoothSeq.T i) :=
    (limitTimes_ordConnected _).out hai t'.2
  rw [(L.toSmoothSeq.μ i).reproduction _ t' hτt', Measure.bind_apply hU
    (ProbabilityTheory.Kernel.measurable _).aemeasurable]
  set c := transportSliceKernelMassConstant n Y (-u) (u - a) (-v / 2) A Tm Tp α
  set P : Measure ((L.toSmoothSeq.rowFlow i).Slice t') :=
    ((L.toSmoothSeq.μ i).probability t' : Measure ((L.toSmoothSeq.rowFlow i).Slice t'))
  set bad := {y : (L.toSmoothSeq.rowFlow i).Slice t' | pointedNashEntropy (L.toSmoothSeq.g i)
    (L.toSmoothSeq.K i) u t' (show L.toSmoothSeq.M i from y) < -Y}
  calc _ ≤ ∫⁻ y, (ENNReal.ofReal (c * (r : ℝ) ^ n) + (toMeasurable P bad).indicator 1 y) ∂P :=
        lintegral_mono fun y => ?_
    _ = ENNReal.ofReal (c * (r : ℝ) ^ n) + P bad := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
    _ ≤ _ := add_le_add le_rfl hbad
  have := (L.toSmoothSeq.rowFlow i).markov _ _ hτt'
  by_cases hy : y ∈ bad
  · rw [indicator_of_mem (subset_toMeasurable P bad hy)]
    exact prob_le_one.trans le_add_self
  refine le_add_right ?_
  have hN : -Y ≤ pointedNashEntropy (L.toSmoothSeq.g i) (L.toSmoothSeq.K i) u t'
      (show L.toSmoothSeq.M i from y) := not_lt.1 hy
  have hmass := kernel_parabolicNeighborhood_le_of_ricciFlowOn
    (L.toSmoothSeq.rowSolution i hai) (limitTimes_ordConnected _) subset_rfl
    (L.toSmoothSeq.isRicciFlowOn i) (L.toSmoothSeq.isKernel i)
    (a := a) (u := u) (v := v) (T := t') (Y := Y) (L := -u) (δ := u - a) (m := -v / 2)
    (α := α) A Tm Tp hslab huv (by linarith) le_rfl (by linarith [t'.2.1]) (by linarith)
    (by linarith) hα y hN ⟨q.time, q.point.val⟩ hqt' r hr hpast ⟨τ, hτmem⟩ hτ
  rw [finrank_euclideanSpace_fin] at hmass
  exact hmass

/-- **`Lem_nu_Pstar_bound` for `μ_∞` in the Subsection 2.3 setting, over the Nash child**:
`noncollapsedRFLimitPoleMass_of_row` composed with `noncollapsedRFLimitRowMass_of_nash`. -/
theorem noncollapsedRFLimitPoleMass_of_nash (hnash : NoncollapsedRFLimitRowNashStatement) :
    NoncollapsedRFLimitPoleMassStatement :=
  noncollapsedRFLimitPoleMass_of_row (noncollapsedRFLimitRowMass_of_nash hnash)

end RicciFlow.Bamler.Structure

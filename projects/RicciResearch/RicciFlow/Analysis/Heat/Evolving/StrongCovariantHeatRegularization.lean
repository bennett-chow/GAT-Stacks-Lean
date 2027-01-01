/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatRestartGlobal
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatInclusion

/-! A strong connection heat evolution gains a spatial Sobolev order after every
positive waiting time. The higher evolution is constructed by restarting
at an actual time where the original spatial representative has that order. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable {g : ℝ → SmoothRiemannianMetric I M} {rank : ℕ}
  {V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank} {b : ℝ}
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc 0 b))
  (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel rank rank ℝ E)) ∞
    (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel rank rank ℝ E)
      (fun x => TensorRSSpace rank rank I x))) (univ ×ˢ Icc 0 b))
  {q : SmoothRiemannianMetric I M} {n : ℕ}
  {u0 : TensorHs q 0 rank ((n + 1 : ℕ) : ℝ)}
  {p : timeH1 (TensorHs q 0 rank (n : ℝ)) b ×
    timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) b}

include hg hV in
/-- Before any positive waiting time one can restart the actual evolution
at the next Sobolev order. The higher solution agrees with the original
slice under the canonical inclusion of both strong representatives. -/
theorem IsStrongCovariantHeatSolution.exists_higher_order_slice
    (hp : IsStrongCovariantHeatSolution q g rank V n b u0 p) {a : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ c : ℝ, ∃ hc : c ∈ Ioo 0 a,
      ∃ w : TensorHs q 0 rank (((n + 1) + 1 : ℕ) : ℝ),
      ∃ p', IsStrongCovariantHeatSolution q (fun r => g (c + r)) rank
        (fun r => V (c + r)) (n + 1) (b - c) w p' ∧
        strongCovariantInclusion q rank (Nat.le_succ n) (b - c) p' =
          (p.1.slice c b hc.1.le le_rfl, timeL2.slice p.2 c b hc.1.le le_rfl) := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨v, _, _, hv, hae⟩ := hp.exists_continuous_trace hb
  have hm : timeMeasure b (Ioo 0 a) ≠ 0 := by
    rw [timeMeasure, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo 0 a ⊆ Icc 0 b from fun _ hr =>
        ⟨hr.1.le, hr.2.le.trans hab⟩), Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr ha).ne'
  obtain ⟨c, hc, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm
    (hae.filter_mono (ae_mono Measure.restrict_le_self))
  have hcb : c < b := hc.2.trans_le hab
  let w : TensorHs q 0 rank (((n + 1) + 1 : ℕ) : ℝ) := p.2 c
  let w0 := tensorHsInclusion (g := q) (r := 0) (s := rank)
    (by exact_mod_cast Nat.le_succ (n + 1) :
      ((n + 1 : ℕ) : ℝ) ≤ (((n + 1) + 1 : ℕ) : ℝ)) w
  have hw : p.1.toFun c = tensorHsInclusion
      (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) w0 := by
    rw [← hv c ⟨hc.1.le, hcb.le⟩, he]
  obtain ⟨p', hp', _⟩ := exists_unique_strong_covariant_heat_solution_on_subinterval
    g rank V hg hV hc.1.le hcb le_rfl (n + 1) q w
  refine ⟨c, hc, w, p', hp', ?_⟩
  have hlow := hp'.inclusion (Nat.le_succ n)
  have hslice := hp.slice hc.1.le le_rfl hw
  exact (exists_unique_strong_covariant_heat_solution_on_subinterval
    g rank V hg hV hc.1.le hcb le_rfl n q w0).unique hlow hslice

include hg hV in
/-- After any positive waiting time, the original evolution has a continuous
trace one spatial order higher, including the final endpoint. Its inclusion
is pointwise the original time evolution, not merely almost everywhere. -/
theorem IsStrongCovariantHeatSolution.exists_continuous_higher_trace
    (hp : IsStrongCovariantHeatSolution q g rank V n b u0 p) {a : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ v : ℝ → TensorHs q 0 rank ((n + 2 : ℕ) : ℝ),
      ContinuousOn v (Icc a b) ∧
      ∀ r ∈ Icc a b, tensorHsInclusion
        (by exact_mod_cast Nat.le_add_right n 2 : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ)) (v r) =
          p.1.toFun r := by
  obtain ⟨c, hc, w, p', hp', heq⟩ := hp.exists_higher_order_slice hg hV ha hab
  have hcb : c < b := hc.2.trans_le hab
  obtain ⟨v, hv, _, hlink, _⟩ := hp'.exists_continuous_trace (sub_pos.mpr hcb)
  have hmem {r : ℝ} (hr : r ∈ Icc a b) : r - c ∈ Icc 0 (b - c) := by
    constructor <;> linarith [hr.1, hr.2, hc.2]
  refine ⟨fun r => v (r - c), hv.comp (continuousOn_id.sub continuousOn_const)
    (fun _ hr => hmem hr), ?_⟩
  intro r hr
  have he := congrArg (fun z => z.1.toFun (r - c)) heq
  rw [strongCovariantInclusion_toFun q rank (Nat.le_succ n) (b - c) p' (hmem hr),
    timeH1.slice_toFun p.1 c b hc.1.le le_rfl (hmem hr),
    show c + (r - c) = r by ring] at he
  calc
    _ = tensorHsInclusion
        (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
        (tensorHsInclusion (by exact_mod_cast Nat.le_succ (n + 1) :
          ((n + 1 : ℕ) : ℝ) ≤ (((n + 1) + 1 : ℕ) : ℝ)) (v (r - c))) :=
      tensorHsInclusion_trans_apply _ _ _
    _ = _ := by rw [hlink (r - c) (hmem hr)]; exact he

end RicciFlow.Analysis.Heat

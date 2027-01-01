/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GlobalStrongCovariantHeatSolution
import RicciFlow.Analysis.Sobolev.CovariantHeatFamily
import RicciFlow.Analysis.Operator.ClosedLinearSolution

/-! The globally constructed strong connection heat solution depends continuously
and linearly on its natural Sobolev initial datum. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- On the entire closed time interval, the actual strong connection heat producer
is a continuous linear map of its initial data. Its continuity follows
from the closed geometric PDE and uniqueness, without an assumed solution
bound or an assumed representation formula. -/
theorem exists_unique_strong_covariant_heat_solution_operator
    (g : ℝ → SmoothRiemannianMetric I M) (rank : ℕ)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel rank rank ℝ E)) ∞
      (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel rank rank ℝ E)
        (fun x => TensorRSSpace rank rank I x))) (univ ×ˢ Icc 0 b))
    (n : ℕ) (q : SmoothRiemannianMetric I M) :
    ∃! S : TensorHs q 0 rank ((n + 1 : ℕ) : ℝ) →L[ℝ]
      (timeH1 (TensorHs q 0 rank (n : ℝ)) b × timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) b),
      ∀ u0, IsStrongCovariantHeatSolution q g rank V n b u0 (S u0) := by
  let X := TensorHs q 0 rank (n : ℝ)
  let Y := TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)
  let D := TensorHs q 0 rank ((n + 1 : ℕ) : ℝ)
  let L := fun t => covariantHeatHs q (g t) rank n (V t)
  have hc : ContinuousOn L (Icc 0 b) :=
    covariantHeatHs_continuousOn q g rank V (uniqueDiffOn_Icc hb) hg hV n
  have hm : AEStronglyMeasurable L (timeMeasure b) := hc.aestronglyMeasurable measurableSet_Icc
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let C : NNReal := Real.toNNReal (max K 0)
  have hC : ∀ᵐ t ∂timeMeasure b, ‖L t‖ ≤ (C : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hK t ht).trans (le_max_left _ _)
  let Op := timeOp L hm C hC
  let f := ContinuousLinearMap.fst ℝ (timeH1 X b) (timeL2 Y b)
  let s := ContinuousLinearMap.snd ℝ (timeH1 X b) (timeL2 Y b)
  let J0 := tensorHsInclusion (g := q) (r := 0) (s := rank)
    (by exact_mod_cast Nat.le_add_right n 1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
  let J2 := timeL2Inclusion (g := q) (r := 0) (s := rank) (T := b)
    (by exact_mod_cast Nat.le_add_right n 2 : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
  let A := ((timeH1.trace0 X b).comp f).prod
    (((J2.comp s) - (timeH1.toTimeL2 X b).comp f).prod
      (((timeH1.timeDeriv X b).comp f) - Op.comp s))
  let B := J0.prod ((0 : D →L[ℝ] timeL2 X b).prod (0 : D →L[ℝ] timeL2 X b))
  have hchar (u0 : D) (p : timeH1 X b × timeL2 Y b) :
      A p = B u0 ↔ IsStrongCovariantHeatSolution q g rank V n b u0 p := by
    constructor
    · intro he
      have hi : p.1.initial = J0 u0 := congrArg Prod.fst he
      have hf : J2 p.2 - timeH1.toTimeL2 X b p.1 = 0 :=
        congrArg (fun z => z.2.1) he
      have hd : p.1.deriv - Op p.2 = 0 := congrArg (fun z => z.2.2) he
      refine ⟨hi, sub_eq_zero.mp hf, ?_⟩
      rw [sub_eq_zero.mp hd]
      exact timeOp_apply_ae L hm C hC p.2
    · intro hp
      have hd : p.1.deriv = Op p.2 := by
        apply Lp.ext
        exact hp.equation.trans (timeOp_apply_ae L hm C hC p.2).symm
      change (p.1.initial, (J2 p.2 - timeH1.toTimeL2 X b p.1, p.1.deriv - Op p.2)) =
        (J0 u0, (0, 0))
      rw [hp.initial_trace, hp.field_eq, hd, sub_self, sub_self]
  have hex (u0 : D) : ∃! p, A p = B u0 := by
    obtain ⟨p, hp, huniq⟩ := exists_unique_strong_covariant_heat_solution g rank V hb hg hV n q u0
    exact ⟨p, (hchar u0 p).mpr hp, fun p' hp' => huniq p' ((hchar u0 p').mp hp')⟩
  obtain ⟨S, hS, huniq⟩ := ContinuousLinearMap.exists_unique_solution_operator A B hex
  refine ⟨S, fun u0 => (hchar u0 (S u0)).mp ?_, fun R hR => huniq R ?_⟩
  · exact congrArg (fun C : D →L[ℝ] X × (timeL2 X b × timeL2 X b) => C u0) hS
  · apply ContinuousLinearMap.ext
    intro u0
    exact (hchar u0 (R u0)).mpr (hR u0)

end RicciFlow.Analysis.Heat

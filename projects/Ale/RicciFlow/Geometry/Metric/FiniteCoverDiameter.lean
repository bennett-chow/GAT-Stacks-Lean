/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.FiniteCoverDiameter
import DifferentialGeometry.Geometry.Metric.Quotient

/-! # Actual diameter control on a finite Riemannian cover

The pinned covering local-isometry distance theorem proves that a fixed fiber
is dense at twice the base diameter. Connectedness and its finite cardinality
then control the diameter of the actual lifted metric. No source diameter or
short path lifting data is assumed.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RegularSpace M] [PreconnectedSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A connected finite local-isometric cover has diameter at most four times
the base diameter bound times its actual fiber cardinality. -/
theorem riemannianEDistOf_le_four_mul_fiber_card_mul
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J P)
    {f : M → P} (hf : IsLocalDiffeomorph I J ∞ f) (hcover : IsCoveringMap f)
    (hpull : localPullMetric h f hf = g) (q : P) [Finite {x : M // f x = q}]
    {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ z : P, riemannianEDistOf h z q ≤ ENNReal.ofReal D)
    (x y : M) :
    riemannianEDistOf g x y ≤
      ENNReal.ofReal (4 * (Nat.card {x : M // f x = q} : ℝ) * D) := by
  classical
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let : Fintype {x : M // f x = q} := Fintype.ofFinite _
  have hdense (z : M) : ∃ w : {x : M // f x = q},
      riemannianEDistOf g z w < ENNReal.ofReal (2 * D) := by
    by_contra! hn
    have hlower : ∀ w : M, f w = q → ENNReal.ofReal (2 * D) ≤ riemannianEDistOf g z w :=
      fun w hw => hn ⟨w, hw⟩
    have hh := le_edistOf_of_coveringMap_localPullMetric g h hf hcover hpull z q hlower
    have hlt : ENNReal.ofReal D < ENNReal.ofReal (2 * D) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    exact (not_le_of_gt hlt) (hh.trans (hdiam (f z)))
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  have hh := Metric.edist_le_two_mul_card_mul_of_eball_cover
    (fun w : {x : M // f x = q} => (w : M)) hdense x y
  apply hh.trans_eq
  rw [Nat.card_eq_fintype_card]
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * (Fintype.card {x : M // f x = q} : ℝ)),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  ring

end DifferentialGeometry

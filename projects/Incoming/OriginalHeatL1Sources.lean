/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatL1
import OriginalHeatRowLimitSources

/-! # Every-clock coherence for integrable heat data -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Arbitrary fixed s < r < t, with g and h the physical metrics at s
and r. Composition on regular bounded continuous data suffices. -/
def nativeRowCoherenceContract (g h : SmoothRiemannianMetric I M)
    {G X Y : Type*} [MetricSpace X] [MetricSpace Y] (i : G → X) (j : M → Y) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let ν := riemannianVolumeMeasure I M h
  IsFiniteMeasure μ → IsFiniteMeasure ν → DenseRange i → Continuous j →
    ∀ (K B C p q : ℝ), 0 ≤ K → 0 ≤ B → 0 ≤ C → 0 < p → 0 < q →
    ∀ (P R : G → (M →ᵇ ℝ) → ℝ) (Q : M → (M →ᵇ ℝ) → ℝ)
      (k : X → Lp ℝ 2 μ) (l : Y → Lp ℝ 2 μ) (m : X → Lp ℝ 2 ν),
      nativeHeatRowFamily μ i K (p + q) P k →
      nativeHeatRowFamily μ j B p Q l →
      nativeHeatRowFamily ν i C q R m →
      (∀ f, ∃ b : M →ᵇ ℝ, (∀ y, b y = Q y f) ∧ ∀ y, R y b = P y f) →
      ∀ f : M → ℝ, Integrable f μ →
        let u := fun y => nativeRowEval μ l f (j y)
        Continuous u ∧ Integrable u ν ∧ Continuous (nativeRowEval μ k f) ∧
          ∀ z, Integrable (fun y => m z y * u y) ν ∧
            nativeRowEval μ k f z = nativeRowEval ν m u z

open private approx_test mass_error from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatL1

omit [I.Boundaryless] in
/-- Transfer composition to the completion at the given clocks, then
approximate before fixing the pole. All three families stay fixed. -/
theorem native_row_coherence (g h : SmoothRiemannianMetric I M)
    {G X Y : Type*} [MetricSpace X] [MetricSpace Y] (i : G → X) (j : M → Y) :
    nativeRowCoherenceContract g h i j := by
  intro hμ hν hi hj K B C p q hK hB hC _ _ P R Q k l m hk hl hm hreg f hf
  let μ := riemannianVolumeMeasure I M g
  let ν := riemannianVolumeMeasure I M h
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let u := fun y => nativeRowEval μ l f (j y)
  have hs := native_heat_l1 μ j B p Q l hB hl f hf
  have hd := native_heat_l1 μ i K (p + q) P k hK hk f hf
  have hu : Continuous u := hs.1.comp hj
  have hiu : Integrable u ν :=
    (integrable_const (B * ∫ x, |f x| ∂μ)).mono' hu.aestronglyMeasurable
      (ae_of_all _ fun x => (hs.2.1 (j x)).2)
  have hr := native_heat_l1 ν i C q R m hC hm u hiu
  refine ⟨hu, hiu, hd.1, fun z => ⟨(hr.2.1 z).1, ?_⟩⟩
  change nativeRowEval μ k f z = nativeRowEval ν m u z
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add ?_) (abs_nonneg _)
  intro ε he
  obtain ⟨a, ha, hsmall⟩ := approx_test hf (add_nonneg hK hB) he
  obtain ⟨b, hb, hcomp⟩ := hreg a
  have hmid (y : M) : b y = nativeRowEval μ l a (j y) :=
    (hb y).trans ((hl.2.1 a).2.1 y).symm
  have heq : nativeRowEval μ k a = nativeRowEval ν m b :=
    hi.equalizer (hk.2.1 a).1 (hm.2.1 b).1 (funext fun y =>
      ((hk.2.1 a).2.1 y).trans ((hcomp y).symm.trans ((hm.2.1 b).2.1 y).symm))
  have hib : Integrable b ν := (integrable_const ‖b‖).mono'
    b.continuous.aestronglyMeasurable (ae_of_all _ b.norm_coe_le_norm)
  have hmb := (native_heat_l1 ν i C q R m hC hm b hib).2.1 z
  have hmz := hm.1 z
  have herr := mass_error m z (hmz.1.mono fun _ hx => hx.1) hmz.2.1
    (hr.2.1 z).1 hmb.1 (d := B * ∫ x, |f x - a x| ∂μ) (fun y => by
      rw [hmid]
      exact hs.2.2 a ha (j y))
  have hleft := hd.2.2 a ha z
  rw [heq] at hleft
  rw [zero_add]
  rw [abs_sub_comm] at herr
  refine (abs_sub_le _ (nativeRowEval ν m b z) _).trans
    ((add_le_add hleft herr).trans ?_)
  rw [← add_mul]
  exact hsmall.le

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_row_coherence))

end DifferentialGeometry.PDE.RicciFlow
end

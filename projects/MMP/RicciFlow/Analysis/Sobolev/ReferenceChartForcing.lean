/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CoordinateH1MetricTransport
import RicciFlow.Analysis.Sobolev.ScalarChartDirectional

/-! # Actual forcing in reference chart coordinates: contract -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace NNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The exact physical forcing uses the same reference scalar coordinates and chart partials. -/
def referenceChartForcingContract (q g : SmoothRiemannianMetric I M)
    (Γ A : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (V : Fin (Module.finrank ℝ E) →
      compactlySupportedSmoothTangentSections (I := I) (M := M))
    (ξ : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯) (W : Set M)
    (hc : completedFrameForcingContract g Γ A V ξ W)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) : Prop :=
  let a := hc.choose.choose.choose
  let b := hc.choose.choose.choose_spec.choose
  let F := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose
  let Rg := chartRestrictionLp g α hO.measurableSet hOc hOs 2
  let Rq := chartRestrictionLp q α hO.measurableSet hOc hOs 2
  let Pq := scalarChartPartial q α hO hOc hOs
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  ∃! Lq : Fin (Module.finrank ℝ E) → (TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 0 0),
    (∀ j, coordinateH1Realization q (ξ j) (Lq j)) ∧
    ∀ (C K : ℝ) (hb : MetricUniformEquivalentOn (univ : Set M) q g C)
      (hA : VectorConnectionBound q g K) (u : TensorH1Compl q 1 0),
      Rg (F (vectorH1MetricEquiv q g hb hA u)) =ᵐ[volume.restrict O] fun y =>
        (∑ j, Rq (scalarH1ToL2 q (Lq j u)) y * (a j).val (κ y)) +
          ∑ j, ∑ l, Pq l (Lq j u) y * (b j l).val (κ y)

private lemma scalar_chart_transport (q g : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q g C)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) (u : TensorH1Compl q 0 0) :
    chartRestrictionLp g α hO.measurableSet hOc hOs 2
      (scalarH1ToL2 g (scalarH1MetricEquiv q g hb u)) =
        chartRestrictionLp q α hO.measurableSet hOc hOs 2 (scalarH1ToL2 q u) := by
  apply Lp.ext
  exact ((chartRestrictionLp_coeFn g α hO.measurableSet hOc hOs 2 _).trans
    (ae_chartInverse_of_ae g α hO.measurableSet hOc hOs
      (scalarH1MetricEquiv_ae q g hb u).2)).trans
        (chartRestrictionLp_coeFn q α hO.measurableSet hOc hOs 2 _).symm

private lemma partial_chart_transport (q g : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q g C)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (i : Fin (Module.finrank ℝ E)) :
    (scalarChartPartial g α hO hOc hOs i).comp
      (scalarH1MetricEquiv q g hb).toContinuousLinearMap =
        scalarChartPartial q α hO hOc hOs i := by
  apply scalarChartPartial_unique q α hO hOc hOs i
  intro S
  change scalarChartPartial g α hO hOc hOs i
    (scalarH1MetricMap q g hb (smoothToTensorH1Compl q 0 0 S)) = _
  rw [scalarH1MetricMap_core, scalarChartPartial_apply_core]
  apply Lp.ext
  filter_upwards [scalarChartPartialCore_coeFn g α hO hOc hOs i (scalarH1MetricCore q g S),
    scalarChartPartialCore_coeFn q α hO hOc hOs i S] with y hg hq
  simp only [scalarH1MetricCore, SmoothCcTensor.scalar0_ofScalar] at hg
  exact hg.trans hq.symm

/-- The selected forcing is the actual first-order system on reference-metric chart coordinates. -/
theorem reference_chart_forcing (q g : SmoothRiemannianMetric I M)
    (Γ A : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (V : Fin (Module.finrank ℝ E) →
      compactlySupportedSmoothTangentSections (I := I) (M := M))
    (ξ : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯) (W : Set M)
    (hc : completedFrameForcingContract g Γ A V ξ W)
    (α : M) (O : Set Eucl) (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hξ : ∀ j, HasCompactSupport (ξ j))
    (hW : ∀ y ∈ O, (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈ W)
    (hV : ∀ y ∈ O, ∀ i,
      (V i).val ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
        chartBasisVecFiber (I := I) α i
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) :
    referenceChartForcingContract q g Γ A V ξ W hc α hO hOc hOs := by
  classical
  unfold referenceChartForcingContract
  intro a b F Rg Rq Pq κ
  have hp (j) : coordinateH1TransportContract q g (ξ j) :=
    coordinate_h1_metric_transport q g (ξ j) (hξ j)
  let Lq := fun j => (hp j).1.exists.choose
  have hLq (j) : coordinateH1Realization q (ξ j) (Lq j) := (hp j).1.exists.choose_spec
  refine ⟨Lq, ⟨hLq, ?_⟩, ?_⟩
  · intro C K hb hA u
    let Ht := vectorH1MetricEquiv q g hb hA
    let St := scalarH1MetricEquiv q g hb
    let Lg := hc.choose_spec.choose
    have hLg (j) : coordinateH1Realization g (ξ j) (Lg j) :=
      hc.choose_spec.choose_spec.1.1 j
    have he (j) : Lg j (Ht u) = St (Lq j u) := by
      have hh := (hp j).2.2 (Lq j) (Lg j) (hLq j) (hLg j) C K hb hA
      exact congrArg (fun L : TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl g 0 0 => L u) hh
    have hv (j) :
        (fun y => scalarH1ToL2 g (Lg j (Ht u)) (κ y)) =ᵐ[volume.restrict O]
          fun y => Rq (scalarH1ToL2 q (Lq j u)) y := by
      have hh : Rg (scalarH1ToL2 g (Lg j (Ht u))) = Rq (scalarH1ToL2 q (Lq j u)) := by
        rw [he j]
        exact scalar_chart_transport q g hb α hO hOc hOs (Lq j u)
      exact (chartRestrictionLp_coeFn g α hO.measurableSet hOc hOs 2 _).symm.trans
        (Filter.Eventually.of_forall fun y => congrArg (fun z : Lp ℝ 2
          (volume.restrict O) => z y) hh)
    have hd (j l) :
        (fun y => g.inner (κ y) (scalarGlobalGradient g (Lg j (Ht u)) (κ y))
          ((V l).val (κ y))) =ᵐ[volume.restrict O] fun y => Pq l (Lq j u) y := by
      have hh : scalarChartPartial g α hO hOc hOs l (Lg j (Ht u)) = Pq l (Lq j u) := by
        rw [he j]
        exact congrArg (fun L : TensorH1Compl q 0 0 →L[ℝ] Lp ℝ 2
          (volume.restrict O) => L (Lq j u)) (partial_chart_transport q g hb α hO hOc hOs l)
      have ha := (scalar_h1_directional_chart g α O hO hOc hOs (V l) l
        (fun y hy => hV y hy l)).2 (Lg j (Ht u))
      exact ha.symm.trans (Filter.Eventually.of_forall fun y => congrArg
        (fun z : Lp ℝ 2 (volume.restrict O) => z y) hh)
    have hf := ae_chartInverse_of_ae g α hO.measurableSet hOc hOs
      (hc.choose_spec.choose_spec.1.2 (Ht u))
    filter_upwards [chartRestrictionLp_coeFn g α hO.measurableSet hOc hOs 2 (F (Ht u)),
      hf, ae_all_iff.mpr hv, ae_all_iff.mpr (fun j => ae_all_iff.mpr (hd j)),
      ae_restrict_mem hO.measurableSet] with y hr hf hv hd hy
    refine hr.trans ((hf (hW y hy)).trans ?_)
    change (∑ j, scalarH1ToL2 g (Lg j (Ht u)) (κ y) * (a j).val (κ y)) +
      (∑ j, ∑ l, g.inner (κ y) (scalarGlobalGradient g (Lg j (Ht u)) (κ y))
        ((V l).val (κ y)) * (b j l).val (κ y)) = _
    simp only [hv, hd]
  · intro L' hL'
    funext j
    exact (hp j).1.unique (hL'.1 j) (hLq j)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end

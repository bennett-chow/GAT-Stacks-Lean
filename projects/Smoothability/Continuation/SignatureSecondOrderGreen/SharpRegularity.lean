import Continuation.SignatureFirstOrderGreen.FirstOrder
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz

/-! Smoothness of the original metric sharp map on genuine smooth covector fields. -/
noncomputable section
open Bundle Riemannian.Tensor DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem sharp_contMDiffAt_of_evaluation {m : WithTop ℕ∞} [ENat.LEInfty m]
    (g : SmoothRiemannianMetric I M) (α : ∀ x : M, Module.Dual ℝ (TangentSpace I x))
    (x : M)
    (hα : ∀ j, ContMDiffAt I 𝓘(ℝ) m
      (fun y => α y (chartLocalFrame (I := I) x j y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) m
      (fun y => TotalSpace.mk' E y (metricSharp g y (α y))) x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsManifold I (m + 1) M := IsManifold.of_le (n := ∞)
    (calc m + 1 ≤ ∞ + 1 := add_le_add ENat.LEInfty.out le_rfl
          _ = ∞ := ENat.coe_top_add_one)
  let _ (y : M) : FiniteDimensional ℝ (TangentSpace I y) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  let Φ : ∀ y : M, TangentSpace I y →L[ℝ] ℝ := fun y => (α y).toContinuousLinearMap
  have he (y : M) : metricSharp g y (α y) = rieszDual (I := I) y (Φ y) := by
    apply eq_rieszDual_iff_inner_eq.mpr
    intro v
    exact inner_metricSharp g y (α y) v
  have h := contMDiffAt_rieszDual (I := I) (n := m) x (mem_chart_source H x)
    (Φ := Φ) hα
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
    congrArg (TotalSpace.mk' E y) (he y))

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

/-- Raising an actual smooth covector by the original metric preserves its regularity.
The temporary Riesz representation in the proof equals the unchanged original sharp map. -/
theorem contMDiffAt_metricSharp {m : WithTop ℕ∞} [ENat.LEInfty m] {x : M}
    (g : SmoothRiemannianMetric I M) (α : ∀ y : M, TangentSpace I y →L[ℝ] ℝ)
    (hα : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) m
      (fun y => TotalSpace.mk' (E →L[ℝ] ℝ) y (α y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) m
      (fun y => TotalSpace.mk' E y (metricSharp g y (α y).toLinearMap)) x := by
  apply sharp_contMDiffAt_of_evaluation g (fun y => (α y).toLinearMap) x
  intro j
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hf := ((contMDiffOn_chartLocalFrame (I := I) (n := ∞) x j).contMDiffAt
    ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) x))).of_le (ENat.LEInfty.out : m ≤ ∞)
  have h := hα.clm_bundle_apply (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) hf
  exact (Bundle.contMDiffAt_totalSpace.mp h).2

end DifferentialGeometry.Geometry.Operator

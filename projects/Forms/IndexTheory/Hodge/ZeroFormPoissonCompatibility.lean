import IndexTheory.Hodge.HarmonicZeroForm

/-! # The precise componentwise compatibility condition for scalar Poisson equations -/
noncomputable section
set_option autoImplicit false
open Manifold MeasureTheory Set DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff Topology BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem pairing_zero_of_componentwise_integral_eq_zero
    (g : SmoothRiemannianMetric I M) (f h : DifferentialForm I M 0)
    (hf : ∀ x₀ : M, (∫ x in connectedComponent x₀, toFunction f x
      ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g)) = 0)
    (hh : IsLocallyConstant (toFunction h)) : metricFormL2Inner g f h = 0 := by
  classical
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let : Fintype (ConnectedComponents M) := Fintype.ofFinite _
  let r : ConnectedComponents M → M := fun c => Classical.choose (ConnectedComponents.surjective_coe c)
  have hr (c : ConnectedComponents M) : ConnectedComponents.mk (r c) = c :=
    Classical.choose_spec (ConnectedComponents.surjective_coe c)
  let U : ConnectedComponents M → Set M := fun c => connectedComponent (r c)
  have hU (c : ConnectedComponents M) : U c = ConnectedComponents.mk ⁻¹' {c} := by
    change connectedComponent (r c) = _
    rw [← connectedComponents_preimage_singleton, hr c]
  have hcover : (⋃ c, U c) = (univ : Set M) := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    refine ⟨ConnectedComponents.mk x, ?_⟩
    rw [hU]
    rfl
  have hdisj : Pairwise (fun c d => Disjoint (U c) (U d)) := by
    intro c d hcd
    rw [hU, hU]
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : ConnectedComponents.mk x = c := hx
    have hy' : ConnectedComponents.mk x = d := hy
    exact hcd (hx'.symm.trans hy')
  have hmeas (c : ConnectedComponents M) : MeasurableSet (U c) :=
    isClosed_connectedComponent.measurableSet
  let _ := DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hi : Integrable (fun x => toFunction f x * toFunction h x)
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g) := by
    simpa using! ((contMDiff_toFunction f).continuous.mul
      (contMDiff_toFunction h).continuous).continuousOn.integrableOn_compact isCompact_univ
  rw [metricFormL2Inner_zeroForm, ← setIntegral_univ, ← hcover,
    integral_iUnion_fintype hmeas hdisj (fun _ => hi.integrableOn)]
  apply Finset.sum_eq_zero
  intro c _
  have he : EqOn (fun x => toFunction f x * toFunction h x)
      (fun x => toFunction f x * toFunction h (r c)) (U c) := by
    intro x hx
    change toFunction f x * toFunction h x = toFunction f x * toFunction h (r c)
    rw [hh.apply_eq_of_isPreconnected isPreconnected_connectedComponent hx mem_connectedComponent]
  rw [setIntegral_congr_fun (hmeas c) he, integral_mul_const]
  change (∫ x in connectedComponent (r c), toFunction f x
      ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g)) *
      toFunction h (r c) = 0
  rw [hf, zero_mul]

/-- Orthogonality to harmonic functions is exactly zero integral on each
connected component. A single total-mean condition is insufficient when the
manifold is disconnected. -/
theorem orthogonal_harmonicZeroForms_iff_componentwise_integral_eq_zero
    (g : SmoothRiemannianMetric I M) (f : DifferentialForm I M 0) :
    (∀ h : DifferentialForm I M 0, metricHodgeLaplacian g 0 h = 0 →
      metricFormL2Inner g f h = 0) ↔
    ∀ x₀ : M, (∫ x in connectedComponent x₀, toFunction f x
      ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g)) = 0 := by
  constructor
  · intro horth x₀
    classical
    let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
    let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
    let χ : LocallyConstant M ℝ := (LocallyConstant.const M (1 : ℝ)).indicator
      (isClopen_connectedComponent (x := x₀))
    have hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ := by
      intro x
      exact contMDiffAt_const.congr_of_eventuallyEq (χ.isLocallyConstant.eventually_eq x)
    have hχloc : IsLocallyConstant (toFunction (ofFunction χ hχ)) := by
      rw [toFunction_ofFunction]
      change IsLocallyConstant χ.toFun
      exact χ.isLocallyConstant
    have hz := horth (ofFunction χ hχ)
      ((metricHodgeLaplacian_zero_eq_zero_iff_isLocallyConstant g _).2 hχloc)
    rw [metricFormL2Inner_zeroForm, toFunction_ofFunction] at hz
    have he : (fun x => toFunction f x * χ x) = (connectedComponent x₀).indicator (toFunction f) := by
      funext x
      by_cases hx : x ∈ connectedComponent x₀ <;> simp [χ, hx]
    rw [he, integral_indicator isClosed_connectedComponent.measurableSet] at hz
    exact hz
  · intro hf h hh
    exact pairing_zero_of_componentwise_integral_eq_zero g f h hf
      ((metricHodgeLaplacian_zero_eq_zero_iff_isLocallyConstant g h).1 hh)

end IndexTheory

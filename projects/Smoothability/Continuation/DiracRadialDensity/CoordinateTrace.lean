import Smoothability.Topology.TangentMetricCoordinateDivergence
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The original weighted divergence as a coordinate derivative trace

The coordinate field below is the second component of the actual tangent trivialization,
composed with the same inverse preferred chart. Its differentiability follows from the
original section hypothesis and interior membership. The basis used in the finite sum is
exactly the original `Module.finBasis`; determinant or Haar normalizations do not enter.
-/

noncomputable section

open Bundle Set Filter TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual weighted metric divergence is the trace of the derivative of the weighted
coordinate field. Its differentiability is derived from the original section hypothesis
and interior membership. -/
theorem chartVolumeDensity_mul_divergence_eq_trace_fderiv
    (s : TangentSpinLift I M) (a x : M)
    (hx : x ∈ (trivializationAt F (TangentSpace I) a).baseSet)
    (hInt : I.IsInteriorPoint x) (Y : ∀ y : M, TangentSpace I y)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (Y y)) x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let e := trivializationAt F (TangentSpace I) a
    let χ := extChartAt I a
    let Z := fun z : F => (e (TotalSpace.mk' F (χ.symm z) (Y (χ.symm z)))).2
    let ρ := chartVolumeDensity (I := I) a ∘ χ.symm
    chartVolumeDensity (I := I) a x * divergence I Y x =
      LinearMap.trace ℝ F (fderiv ℝ (fun z => ρ z • Z z) (χ x)).toLinearMap := by
  classical
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  let e := trivializationAt F (TangentSpace I) a
  let χ := extChartAt I a
  let b := Module.finBasis ℝ F
  let δ := chartVolumeDensity (I := I) a
  let Z := fun z : F => (e (TotalSpace.mk' F (χ.symm z) (Y (χ.symm z)))).2
  let ρ := δ ∘ χ.symm
  let W := fun z : F => ρ z • Z z
  have hx' : x ∈ (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  have hxχ : x ∈ χ.source := by
    dsimp only [χ]
    simpa only [extChartAt_source] using hx'
  have hi : χ x ∈ interior χ.target :=
    (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero
      (chart_mem_atlas H a) hx').mp hInt
  have hRange : range I ∈ nhds (χ x) :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hi)
      (extChartAt_target_subset_range a)
  have hInv := (mdifferentiableWithinAt_extChartAt_symm (I := I)
    (χ.map_source hxχ)).mdifferentiableAt hRange
  have hread : MDifferentiableAt I 𝓘(ℝ, F)
      (fun y => (e (TotalSpace.mk' F y (Y y))).2) x :=
    (e.mdifferentiableAt_section_iff I Y hx).1 hY
  have hread' : MDifferentiableAt I 𝓘(ℝ, F)
      (fun y => (e (TotalSpace.mk' F y (Y y))).2) (χ.symm (χ x)) := by
    rw [χ.left_inv hxχ]
    exact hread
  have hZ : DifferentiableAt ℝ Z (χ x) :=
    (hread'.comp (χ x) hInv).differentiableAt
  have hδ : MDifferentiableAt I 𝓘(ℝ) δ x :=
    ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) a).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hδ' : MDifferentiableAt I 𝓘(ℝ) δ (χ.symm (χ x)) := by
    rw [χ.left_inv hxχ]
    exact hδ
  have hρ : DifferentiableAt ℝ ρ (χ x) :=
    (hδ'.comp (χ x) hInv).differentiableAt
  have hW : DifferentiableAt ℝ W (χ x) := hρ.smul hZ
  have hbase : ∀ᶠ z in nhds (χ x), χ.symm z ∈ e.baseSet := by
    apply hInv.continuousAt.preimage_mem_nhds
    rw [χ.left_inv hxχ]
    exact e.open_baseSet.mem_nhds hx
  have htrace :
      (∑ i, fderiv ℝ ((fun y => δ y * e.localFrameCoeff I b i y (Y y)) ∘
        χ.symm) (χ x) (b i)) =
      LinearMap.trace ℝ F (fderiv ℝ W (χ x)).toLinearMap := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    let C : F →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
    have heq : ((fun y => δ y * e.localFrameCoeff I b i y (Y y)) ∘ χ.symm)
        =ᶠ[nhds (χ x)] (fun z => C (W z)) := by
      filter_upwards [hbase] with z hz
      change δ (χ.symm z) * e.localFrameCoeff I b i (χ.symm z) (Y (χ.symm z)) =
        b.repr (ρ z • Z z) i
      rw [e.localFrameCoeff_eq_coeff (b := b) hz]
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
      rfl
    have hc : HasFDerivAt (fun z => C (W z))
        (C.comp (fderiv ℝ W (χ x))) (χ x) :=
      C.hasFDerivAt.comp (χ x) hW.hasFDerivAt
    calc
      fderiv ℝ ((fun y => δ y * e.localFrameCoeff I b i y (Y y)) ∘
          χ.symm) (χ x) (b i) = fderiv ℝ (fun z => C (W z)) (χ x) (b i) :=
        congrArg (fun L : F →L[ℝ] ℝ => L (b i)) heq.fderiv_eq
      _ = C (fderiv ℝ W (χ x) (b i)) :=
        congrArg (fun L : F →L[ℝ] ℝ => L (b i)) hc.fderiv
      _ = (LinearMap.toMatrix b b (fderiv ℝ W (χ x)).toLinearMap) i i :=
        (LinearMap.toMatrix_apply b b (fderiv ℝ W (χ x)).toLinearMap i i).symm
  change δ x * divergence I Y x =
    LinearMap.trace ℝ F (fderiv ℝ W (χ x)).toLinearMap
  exact (s.chartVolumeDensity_mul_divergence_fderiv a x hx hInt Y hY).trans htrace

end Smoothability.TangentSpinLift

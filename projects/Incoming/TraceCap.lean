/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted use of NativePhysicalRow and the pointwise comparison for the restricted heat.
-/
import PhysicalCore
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRowglue
import OriginalScalarPathsSources

open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Integral.Measure
open scoped BoundedContinuousFunction Manifold ContDiff Topology InnerProductSpace
open private testMap test_positive test_inner
  from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalRow
open private proper_clock from OriginalScalarPathsSources
open private heat_restrict from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove
open private trace_probability from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRowglue

namespace MMPCheck

/-- A positive physical class with the bounded continuous test inequality
is dominated as a measure. This uses the original class, without selecting
a second representative of the heat operator. -/
theorem cap_of_tests {V : Type*} [TopologicalSpace V] [MeasurableSpace V]
    [BorelSpace V] [NormalSpace V] (ν : Measure V) [IsFiniteMeasure ν] [ν.WeaklyRegular]
    (k : Lp ℝ 2 ν) (K : ℝ) (hp : ∀ᵐ x ∂ν, 0 ≤ k x)
    (hb : ∀ f : V →ᵇ ℝ, (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂nativeRowMeasure ν k) ≤ K * ∫ x, f x ∂ν) :
    nativeRowMeasure ν k ≤ ENNReal.ofReal K • ν := by
  have hu : ∀ᵐ x ∂ν, 0 ≤ (K • testMap ν 1 - k : Lp ℝ 2 ν) x := by
    apply test_positive
    intro f hf
    have h1 : ⟪testMap ν 1, testMap ν f⟫_ℝ = ∫ x, f x ∂ν := by
      rw [test_inner]
      apply integral_congr_ae
      filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 ν ℝ (1 : V →ᵇ ℝ)] with x hx
      change testMap ν 1 x = 1 at hx
      rw [hx, one_mul]
    have hk : ⟪k, testMap ν f⟫_ℝ = ∫ x, f x ∂nativeRowMeasure ν k := by
      rw [test_inner, nativeRowMeasure, integral_withDensity_eq_integral_toReal_smul₀
        (Lp.aestronglyMeasurable _).aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [hp] with x hx
      rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
    rw [inner_sub_left, real_inner_smul_left, h1, hk]
    exact sub_nonneg.mpr (hb f hf)
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [hu, Lp.coeFn_sub (K • testMap ν 1) k, Lp.coeFn_smul K (testMap ν 1),
    BoundedContinuousFunction.coeFn_toLp 2 ν ℝ (1 : V →ᵇ ℝ)] with x hv hs hm h1
  change testMap ν 1 x = 1 at h1
  rw [hs, Pi.sub_apply, hm, Pi.smul_apply, smul_eq_mul, h1, mul_one] at hv
  exact ENNReal.ofReal_le_ofReal (sub_nonneg.mp hv)

noncomputable section
attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Type*} [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]
    [T2Space U] [SigmaCompactSpace U]
    {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V]
    {D : RealTimeInterval}
local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- Recover the bound on the physical rows directly from the incoming
scalar smoothing estimate at the source s. The set W can be smaller than
the full regular locus. The terminal marking q must have dense range. -/
theorem cap_of_scalar_smoothing (S : SolutionOn (I := II) (M := U) D)
    (A : SolutionOn (I := II) (M := V) D) (T s : ℝ) (hs : s ∈ Ioo 0 T)
    (hS : IsSolutionOn S) (hv : nativeVarianceGeometry S 0 T)
    (a : ℝ → ℝ → ℝ) (K : ℝ → ℝ) (smooth : nativeScalarSmoothing S s T a K)
    (i : U → V) (hi : IsLocalDiffeomorph II II ∞ i)
    (hg : ∀ t ∈ Ioo s T, ∀ (x : U) (v w : TangentSpace II x),
      (S.family.metric t).inner x v w =
        (A.family.metric t).inner (i x) (mfderiv II II i x v) (mfderiv II II i x w))
    {W N : Type*} [TopologicalSpace N] (q : W → N) (j : W → U) (hd : DenseRange q)
    (Q : ℝ → ℝ → (V →ᵇ ℝ) → V →ᵇ ℝ) (hQ : nativeDiscHeatEvolution A T Q) :
    let μ := riemannianVolumeMeasure II U (S.family.metric s)
    let ν := riemannianVolumeMeasure II V (A.family.metric s)
    MeasurePreserving i μ ν → ∀ k : N → Lp ℝ 2 ν,
      nativeDiscRowTrace ν q (i ∘ j) T (Q s) k →
      ∀ y, IsProbabilityMeasure (nativeRowMeasure ν (k y)) ∧
        nativeRowMeasure ν (k y) ≤ ENNReal.ofReal (K s) • ν := by
  intro μ ν hmap k htrace y
  obtain ⟨_, _, _, hfin, hsl⟩ := proper_clock S hv hs.1 hs.2
  have hν : IsFiniteMeasure ν := by
    rw [← hmap.map_eq]
    infer_instance
  let : TopologicalSpace.MetrizableSpace V := Manifold.metrizableSpace II V
  obtain ⟨hp, hm⟩ := htrace.1 y
  refine ⟨trace_probability _ _ hp hm, cap_of_tests ν (k y) (K s) hp ?_⟩
  intro f hf
  obtain ⟨ht, _, htest⟩ := smooth s ⟨le_rfl, hs.2⟩
  let u := f.compContinuous ⟨i, hi.contMDiff.continuous⟩
  obtain ⟨H, hH, h₀, hbound⟩ := htest u
  obtain ⟨hpath, hinit⟩ := hQ s hs f
  have hr := heat_restrict S A i hi hg hpath
  have hc := (native_continuous_heat_trace S hS s T hsl).2
  have hle := ((hc _ hr).2.2 _ hH).2 (fun x => by
    rw [hinit, h₀]
    exact le_rfl)
  have hint : (∫ x, f x ∂ν) = ∫ x, u x ∂μ := by
    rw [← hmap.map_eq]
    exact integral_map hmap.measurable.aemeasurable f.continuous.aestronglyMeasurable
  have hcst := (htrace.2 f).1
  refine hd.induction_on y (isClosed_le hcst continuous_const) ?_
  intro w
  apply le_of_tendsto_of_tendsto ((htrace.2 f).2 w) (ht.mul_const (∫ x, f x ∂ν))
  filter_upwards [Ioo_mem_nhdsLT hs.2] with t h
  rw [hint]
  exact (hle t ⟨h.1.le, h.2⟩ (j w)).trans (hbound (fun x => hf (i x)) t h (j w))

end
end MMPCheck

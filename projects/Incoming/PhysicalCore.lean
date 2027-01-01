/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted adaptation of NativeOpenSlope and NativeDiscMarkingHeattest.
-/
import CoreTest
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeattest
import OriginalLogVarianceSources

open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped BoundedContinuousFunction Manifold ContDiff Topology
open private carry_test carry_laplace
  from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeattest
open DifferentialGeometry.Analysis.ConvexLogCutoff
open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff
open private lap_cost gradient_cost from RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation
open private unit_smoothing from RicciFlow.Geometry.Flow.RicciFlow.NativeProperLipschitz

namespace MMPCheck

noncomputable section
attribute [local instance] ComplexManifold.realIsManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Type*} [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]
    [T2Space U] [SigmaCompactSpace U] [Nonempty U] [PreconnectedSpace U]
    {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [PreconnectedSpace V]

local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- Transfer just the cutoffs, before smoothing the physical maximizing test.
No bound on the derivative of an inverse chart near its boundary is needed. -/
theorem physical_cutoffs {D : RealTimeInterval} (S : SolutionOn (I := II) (M := U) D)
    (T s : ℝ) (hs : s ∈ Ioo 0 T) (hl : nativeVarianceGeometry S 0 T)
    (h : SmoothRiemannianMetric II V) (i : U → V) (hi : IsLocalDiffeomorph II II ∞ i)
    (hj : Function.Injective i) (hp : nativeDiscPrincipalRange E (range i))
    (hg : ∀ (x : U) (v w : TangentSpace II x),
      (S.family.metric s).inner x v w = h.inner (i x) (mfderiv II II i x v) (mfderiv II II i x w)) :
    let μ := riemannianVolumeMeasure II U (S.family.metric s)
    let ν := riemannianVolumeMeasure II V h
    MeasurePreserving i μ ν ∧
    ∃ χ : ℕ → C^∞⟮II, V; ℝ⟯,
      (∀ j, HasCompactSupport (χ j) ∧ ∀ x, χ j x ∈ Icc 0 1) ∧
      (∀ᵐ x ∂ν, Tendsto (fun j => χ j x) atTop (𝓝 1)) ∧
      Tendsto (fun j => ∫ x, normGradSqFun h (χ j) x ∂ν) atTop (𝓝 0) := by
  intro μ ν
  obtain ⟨b, hsb, hb⟩ := exists_between hs.2
  obtain ⟨L, K, hL, hcomp, hΔ⟩ := (hl.2 s b hs.1 hsb hb).2.1
  have h0 := hΔ 0 (left_mem_Icc.mpr (sub_nonneg.mpr hsb.le))
  rw [add_zero] at h0
  let χ := logCut L
  have hc := logCut_support L hcomp
  have hu₀ (j : ℕ) (x : U) : χ j x ∈ Icc (0 : ℝ) 1 :=
    (cutoff_spec j).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hL x)))
  have hcost : Tendsto (fun j => ∫ x, |ΔG (S.family.metric s) (χ j) x| ∂μ) atTop (𝓝 0) := by
    have ht : Tendsto (fun j : ℕ => 2 * K / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun j : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
    exact squeeze_zero (fun j => integral_nonneg fun x => abs_nonneg _)
      (fun j => (lap_cost (S.family.metric s) L j (hc j) K h0).2) ht
  obtain ⟨_, _, hm, hv, _⟩ := native_disc_marking_restore (S.family.metric s) h i hi hj hp hg
  have hmap : Measure.map i μ = ν := hv.map_eq
  choose η hη hu he using fun j => carry_test i hi hj (χ j) (hc j) (hu₀ j)
  refine ⟨hv, η, fun j => ⟨hη j, hu j⟩, ?_, ?_⟩
  · rw [← hmap]
    apply hm.ae_map_iff.mpr
    apply ae_of_all
    intro x
    exact (tendsto_cutoff (-L x)).congr' (Eventually.of_forall fun j => (he j x).symm)
  have hcost' : Tendsto (fun j => ∫ x, |ΔG h (η j) x| ∂ν) atTop (𝓝 0) := by
    refine hcost.congr' (Eventually.of_forall fun j => ?_)
    change _ = ∫ x, |ΔG h (η j) x| ∂ν
    rw [← hmap, hm.integral_map]
    simp only [carry_laplace _ _ i hi hg (χ j) (η j) (he j)]
  refine squeeze_zero (fun j => integral_nonneg (normGradSqFun_nonneg h (η j)))
    (fun j => ?_) hcost'
  have hd : Integrable (ΔG h (η j)) ν :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure h
      (Δ_g_contMDiff h (η j)).continuous
      (hasCompactSupport_divergence_g h (hasCompactSupport_grad_g h (η j) (hη j)))
  exact (gradient_cost h (η j) (hη j) (hu j) hd.abs).2

omit [PreconnectedSpace V] in
/-- Smooth only on the successive compact supports. -/
theorem core_from_cutoffs (g : SmoothRiemannianMetric II V) (f : V →ᵇ ℝ)
    (hf : ∀ x y, edist (f x) (f y) ≤ riemannianEDistOf g x y) :
    let ν := riemannianVolumeMeasure II V g
    IsFiniteMeasure ν → ∀ χ : ℕ → C^∞⟮II, V; ℝ⟯,
      (∀ j, HasCompactSupport (χ j) ∧ ∀ x, χ j x ∈ Icc 0 1) →
      (∀ᵐ x ∂ν, Tendsto (fun j => χ j x) atTop (𝓝 1)) →
      Tendsto (fun j => ∫ x, normGradSqFun g (χ j) x ∂ν) atTop (𝓝 0) →
      nativeSlopeCore g f (fun _ => 1) := by
  intro ν hν χ hc ht he
  refine ⟨integrable_const _, ae_of_all _ (fun _ => zero_le_one), χ, hc, ht, he, ?_⟩
  intro a ha
  let δ := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hd (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have hd' : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v hv using fun j => unit_smoothing g ⊤ f hf _ (hc j).1
    (fun _ _ => trivial) a ha (δ j) (hd j)
  refine ⟨‖f‖ + 1, v, by positivity, ?_, ?_⟩
  · filter_upwards [ht] with x hx
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ hd'
    filter_upwards [hx.eventually_ne one_ne_zero] with j hj
    exact (hv j x (subset_tsupport _ hj)).1
  intro j
  apply ae_of_all
  intro x hx
  refine ⟨?_, (hv j x hx).2⟩
  have hδ : δ j ≤ 1 := div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have htri := abs_add_le (v j x - f x) (f x)
  rw [sub_add_cancel] at htri
  exact htri.trans ((add_le_add ((hv j x hx).1.trans hδ) (f.norm_coe_le_norm x)).trans_eq
    (add_comm _ _))

end
end MMPCheck

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NestedPhysicalRows
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.WeakPhysicalEntropy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.WeakPhysicalInitialConcentration
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.OrbifoldOverlap

/-! # Physical approximations of the prescribed measured tangent

The two pointed limits select one sequence of nested closed-source rescalings
and one common complete separable correspondence, as in Bamler–Chow–Deng–Ma–Zhang,
Proposition 3.1 and Bamler II, journal Theorem 6.24. The scale in the entropy
and physical-time formulas is the square of the product of the length scales.
-/

noncomputable section
open Set Filter MeasureTheory Bamler Function TopologicalSpace Manifold
open scoped Topology NNReal ENNReal ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
universe u
namespace BryantBlueprint
open MetricFlow MetricFlowPair Bamler.SmoothFlow
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩

/-- The finite-time poles, the second poles at one common time, the physical
scales and the correspondence of a single sequence converging to `Q`. -/
structure PhysicalTangentSequence (S : ClosedFlowSource.{u})
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) where
  /-- The singleton terminal slice is part of the original tangent convergence. -/
  terminal : Q.HasSingletonSlice 0
  time : ℕ → Ico 0 S.endTime
  pole : ∀ n, S.flow.Slice (time n)
  scale : ℕ → ℝ≥0
  [scale_ne : ∀ n, NeZero (scale n)]
  secondTime : ℝ
  actual : ∀ n, secondTime ∈ (S.flow.rescaledPointedPair (time n) (pole n) (scale n)).times
  secondPole : ∀ n, (S.flow.rescaledPointedPair (time n) (pole n) (scale n)).flow.Slice
    ⟨secondTime, actual n⟩
  secondScale : ℕ → ℝ≥0
  [secondScale_ne : ∀ n, NeZero (secondScale n)]
  secondScale_zero : Tendsto (fun n => (secondScale n : ℝ)) atTop (𝓝 0)
  product_diverges : Tendsto (fun n => (secondScale n : ℝ) * (scale n : ℝ)) atTop atTop
  regular : ∀ K : ℝ, ∀ᶠ n in atTop, ∀ r ∈ Icc (-K) 0,
    (time n : ℝ) + secondTime / (scale n : ℝ)^2 +
      r / ((secondScale n : ℝ) * (scale n : ℝ))^2 ∈ Ioo 0 S.endTime
  correspondence : Correspondence.{u,u} (fun o => (rescaledPairFamily (fun n =>
    (S.flow.rescaledPointedPair (time n) (pole n) (scale n)).pointedPast
      ⟨secondTime, actual n⟩ (secondPole n)) secondTime Q secondScale o).flow) (Iic 0)
  complete : ∀ v, CompleteSpace (correspondence.Space v)
  separable : ∀ v, SeparableSpace (correspondence.Space v)
  times_eq : correspondence.times none = Q.times
  converges : ConvergesWithinOnCompacts (rescaledPairFamily (fun n =>
    (S.flow.rescaledPointedPair (time n) (pole n) (scale n)).pointedPast
      ⟨secondTime, actual n⟩ (secondPole n)) secondTime Q secondScale) correspondence ∅

/-- Construction for a prescribed stationary measured limit and a prescribed
tangent at any of its poles. The concentration of both flows follows from
the closed source and the stationary presentation. -/
theorem physicalTangentSequence_of_stationary {X : Type u} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] (S : ClosedFlowSource.{u})
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) {e : SliceCoordinates X (P.flow.restrict hdom)}
    {d : X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop} {L : (X → ℝ) → X → ℝ}
    (he : IsGeometricPresentation e (fun _ => d) sm (fun _ => L))
    (hcut : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1)
    (s : P.times) (q : P.flow.Slice s) {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (ht : P.IsTangentFlowAtInfinity s q Q) : Nonempty (PhysicalTangentSequence S Q) := by
  obtain ⟨_, t, p, l, hl, _, hconv⟩ := hB
  let t₁ : Iio (0 : ℝ) := ⟨-1, by norm_num⟩
  let : MetrizableSpace X := (e t₁).isEmbedding.metrizableSpace
  let : SecondCountableTopology X := (e t₁).isEmbedding.secondCountableTopology
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  have hP := hconv.isHConcentrated_of_stationary hdom he hcut
    (fun n => S.isHConcentrated.rescaledPointedPair (t n) (p n) (l n))
  obtain ⟨N, hs, x, δ, hδne, hδ, hprod, hw, D, hDc, hDs, hDt, hD⟩ :=
    exists_nested_pointed_tangent t p l hconv S.isHConcentrated hP s q ht
  exact ⟨{
    terminal := by obtain ⟨_, _, _, h⟩ := ht; exact h.1
    time := fun n => t (n+N)
    pole := fun n => p (n+N)
    scale := fun n => l (n+N)
    scale_ne := fun n => hl (n+N)
    secondTime := s
    actual := hs
    secondPole := x
    secondScale := δ
    secondScale_ne := hδne
    secondScale_zero := hδ
    product_diverges := hprod
    regular := hw
    correspondence := D
    complete := hDc
    separable := hDs
    times_eq := hDt
    converges := hD }⟩

/-- A measured stationary cylindrical singularity model yields a single
physical source sequence converging to a round measured tangent. -/
theorem CylindricalSourceData.exists_physical_tangent_sequence {X : Type u} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] {d : X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop}
    {L : (X → ℝ) → X → ℝ} (h : CylindricalSourceData X d sm L)
    (hcut : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1) :
    ∃ (S : ClosedFlowSource.{u}) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
      HasRoundThreeCylinderSlices Q ∧ Nonempty (PhysicalTangentSequence S Q) := by
  obtain ⟨P, ⟨S,hB⟩, ⟨s,q,Q,ht,hround⟩, hdom, e, he⟩ := h
  exact ⟨S,Q,hround,physicalTangentSequence_of_stationary S hB hdom he hcut s q ht⟩

/-- The original smooth singularity-model hypotheses already supply the
cutoffs needed to construct the physical approximation. -/
theorem SmoothCylindricalModel.exists_physical_tangent_sequence
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    [IsManifold 𝓘(ℝ, Euc 4) ∞ M] [T3Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, Euc 4) M} {f : C^∞⟮𝓘(ℝ, Euc 4), M; ℝ⟯}
    (h : SmoothCylindricalModel g f) :
    ∃ (S : ClosedFlowSource.{u}) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
      HasRoundThreeCylinderSlices Q ∧ Nonempty (PhysicalTangentSequence S Q) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  apply h.limits.exists_physical_tangent_sequence
  intro K U hK hU hKU
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨φ, hzero, hone, hφ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    𝓘(ℝ, Euc 4) isOpen_interior.isClosed_compl hK.isClosed
    (disjoint_left.mpr fun x hx hxK => hx (hKL hxK))
  have hsup : HasCompactSupport (φ : M → ℝ) := HasCompactSupport.intro' hL hL.isClosed
    fun x hx => hzero (fun hxi => hx (interior_subset hxi))
  exact ⟨φ, φ.contMDiff, φ.contMDiff.continuous, hsup, hone,
    fun x hx => hLU (interior_subset (not_not.mp (fun hxi => hx (hzero hxi)))), hφ⟩


namespace PhysicalTangentSequence
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
attribute [local instance] scale_ne secondScale_ne

/-- Original time of the second pole, also present when it is the omitted
zero-time face of its own pointed past. -/
abbrev physicalPoleTime (R : PhysicalTangentSequence S Q) (n : ℕ) : Ico 0 S.endTime :=
  S.flow.pointedPhysicalTime (R.time n) (R.pole n) (R.scale n) ⟨R.secondTime, R.actual n⟩

/-- Original pole for the probability rows of the final approximating pairs. -/
def physicalPole (R : PhysicalTangentSequence S Q) (n : ℕ) : S.flow.Slice (R.physicalPoleTime n) :=
  S.flow.pointedPhysicalPoint _ _ _ _ (R.secondPole n)

/-- The actual approximating pair in the correspondence. -/
abbrev approximant (R : PhysicalTangentSequence S Q) (n : ℕ) :=
  S.flow.nestedPointedPair (R.time n) (R.pole n) (R.scale n)
    ⟨R.secondTime, R.actual n⟩ (R.secondPole n) (R.secondScale n)

/-- Full H₄ concentration for every pair of the convergent physical sequence. -/
theorem isHConcentrated (R : PhysicalTangentSequence S Q) (n : ℕ) :
    (R.approximant n).flow.IsHConcentrated (bamlerHn 4) :=
  (S.isHConcentrated.rescaledPointedPair (R.time n) (R.pole n) (R.scale n)).rescaledPointedPair
    ⟨R.secondTime, R.actual n⟩ (R.secondPole n) (R.secondScale n)

/-- Time of an approximating slice on the original closed flow. -/
abbrev physicalSliceTime (R : PhysicalTangentSequence S Q) (n : ℕ) (v : (R.approximant n).times) :
    Ico 0 S.endTime :=
  S.flow.pointedPhysicalTime (R.time n) (R.pole n) (R.scale n)
    ((S.flow.rescaledPointedPair (R.time n) (R.pole n) (R.scale n)).flow.pointedPhysicalTime
      ⟨R.secondTime, R.actual n⟩ (R.secondPole n) (R.secondScale n) v)

/-- Actual times of a pointed past lie strictly before the physical second pole. -/
theorem physicalSliceTime_lt_pole (R : PhysicalTangentSequence S Q) (n : ℕ)
    (v : (R.approximant n).times) : R.physicalSliceTime n v < R.physicalPoleTime n :=
  parabolicPreTime_lt_iff.mpr ((S.flow.rescaledPointedPair (R.time n) (R.pole n) (R.scale n)).flow
    |>.pointedPhysicalTime_lt_pole ⟨R.secondTime, R.actual n⟩ (R.secondPole n) (R.secondScale n) v)

/-- Project the nested supported slice into the original smooth four-manifold. -/
def physicalCoordinate (R : PhysicalTangentSequence S Q) (n : ℕ) (v : (R.approximant n).times) :
    (R.approximant n).flow.Slice v → S.Space :=
  (S.coords (R.physicalSliceTime n v)).symm ∘ S.flow.nestedPhysicalPoint
    (R.time n) (R.pole n) (R.scale n) ⟨R.secondTime, R.actual n⟩
      (R.secondPole n) (R.secondScale n) v

/-- The distinguished measure in this same correspondence is the fundamental
solution based at the physical second pole, expressed on the smooth source. -/
theorem map_probability_eq_fundamental (R : PhysicalTangentSequence S Q) (n : ℕ)
    (v : (R.approximant n).times) (a : Ico 0 S.endTime) {K : KernelFunction S.Space}
    (hK : IsEvolvingHeatKernel S.solution.family.metric a (R.physicalPoleTime n) K)
    (ha : a ≤ R.physicalSliceTime n v) :
    ((R.approximant n).conjugate.probability v).toMeasure.map (R.physicalCoordinate n v) =
      (conjugateKernelProbability S.solution.family.metric K hK ha
        (R.physicalSliceTime_lt_pole n v).le le_rfl
        ((S.coords (R.physicalPoleTime n)).symm (R.physicalPole n))).toMeasure := by
  let θ := R.physicalSliceTime n v
  let β := R.physicalPoleTime n
  let proj := S.flow.nestedPhysicalPoint (R.time n) (R.pole n) (R.scale n)
    ⟨R.secondTime, R.actual n⟩ (R.secondPole n) (R.secondScale n) v
  have hp : Measurable (proj : (R.approximant n).flow.Slice v → S.flow.Slice θ) :=
    (S.flow.measurable_pointedPhysicalPoint _ _ _ _).comp
      ((S.flow.rescaledPointedPair (R.time n) (R.pole n) (R.scale n)).flow
        |>.measurable_pointedPhysicalPoint _ _ _ _)
  have hmap := Measure.map_map (μ := ((R.approximant n).conjugate.probability v).toMeasure)
    (S.coords θ).symm.continuous.measurable hp
  have hν := S.flow.nested_physical_probability (R.time n) (R.pole n) (R.scale n)
    ⟨R.secondTime, R.actual n⟩ (R.secondPole n) (R.secondScale n) v
  have hrow := congrArg ProbabilityMeasure.toMeasure
    (S.transitionProbabilityIn_eq_conjugateKernelProbability a β hK θ β ha
      (R.physicalSliceTime_lt_pole n v) le_rfl ((S.coords β).symm (R.physicalPole n)))
  change ((S.flow.kernel θ β _ ((S.coords β) ((S.coords β).symm (R.physicalPole n)))).map
    (S.coords θ).symm) = _ at hrow
  rw [Homeomorph.apply_symm_apply] at hrow
  exact hmap.symm.trans ((congrArg (Measure.map (S.coords θ).symm) hν).trans hrow)

/-- Tensor (equivalently time) dilation of the physical metric. -/
def metricDilation (R : PhysicalTangentSequence S Q) (n : ℕ) : ℝ :=
  ((R.secondScale n : ℝ) * (R.scale n : ℝ))^2

theorem metricDilation_pos (R : PhysicalTangentSequence S Q) (n : ℕ) :
    0 < R.metricDilation n := sq_pos_of_pos (mul_pos
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne _)))
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne _))))

theorem coe_physicalPoleTime (R : PhysicalTangentSequence S Q) (n : ℕ) :
    (R.physicalPoleTime n : ℝ) = (R.time n : ℝ) + R.secondTime / (R.scale n : ℝ)^2 := by
  change (R.secondTime - -((R.scale n : ℝ)^2 * (R.time n : ℝ))) / (R.scale n : ℝ)^2 = _
  have hl : (R.scale n : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne _)
  field_simp
  ring

/-- Every finite past window eventually carries its physical fundamental
solution and the same lower entropy bound at the actual second pole. -/
theorem exists_uniform_window_entropy (R : PhysicalTangentSequence S Q) :
    ∃ Y : ℝ, ∀ A : ℝ, 0 < A → ∀ᶠ n in atTop,
      ∃ (a : Ico 0 S.endTime), 0 < (a : ℝ) ∧
        (a : ℝ) = (R.physicalPoleTime n : ℝ) - A / R.metricDilation n ∧
        ∃ (K : KernelFunction S.Space) (hK : IsEvolvingHeatKernel
          S.solution.family.metric a (R.physicalPoleTime n) K),
          (∀ (s t : Ico 0 S.endTime) (has : a ≤ s) (hst : s < t)
            (htb : t ≤ R.physicalPoleTime n) (x : S.Space),
            transitionProbabilityIn S.coords s t hst.le x =
              conjugateKernelProbability S.solution.family.metric K hK has hst.le htb x) ∧
          ∀ τ ∈ Ioc 0 A, -Y ≤ pointedNashEntropy
            (rescaledMetricFamily S.solution.family.metric (R.metricDilation n)
              (R.metricDilation_pos n) (R.physicalPoleTime n))
            (rescaledKernel (Module.finrank ℝ (Euc 4)) K (R.metricDilation n)
              (R.physicalPoleTime n)) (-τ) 0
            ((S.coords (R.physicalPoleTime n)).symm (R.physicalPole n)) := by
  obtain ⟨Y,hY⟩ := S.exists_rescaled_pointedNash_anchor
  refine ⟨Y, ?_⟩
  intro A hA
  filter_upwards [R.regular A] with n hn
  let b := R.physicalPoleTime n
  have hα : (b : ℝ) - A / R.metricDilation n ∈ Ioo 0 S.endTime := by
    change (R.physicalPoleTime n : ℝ) - A / R.metricDilation n ∈ Ioo 0 S.endTime
    rw [R.coe_physicalPoleTime]
    simpa only [metricDilation, neg_div, sub_eq_add_neg] using
      hn (-A) (left_mem_Icc.mpr (neg_nonpos.mpr hA.le))
  let a : Ico 0 S.endTime := ⟨_, hα.1.le, hα.2⟩
  have hab : a < b := sub_lt_self _ (div_pos hA (R.metricDilation_pos n))
  obtain ⟨K,hK,hrow,hbound⟩ := hY a b hα.1 hab (R.physicalPole n)
  refine ⟨a, hα.1, rfl, K, hK, hrow, ?_⟩
  intro τ hτ
  exact hbound _ (R.metricDilation_pos n) τ hτ.1
    (sub_le_sub_left (div_le_div_of_nonneg_right hτ.2 (R.metricDilation_pos n).le) _) _

end PhysicalTangentSequence
end BryantBlueprint

namespace BryantOrbifold
open BryantBlueprint

/-- Smooth invariant cutoffs on the actual orbifold supply the corresponding
construction through isolated quotient points. -/
theorem CylindricalModel.exists_physical_tangent_sequence {X : Type u} [MetricSpace X]
    {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A} (h : CylindricalModel g f) :
    ∃ (S : ClosedFlowSource.{u}) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
      HasRoundThreeCylinderSlices Q ∧ Nonempty (PhysicalTangentSequence S Q) := by
  let : WeaklyLocallyCompactSpace X := ⟨fun p => by
    obtain ⟨φ, _, hone, hK, _⟩ := A.exists_smooth_bump isOpen_univ (mem_univ p)
    refine ⟨tsupport φ, hK, ?_⟩
    filter_upwards [hone] with y hy
    exact subset_closure (Function.mem_support.mpr (hy.trans_ne one_ne_zero))⟩
  apply h.limits.exists_physical_tangent_sequence
  intro K U hK hU hKU
  obtain ⟨φ, hcomp, hone, hsup, h01⟩ := A.exists_smooth_cutoff hK hU hKU
  exact ⟨φ, φ.smooth_lift, φ.continuous, hcomp, hone, subset_closure.trans hsup, h01⟩

end BryantOrbifold

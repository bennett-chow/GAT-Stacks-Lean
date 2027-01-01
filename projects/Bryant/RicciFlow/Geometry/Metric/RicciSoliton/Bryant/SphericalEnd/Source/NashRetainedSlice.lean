/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashChartEvaluation
import RicciFlow.Bamler.MetricFlow.ConvergenceChartConjugateShift
import RicciFlow.Bamler.MetricFlow.LocalLimitW1Convergence
import RicciFlow.Bamler.MetricFlow.ConjugateFlowHull
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepointCompact

/-! # Pointed Nash transfer at a common retained slice

Bamler II, Theorem 6.13(b), converts spatial convergence at the retained time into
convergence of the evaluation points within the point correspondence. The pole itself
may be at a moving time, and may lie outside the atlas.
-/
open Set Filter MeasureTheory Topology Bamler DifferentialGeometry.Integral.Measure
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ENNReal NNReal
noncomputable section
universe u v
namespace BryantBlueprint
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A} {H : ℝ≥0}

/-- At a common retained slice, the pushed forward recentered probability rows converge
weakly for arbitrary convergent poles. -/
theorem tendsto_recentered_probability_on_retained_slice (hS : Setting P C J H)
    {T : ∀ o, (P o).times} {x : ∀ o, (P o).flow.Slice (T o)} {J₀ : Set ℝ}
    (hx : C.PointConvergesWithin T x J₀) {s : ℝ} (hsJ : s ∈ J)
    (hs : ∀ o, s ∈ C.times o) (hst : ∀ o, s < (T o : ℝ)) :
    let ν := fun o => (P o).flow.kernelProbability ⟨s, C.subset_domain o (hs o)⟩
      (T o) (hst o).le (x o)
    let e := fun o => C.embedding o ⟨s, hs o⟩
    Tendsto (fun i => (ν (some i)).map (e (some i))) atTop (𝓝 ((ν none).map (e none))) := by
  dsimp only
  apply tendsto_probabilityMeasure_of_forall_lipschitz_unitInterval
  intro f L hL hf
  have h := hS.tendsto_integral_kernel_of_pointConvergesWithin hx hsJ
    ((P none).subset (C.subset_domain none (hs none)))
    (hst none) (C.subset_ambient none (hs none)) f hL hf
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.2 (ε/2) (half_pos hε)] with i hi
  have hε' := hi ⟨hs (some i), hs none⟩ (hst (some i))
  have h₁ := integral_map (μ := ((P (some i)).flow.kernelProbability
    ⟨s, C.subset_domain _ (hs (some i))⟩ _ (hst (some i)).le (x (some i))).toMeasure)
    (C.continuous_embedding (some i) ⟨s, hs (some i)⟩).aemeasurable
    f.continuous.aestronglyMeasurable
  have h₂ := integral_map (μ := ((P none).flow.kernelProbability
    ⟨s, C.subset_domain _ (hs none)⟩ _ (hst none).le (x none)).toMeasure)
    (C.continuous_embedding none ⟨s, hs none⟩).aemeasurable f.continuous.aestronglyMeasurable
  exact ((Real.dist_eq _ _).trans (congrArg₂ (fun a b => |a-b|) h₁ h₂)).trans_lt
    (hε'.trans_lt (half_lt_self hε))

/-- At a retained common time, all ambient sequences approaching the chart point give
the same limit of the recentered, two-point heat density. -/
theorem tendsto_recentered_heat_density_of_embedded (hS : Setting P C J H)
    (K : ConvergenceChart P C J) (x : (P none).flow.SpaceTime)
    (xs : ∀ i, (P (some i)).flow.SpaceTime) {J₀ : Set ℝ}
    (hx : C.PointConvergesWithin (fun o => (extend x xs o).time)
      (fun o => (extend x xs o).point) J₀)
    (κ : ℕ → ℕ) (hκ : StrictMono κ) (p : K.lim.Carrier) {s : ℝ}
    (ht : s ∈ interior K.lim.times) (htx : s < x.time) (hs : ∀ o, s ∈ C.times o)
    (htw : ConvergesWithinOnCompacts P C (J ∪ {s}))
    (y : ∀ i, (P (some (κ i))).flow.Slice ⟨s, C.subset_domain _ (hs _)⟩)
    (hy : Tendsto (fun i => C.embedding _ ⟨s, hs (some (κ i))⟩ (y i)) atTop
      (𝓝 (C.embedding none ⟨s, hs none⟩ (K.lim.slice ⟨s, interior_subset ht⟩ p)))) :
    Tendsto (fun i => (P (some (κ i))).flow.regularPartHeatKernel (xs (κ i))
      ⟨⟨s, C.subset_domain _ (hs _)⟩, y i⟩) atTop
      (𝓝 ((P none).flow.regularPartHeatKernel x
        (K.lim.toSpaceTime (p, ⟨s, interior_subset ht⟩)))) := by
  let ys := fun i => (⟨⟨s, C.subset_domain _ (hs _)⟩, y i⟩ : (P (some (κ i))).flow.SpaceTime)
  let z := K.lim.toSpaceTime (p, ⟨s, interior_subset ht⟩)
  let Y := extend (P := fun o => P (o.map κ)) z ys
  let point (o : Option ℕ) : (P (o.map κ)).flow.Slice ⟨s, C.subset_domain _ (hs _)⟩ :=
    match o with | none => K.lim.slice ⟨s, interior_subset ht⟩ p | some i => y i
  have h := ((htw.comp_strictMono hκ).pointConvergesWithin (hS.ordConnected none)
    (fun o => hs (o.map κ)) (mem_union_right J rfl) point hy).1
  let C' := C.reindex (Option.map κ)
  have h' := (pointConvergesWithin_iff C' _ _ _).mp h
  have hJ := (pointConvergesWithin_iff C' _ _ J).mpr ⟨h'.1, fun a b hab =>
    (h'.2 a b hab).mono_set (inter_subset_inter_left _ subset_union_left)⟩
  let Y' (o : Option ℕ) : (P (o.map κ)).flow.SpaceTime :=
    ⟨⟨s, C.subset_domain _ (hs _)⟩, point o⟩
  have he : Y' = Y := funext fun o => by cases o <;> rfl
  have hY := (pointConvergesWithin_congr (C := C') he J).mp hJ
  exact tendsto_recentered_heat_density_on_chart hS K x xs hx κ hκ p ht htx ys (fun _ => rfl) hY

end BryantBlueprint

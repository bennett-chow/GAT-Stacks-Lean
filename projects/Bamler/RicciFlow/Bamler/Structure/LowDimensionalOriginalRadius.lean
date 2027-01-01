/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalPointApproximation
import RicciFlow.Bamler.MetricFlow.RicciFlowConcentration
import RicciFlow.Bamler.Regularity.LowDimensionalRadius

/-! # Infinite original limit radius in dimension one -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler.SmoothFlow Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff NNReal ENNReal Topology
universe u v
namespace RicciFlow.Bamler.Structure

private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- Flat original dimension forces the same strict-past limit radius to be infinite. -/
theorem originalRadius_eq_top_of_dimension_le_one :
    ∀ (n : ℕ) [NeZero n], n ≤ 1 →
    ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
      [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
      [∀ i, IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (M i)]
      [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
      (D : ℕ → RealTimeInterval)
      (S : ∀ i, SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M i) (D i))
      (hi : ∀ i, OrdConnected (D i).carrier)
      (hf : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (S i).base.metric (D i).carrier)
      (K : ∀ i, KernelFunction (M i))
      (hK : ∀ i, IsEvolvingHeatKernelOn (S i).base.metric (D i).carrier (K i))
      (T : ℝ) (hT : ∀ i, IsGreatest (D i).carrier T) (pole : ∀ i, M i)
      (Iinf : Set ℝ) (Finf : MetricFlow.{u} Iinf) (hTinf : IsGreatest Iinf T)
      (pinf : Finf.Slice ⟨T, hTinf.1⟩) (_hI : Iinf.OrdConnected)
      (_hHinf : Finf.IsHConcentrated (bamlerHn n))
      (_hν : ∀ t, ((Finf.conjugateHeatKernelOfGreatest hTinf pinf).probability t :
        Measure (Finf.Slice t)).support = univ),
    let F : ∀ i, MetricFlow.{u} (D i).carrier :=
      fun i => metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)
    let μ : ∀ i, (F i).ConjugateHeatFlow :=
      fun i => (F i).conjugateHeatKernelOfGreatest (hT i) (pole i)
    let ν := Finf.conjugateHeatKernelOfGreatest hTinf pinf
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun i => (D i).carrier)
    let full : ∀ o, MetricFlow.{u} (domains o) := fun o => match o with
      | none => Finf | some i => F i
    ∀ C : Correspondence.{u, v} full Iinf,
      (∀ a b : ℝ, Icc a b ⊆ Iinf →
        (∀ᶠ i in atTop, Icc a b ⊆ (D i).carrier) ∧
        Tendsto (fun i => (C.restrictTime
          (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
          (some i) none (μ i) ν ∅) atTop (𝓝 0)) →
      ∀ R : Finf.SpaceTime → ℝ≥0∞,
        (∀ z : Finf.SpaceTime, (z.time : ℝ) < T →
          ∀ (t : ∀ i, (D i).carrier) (x : ∀ i, M i),
            C.PointConvergesWithin
              (fun o => match o with | none => z.time | some i => t i)
              (fun o => match o with | none => z.point | some i => x i) ∅ →
            Tendsto (fun i => curvatureRadius (S i) (x i) (t i)) atTop (𝓝 (R z))) →
        ∀ z : Finf.SpaceTime, (z.time : ℝ) < T → R z = ⊤ := by
  classical
  intro n _ hdim M _ _ _ _ _ _ D S hi hf K hK T hT pole Iinf Finf hTinf pinf hI hHinf hν
    F μ ν domains full C hconv R hR z hzt
  have hH : ∀ i, (F i).IsHConcentrated (bamlerHn n) := by
    intro i
    simpa only [finrank_euclideanSpace_fin] using
      isHConcentrated_metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)
  have hc : ∀ a b : ℝ, Icc a b ⊆ Iinf →
      volume (Icc a b \ Iinf) = 0 ∧
      (∀ᶠ i in atTop, Icc a b ⊆ (D i).carrier) ∧
      Tendsto (fun i => (C.restrictTime
        (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
        (some i) none (μ i) ν (∅ ∩ Icc a b)) atTop (𝓝 0) := by
    intro a b hab
    refine ⟨?_, (hconv a b hab).1, ?_⟩
    · rw [sdiff_eq_empty.mpr hab, measure_empty]
    · simpa only [empty_inter] using (hconv a b hab).2
  obtain ⟨ys, hys0, hys, _⟩ :=
    exists_pointConvergesWithin_of_compact_kernel_convergence Finf F ν hν μ hI
      (fun i => ⟨T, (hT i).1⟩) hHinf hH C hc z
  let Z : ∀ o, (full o).SpaceTime := fun o => match o with
    | none => z | some i => ys (some i)
  have hZ : ys = Z := by
    funext o
    cases o with
    | none => exact hys0
    | some i => rfl
  have hp : C.PointConvergesWithin (fun o => (Z o).time) (fun o => (Z o).point) ∅ :=
    hZ ▸ hys
  have hlim := hR z hzt (fun i => (ys (some i)).time) (fun i => (ys (some i)).point)
    ⟨hp.1, fun a b hab => hp.2 a b hab⟩
  have he (i : ℕ) : curvatureRadius (S i) (ys (some i)).point (ys (some i)).time = ⊤ :=
    curvatureRadius_eq_top_of_finrank_le_one (S i)
      (by simpa only [finrank_euclideanSpace_fin] using hdim) _ _
  have htop : Tendsto (fun i => curvatureRadius (S i) (ys (some i)).point
      (ys (some i)).time) atTop (𝓝 (⊤ : ℝ≥0∞)) := by
    have hfun : (fun i => curvatureRadius (S i) (ys (some i)).point (ys (some i)).time) =
        (fun _ : ℕ => (⊤ : ℝ≥0∞)) := funext he
    rw [hfun]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim htop

end RicciFlow.Bamler.Structure

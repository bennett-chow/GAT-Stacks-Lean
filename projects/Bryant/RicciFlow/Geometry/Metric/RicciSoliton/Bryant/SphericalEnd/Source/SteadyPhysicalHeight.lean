/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyHeightCompactness
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NestedPhysicalRows
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.PotentialDistance
import RicciFlow.MeasureTheory.Measure.SupportConvergence

/-! # Heights from the actual pointed blow-downs of the steady soliton

The normalized source potential defines a one-Lipschitz function on every
pointed rescaled slice. Weak convergence of the slice probabilities in a
common correspondence selects physical centering points, yielding a single
Lipschitz height on the whole limit slice.
-/

noncomputable section
open Set Filter Topology Function MeasureTheory Bamler
open DifferentialGeometry DifferentialGeometry.Geometry Manifold
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u v w
namespace BryantBlueprint.SphericalEnd
variable {I : Set ℝ} {F : MetricFlow.{u} I} {M : Type v} [TopologicalSpace M]

/-- Read a slice point of a pointed blow-down in the original steady coordinates. -/
def steadyPoint (e : SliceCoordinates M F) (t : I) (p : F.Slice t)
    (l : ℝ≥0) [NeZero l] (s : (F.rescaledPointedPair t p l).times)
    (x : (F.rescaledPointedPair t p l).flow.Slice s) : M :=
  (e (F.pointedPhysicalTime t p l s)).symm (F.pointedPhysicalPoint t p l s x)

/-- Scaling distance by `l` and the potential by the same `l` preserves the
source Lipschitz bound, with no regularity restriction on the slice point. -/
theorem lipschitzWith_steadyHeight (e : SliceCoordinates M F) (t : I) (p : F.Slice t)
    (l : ℝ≥0) [NeZero l] (s : (F.rescaledPointedPair t p l).times) (f : M → ℝ)
    (h : ∀ s x y, edist (f x) (f y) ≤ edist (e s x) (e s y))
    (o : (F.rescaledPointedPair t p l).flow.Slice s) :
    LipschitzWith 1 (fun x => (l : ℝ) * (f (steadyPoint e t p l s x) -
      f (steadyPoint e t p l s o))) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  let k := F.pointedPhysicalPoint t p l s
  let v := steadyPoint e t p l s
  have h₁ := h (F.pointedPhysicalTime t p l s) (v x) (v y)
  change edist (f (v x)) (f (v y)) ≤ _ at h₁
  simp only [v,steadyPoint,Homeomorph.apply_symm_apply] at h₁
  have hdist : dist (f (v x)) (f (v y)) ≤ dist (k x) (k y) :=
    by simpa only [k,v,steadyPoint,← dist_edist] using ENNReal.toReal_mono (edist_ne_top _ _) h₁
  have hs : dist x y = (l : ℝ) * dist (k x) (k y) := by
    have hh : edist x y = (l : ℝ≥0∞) * edist (k x) (k y) := rfl
    simpa only [← dist_edist, ENNReal.toReal_mul, ENNReal.coe_toReal] using
      congrArg ENNReal.toReal hh
  change dist ((l : ℝ) * (f (v x) - f (v o))) ((l : ℝ) * (f (v y) - f (v o))) ≤ _
  rw [Real.dist_eq, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg l.coe_nonneg]
  simpa only [NNReal.coe_one,one_mul,hs,Real.dist_eq] using
    (mul_le_mul_of_nonneg_left hdist l.coe_nonneg)

/-- The distance part of the stationary presentation and Hamilton's identity
supply the physical Lipschitz input for the normalized smooth steady soliton. -/
theorem steadyPotential_edist_le_in_presentation
    {M : Type v} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    [IsManifold (𝓘(ℝ, Euc 4)) ∞ M] [T3Space M]
    {g : SmoothRiemannianMetric (𝓘(ℝ, Euc 4)) M}
    {f : C^∞⟮𝓘(ℝ, Euc 4), M; ℝ⟯} (hs : PositiveSolitonChart g f)
    {e : SliceCoordinates M F} {smooth : (M → ℝ) → Prop}
    {L : ℝ → (M → ℝ) → M → ℝ}
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) smooth L) (s : I)
    (x y : M) : edist (f x) (f y) ≤ edist (e s x) (e s y) := by
  rw [he.distance]
  exact hs.potential_edist_le x y

/-- At a good slice of the rescaled *steady* flows, pick the physical centers
and extract a single height whose evaluation commutes with all point limits.
Only weak convergence of the embedded probabilities at the one time is used. -/
theorem exists_steadyHeight_on_measured_slice
    (e : SliceCoordinates M F) (t : I) (p : F.Slice t) (l : ℕ → ℝ≥0) [∀ n, NeZero (l n)]
    (s : ∀ n, (F.rescaledPointedPair t p (l n)).times)
    (f : M → ℝ) (hf : ∀ s x y, edist (f x) (f y) ≤ edist (e s x) (e s y))
    {Y : Type w} [MetricSpace Y] [TopologicalSpace.SeparableSpace Y]
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (i : ∀ n, (F.rescaledPointedPair t p (l n)).flow.Slice (s n) → Z) (hi : ∀ n, Isometry (i n))
    (j : Y → Z) (hj : Isometry j) (μ : ProbabilityMeasure Z)
    (hweak : Tendsto (fun n => ((F.rescaledPointedPair t p (l n)).conjugate.probability (s n)).map
      (i n)) atTop (𝓝 μ)) (q : Y) (hq : j q ∈ (μ : Measure Z).support) :
    ∃ (o : ∀ n, (F.rescaledPointedPair t p (l n)).flow.Slice (s n)) (σ : ℕ → ℕ) (u : Y → ℝ),
      Tendsto (fun n => i n (o n)) atTop (𝓝 (j q)) ∧ StrictMono σ ∧ LipschitzWith 1 u ∧ u q = 0 ∧
      ∀ (y : Y) (x : ∀ n, (F.rescaledPointedPair t p (l (σ n))).flow.Slice (s (σ n))),
        Tendsto (fun n => i (σ n) (x n)) atTop (𝓝 (j y)) → Tendsto
          (fun n => (l (σ n) : ℝ) * (f (steadyPoint e t p _ _ (x n)) -
            f (steadyPoint e t p _ _ (o (σ n))))) atTop (𝓝 (u y)) := by
  obtain ⟨o,ho⟩ := ProbabilityMeasure.exists_tendsto_points_of_mem_support_map_limit _ i
    (fun n => (hi n).continuous.measurable) hweak hq
  obtain ⟨σ,u,hσ,hu,hq',hc⟩ := exists_limit_of_lipschitz_heights i hi j hj _
    (fun n => lipschitzWith_steadyHeight e t p (l n) (s n) f hf (o n)) o (by simp) q ho
  exact ⟨o,σ,u,ho,hσ,hu,hq',hc⟩

end BryantBlueprint.SphericalEnd

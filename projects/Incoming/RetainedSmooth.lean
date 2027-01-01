/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted restriction of the Chow–Lu incoming smooth limit.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlimit
import DifferentialGeometry.Geometry.Metric.Pullback.CoefficientConvergence
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

/-! # Smooth convergence on a retained open

The inverse of an inherited chart agrees with the ambient inverse only
on the smaller target. This open set suffices to identify all derivatives
and retain the same bounds on compact subsets.
-/

noncomputable section

open Set Filter Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V] [T2Space V]

attribute [local instance] ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, F)

private theorem retained_coefficients (D : TopologicalSpace.Opens V)
    (x : D) (m : SmoothRiemannianMetric II V) :
    EqOn (pullbackMetricCoefficients m (chartAt F x.val).symm)
      (pullbackMetricCoefficients (m.restrictOpen D) (chartAt F x).symm)
      (chartAt F x).target := by
  have he : EqOn (chartAt F x.val).symm
      ((Subtype.val : D → V) ∘ (chartAt F x).symm) (chartAt F x).target :=
    (chartAt F x.val).subtypeRestr_symm_eqOn (U := D) ⟨x⟩
  intro y hy
  rw [pullbackMetricCoefficients_eq_of_eventuallyEq m
    (he.eventuallyEq_of_mem ((chartAt F x).open_target.mem_nhds hy))]
  ext v w
  rw [pullbackMetricCoefficients_apply, pullbackMetricCoefficients_apply, Function.comp_def,
    mfderiv_subtypeVal_comp (I := II) (J := II) (chartAt F x).symm y]
  rfl

/-- All chart derivatives converge locally uniformly on the inherited open.
For each compact subset of a chart target, both kinds of linear rate
in the native limit hold there with the original constants. -/
theorem retained_smooth {T : ℝ} {g : ℝ → SmoothRiemannianMetric II V}
    {k : SmoothRiemannianMetric II V} (hl : nativeDiscPointLimit g k T)
    (D : TopologicalSpace.Opens V) :
    nativeDiscPointLimit (fun t => (g t).restrictOpen D) (k.restrictOpen D) T := by
  refine ⟨fun x v w => hl.1 x.val v w, ?_⟩
  intro x
  have hsub : (chartAt F x).target ⊆ (chartAt F x.val).target :=
    (chartAt F x.val).subtypeRestr_target_subset (s := D) ⟨x⟩
  have hd (m : SmoothRiemannianMetric II V) (n : ℕ) :
      EqOn (iteratedFDeriv ℝ n (pullbackMetricCoefficients m (chartAt F x.val).symm))
        (iteratedFDeriv ℝ n (pullbackMetricCoefficients (m.restrictOpen D) (chartAt F x).symm))
        (chartAt F x).target := by
    intro y hy
    have he := (retained_coefficients D x m).eventuallyEq_of_mem
      ((chartAt F x).open_target.mem_nhds hy)
    exact (he.iteratedFDeriv ℝ n).eq_of_nhds
  constructor
  · intro n
    obtain ⟨hc, hr⟩ := (hl.2 x.val).1 n
    refine ⟨((hc.mono hsub).congr (fun t => hd (g t) n)).congr_right (hd k n), ?_⟩
    intro S hS hs a ha
    obtain ⟨C, hC, hb⟩ := hr S hS (hs.trans hsub) a ha
    refine ⟨C, hC, ?_⟩
    intro t ht z hz
    simpa only [hd k n (hs hz), hd (g t) n (hs hz)] using hb t ht z hz
  intro S hS hs a ha
  obtain ⟨C, hC, hb⟩ := (hl.2 x.val).2 S hS (hs.trans hsub) a ha
  refine ⟨C, hC, ?_⟩
  intro t ht z hz
  simpa only [retained_coefficients D x k (hs hz), retained_coefficients D x (g t) (hs hz)]
    using hb t ht z hz

end MMPCheck

end

/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientAvrZero

/-!
# The escaping curvature scales of a noncompact ancient kappa solution

The infinite asymptotic scalar-curvature ratio of the pinned geometry
theorem supplies actual points going to infinity both in the original
metric and after measuring distance in their own curvature radii.
-/

noncomputable section

open Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff

namespace RicciFlow.AncientCurvatureScales

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData (I := I) D)

local instance : TopologicalSpace F.M := F.topology
local instance : ChartedSpace H F.M := F.charted
local instance : IsManifold I ∞ F.M := F.smooth
local instance : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)

/-- Produce actual centers with distances tending to infinity in both
the original units and the scalar-curvature units at the chosen centers. -/
theorem exists_escaping_curvature_scales {κ : ℝ}
    (hF : CanonicalNeighborhood.IsAncientKappaSolution (I := I) κ F)
    (hdim : Module.finrank ℝ E = 3) (hnoncompact : NoncompactSpace F.M)
    (t : ℝ) (ht : t ∈ D.carrier) (p : F.M) :
    let g := F.S.base.metric t
    let d := fun x : F.M => (riemannianEDistOf (I := I) g p x).toReal
    ∃ x : ℕ → F.M, Tendsto (fun i => d (x i)) atTop atTop ∧
      Tendsto (fun i => d (x i) * Real.sqrt (metricScalarAt (I := I) g (x i)))
        atTop atTop := by
  intro g d
  have hlim := (ancientKappaThree_ascr_eq_top_and_avr_eq_zero F hF hdim hnoncompact t ht p).1
  have hfar := (asymptoticScalarCurvatureRatio_eq_top_iff g p).mp hlim
  have hx (i : ℕ) : ∃ x : F.M, (i : ℝ) + 1 ≤ d x ∧
      ((i : ℝ) + 1) ^ 2 < metricScalarAt (I := I) g x * (d x) ^ 2 :=
    hfar (((i : ℝ) + 1) ^ 2) ((i : ℝ) + 1) (by positivity) (by positivity)
  choose x hxD hxR using hx
  refine ⟨x, tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop (R := ℝ)),
    tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))⟩
  · linarith [hxD i]
  · have hD : 0 < d (x i) := lt_of_lt_of_le (by positivity : 0 < (i : ℝ) + 1) (hxD i)
    have hR : 0 < metricScalarAt (I := I) g (x i) :=
      (mul_pos_iff_of_pos_right (sq_pos_of_pos hD)).mp (lt_trans (by positivity) (hxR i))
    have hsq := Real.sq_sqrt hR.le
    have hscaled : 0 ≤ d (x i) * Real.sqrt (metricScalarAt (I := I) g (x i)) :=
      mul_nonneg hD.le (Real.sqrt_nonneg _)
    have hsqScaled :
        (d (x i) * Real.sqrt (metricScalarAt (I := I) g (x i))) ^ 2 =
        metricScalarAt (I := I) g (x i) * d (x i) ^ 2 := by rw [mul_pow, hsq, mul_comm]
    have hlt := (hxR i).trans_eq hsqScaled.symm
    exact le_trans (by linarith : (i : ℝ) ≤ (i : ℝ) + 1)
      (le_of_lt ((sq_lt_sq₀ (by positivity : 0 ≤ (i : ℝ) + 1) hscaled).mp hlt))

end RicciFlow.AncientCurvatureScales

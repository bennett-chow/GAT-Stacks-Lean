/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.SurfaceSmooth
public import Smoothability.Topology.ComplexTangentRealification
public import Smoothability.Topology.ComplexBundleStructure
public import Smoothability.Topology.ComplexInvariantMetric
public import Smoothability.Topology.SmoothVectorBundleRestrictScalars
public import Smoothability.Topology.VectorBundleFiberTopology
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-! # A smooth metric on the original Kummer complex tangent bundle

The actual complex tangent fibres are restricted to real scalars. Their original topology,
total-space topology and bundle atlas are retained. Averaging produces a smooth metric invariant
under the original complex structure. Orthonormal frame reduction and spin structure are separate
obligations.
-/

public section
noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace Smoothability.Kummer

local notation "IC" => 𝓘(ℂ, ℂ × ℂ)
local notation "IR" => 𝓘(ℝ, ℂ × ℂ)

instance surfaceComplexChartsRealIsManifold : IsManifold IR ∞ Surface :=
  surface_complex_isManifold.restrictScalars ℝ

instance surfaceComplexTangentRealVectorBundle :
    VectorBundle ℝ (ℂ × ℂ) (TangentSpace IC (M := Surface)) :=
  vectorBundle_restrictScalars ℝ ℂ (ℂ × ℂ) (TangentSpace IC (M := Surface))

instance surfaceComplexTangentRealContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (ℂ × ℂ) (TangentSpace IC (M := Surface)) IR :=
  contMDiffVectorBundle_restrictScalars ℝ ℂ (ℂ × ℂ) (TangentSpace IC (M := Surface))

local instance : ∀ x : Surface, ContinuousConstSMul ℝ (TangentSpace IC x) := by
  intro x
  let := vectorBundle_fiber_continuousSMul ℝ (ℂ × ℂ) (TangentSpace IC (M := Surface)) x
  infer_instance

/-- A genuine smooth positive metric on the original complex tangent bundle with real scalars. -/
@[expose] def surfaceTangentRiemannianMetric :
    ContMDiffRiemannianMetric IR ∞ (ℂ × ℂ) (TangentSpace IC (M := Surface)) :=
  Classical.choice TauCeti.nonempty_contMDiffRiemannianMetric

/-- The chosen metric is strictly positive on every nonzero original tangent vector. -/
theorem surfaceTangentRiemannianMetric_pos (x : Surface) (v : TangentSpace IC x) (hv : v ≠ 0) :
    0 < surfaceTangentRiemannianMetric.inner x v v :=
  surfaceTangentRiemannianMetric.pos x v hv

/-- The metric varies smoothly in the original scalar-restricted bundle atlas. -/
theorem surfaceTangentRiemannianMetric_contMDiff :
    ContMDiff IR ((IR).prod 𝓘(ℝ, (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ)) ∞
      (fun x : Surface => TotalSpace.mk' ((ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ)
        x (surfaceTangentRiemannianMetric.inner x)) :=
  surfaceTangentRiemannianMetric.contMDiff

local instance : ∀ x : Surface, ContinuousSMul ℝ (TangentSpace IC x) :=
  vectorBundle_fiber_continuousSMul ℝ (ℂ × ℂ) (TangentSpace IC (M := Surface))

local instance : ∀ x : Surface, IsTopologicalAddGroup (TangentSpace IC x) :=
  vectorBundle_fiber_isTopologicalAddGroup ℂ (ℂ × ℂ) (TangentSpace IC (M := Surface))

/-- A smooth positive real metric compatible with the original Kummer complex structure. -/
@[expose] def surfaceTangentComplexInvariantMetric :
    ContMDiffRiemannianMetric IR ∞ (ℂ × ℂ) (TangentSpace IC (M := Surface)) :=
  smoothMetricAverage surfaceTangentRiemannianMetric
    (complexBundleI (F := ℂ × ℂ) (E := TangentSpace IC (M := Surface)))
    (contMDiff_complexBundleI (IB := IR))

/-- The metric is invariant under multiplication by the original complex unit. -/
theorem surfaceTangentComplexInvariantMetric_invariant
    (x : Surface) (v w : TangentSpace IC x) :
    surfaceTangentComplexInvariantMetric.inner x (Complex.I • v) (Complex.I • w) =
      surfaceTangentComplexInvariantMetric.inner x v w := by
  have h := smoothMetricAverage_invariant surfaceTangentRiemannianMetric
    (complexBundleI (F := ℂ × ℂ) (E := TangentSpace IC (M := Surface)))
    (contMDiff_complexBundleI (IB := IR)) complexBundleI_sq x v w
  simpa only [surfaceTangentComplexInvariantMetric, complexBundleI_apply] using h

/-- Strict positivity is preserved on every nonzero vector of the original tangent fibre. -/
theorem surfaceTangentComplexInvariantMetric_pos
    (x : Surface) (v : TangentSpace IC x) (hv : v ≠ 0) :
    0 < surfaceTangentComplexInvariantMetric.inner x v v :=
  surfaceTangentComplexInvariantMetric.pos x v hv

/-- Smoothness is in the original scalar-restricted tangent-bundle atlas. -/
theorem surfaceTangentComplexInvariantMetric_contMDiff :
    ContMDiff IR ((IR).prod 𝓘(ℝ, (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ)) ∞
      (fun x : Surface => TotalSpace.mk' ((ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ)
        x (surfaceTangentComplexInvariantMetric.inner x)) :=
  surfaceTangentComplexInvariantMetric.contMDiff

end Smoothability.Kummer

/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.FourManifoldProductDecomposition
public import Smoothability.Topology.ModTwoEndpointBases
public import Smoothability.Topology.DiagonalSlantNormalization

/-! # An actual endpoint-normalized expansion of the original mod-two diagonal class -/

public section

open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff
noncomputable section
namespace Smoothability
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The original diagonal class has its normalized (0,4) term and actual slant coefficients.
Identifying the middle coefficients as cup-dual and normalizing the last term remain separate. -/
theorem modTwoDiagonalClass_decomposition (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) (x : X)
    (b : Module.Basis ι (ZMod 2) (singularModuleCohomology (ZMod 2) 2 X)) :
    (hE ▸ modTwoDiagonalClass I X) =
      singularModuleCross (ZMod 2) 0 4 4 rfl (singularModuleOne (ZMod 2) X)
        (modTwoTopClass X u hu) +
      (∑ i, singularModuleCross (ZMod 2) 2 2 4 rfl (b i)
        (singularModuleLeftSlant (ZMod 2) 2 2 4 rfl
          (singularHomologyDualBasis (ZMod 2) 2 b i) (hE ▸ modTwoDiagonalClass I X))) +
      singularModuleCross (ZMod 2) 4 0 4 rfl (modTwoTopClass X u hu)
        (singularModuleLeftSlant (ZMod 2) 4 0 4 rfl
          (integralHomologyModTwoMap X 4 u) (hE ▸ modTwoDiagonalClass I X)) := by
  have he := singularModuleCohomology_prod_four_decomposition (ZMod 2)
    (singularModuleZeroBasis (ZMod 2) x) b (modTwoTopBasis X u hu)
      (hE ▸ modTwoDiagonalClass I X)
  have hz : singularModuleLeftSlant (ZMod 2) 0 4 4 rfl
      (singularHomologyZeroPoint (ZMod 2) (TopCat.of X) x 1) (hE ▸ modTwoDiagonalClass I X) =
      modTwoTopClass X u hu :=
    (singularModuleLeftSlant_point (ZMod 2) 4 x (hE ▸ modTwoDiagonalClass I X)).trans
      (modTwoDiagonalClass_point_eq_topClass X I hE u hu x)
  simpa only [singularModuleProductComponent, Fintype.sum_unique,
    singularModuleZeroBasis_apply, singularHomologyDualBasis_zero_eq_point,
    hz,
    modTwoTopBasis_apply, singularHomologyDualBasis_top_eq_fundamental] using he

end Smoothability

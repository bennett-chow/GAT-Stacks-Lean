/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Connection.Connector
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

import HarmonicMaps.Geometry.VectorBundle.FixedFiber

/-!
# Covariant differentiation of a family with a varying parameter

A joint family has values in the fiber over its FIRST
variable. Differentiating after substituting a map in its second variable is
the sum of the covariant derivative with that parameter frozen and the ordinary
fixed-fiber derivative applied to the parameter differential. Only pointwise
manifold differentiability is assumed. No metric, manifold completeness,
connectedness, positive dimension or logarithm selection is involved.

Natural home: the lower connection/connector layer. The public statement uses
the actual supplied family and parameter map, without an auxiliary derivative
field or supplied chain-rule conclusion. The private fixed-base calculation
avoids importing orthonormal frames and weakens its upstream C1 hypothesis to
manifold differentiability of the total-space map at the point.

## Attribution for the adapted private fixed-base calculation

Copyright 2026 The DifferentialGeometry contributors.
Adapted from `connector_mfderiv_const_base` in
`DifferentialGeometry/Geometry/Connection/OrthonormalFrame.lean`, lines 190-214,
https://github.com/qinz1yang/differential-geometry.git,
revision `10ddf1ae376ca4679fbeca5631e37de9f1a32342`.
Source SHA256: `641ab30de3c8fd774469f6108a04052600cccd76fd3327069091bc1e36ab6307`.
That adapted material remains under the Apache License, Version 2.0, and is
not relicensed by the project header. The original license and notice are
preserved at `.lake/packages/DifferentialGeometry/LICENSE` and `NOTICE`.

Licensed under the Apache License, Version 2.0 (the "License"); you may not use
the adapted material except in compliance with the License. You may obtain a
copy of the License at https://www.apache.org/licenses/LICENSE-2.0 . Unless
required by applicable law or agreed to in writing, software distributed under
the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
CONDITIONS OF ANY KIND, either express or implied. See the License for the
specific language governing permissions and limitations under the License.
-/

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

private theorem connector_mfderiv_const_base_of_mdifferentiable
    (cov : CovariantDerivative I F V) {x : M} {Z : N → V x} {y : N}
    (hZ : MDifferentiableAt J (I.prod 𝓘(ℝ, F))
      (fun z => (⟨x, Z z⟩ : TotalSpace F V)) y) (Y : TangentSpace J y) :
    cov.connector (⟨x, Z y⟩ : TotalSpace F V)
      (mfderiv J (I.prod 𝓘(ℝ, F))
        (fun z => (⟨x, Z z⟩ : TotalSpace F V)) y Y) =
      mvfderiv J Z y Y := by
  let e := trivializationAt F V x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  have hfixed : MDifferentiableAt J 𝓘(ℝ, V x) Z y :=
    (Bundle.mdifferentiableAt_totalSpace_mk_iff (I := I) (J := J)
      (F := F) (V := V)).mp hZ
  rw [cov.connector_mfderiv_eq e he hZ, mfderiv_const,
    zero_apply, map_zero, zero_apply, add_zero]
  have hd := congrArg (fun L => L Y)
    ((mdifferentiableAt_const (c := e.continuousLinearMapAt ℝ x)).mvfderiv_clm_apply
      hfixed)
  simp only [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero,
    ContinuousLinearMap.comp_apply] at hd
  rw [hd, e.symmL_continuousLinearMapAt he]

/-- The covariant chain rule for a fiber-valued family with a varying parameter.
The first term freezes the parameter at `P x`; the second differentiates in
the single fixed fiber `V x`. Joint differentiability supplies both slice
derivatives and the composite section derivative. -/
theorem apply_comp_family (cov : CovariantDerivative I F V)
    (L : (x : M) → N → V x) {P : M → N} {x : M}
    (hL : MDifferentiableAt (I.prod J) (I.prod 𝓘(ℝ, F))
      (fun z : M × N => (⟨z.1, L z.1 z.2⟩ : TotalSpace F V)) (x, P x))
    (hP : MDifferentiableAt I J P x) (X : TangentSpace I x) :
    cov (fun q => L q (P q)) x X =
      cov (fun q => L q (P x)) x X +
        mvfderiv J (L x) (P x) (mfderiv I J P x X) := by
  have hdiag : MDifferentiableAt I (I.prod J) (fun q => (q, P q)) x :=
    mdifferentiableAt_id.prodMk hP
  have hsection : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun q => (⟨q, L q (P q)⟩ : TotalSpace F V)) x := hL.comp x hdiag
  have hfrozen : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun q => (⟨q, L q (P x)⟩ : TotalSpace F V)) x :=
    hL.comp x (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hfixed : MDifferentiableAt J (I.prod 𝓘(ℝ, F))
      (fun y => (⟨x, L x y⟩ : TotalSpace F V)) (P x) :=
    hL.comp (P x) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  let W : TangentSpace (I.prod J) (x, P x) :=
    (show E from X, show EN from mfderiv I J P x X)
  have hpair : mfderiv I (I.prod J) (fun q => (q, P q)) x X = W := by
    have hprod := mfderiv_prodMk (I := I) (I' := I) (I'' := J)
      (f := fun q : M => q) (g := P) (x := x) mdifferentiableAt_id hP
    rw [hprod]
    change (mfderiv I I (fun q : M => q) x X, mfderiv I J P x X) =
      (X, mfderiv I J P x X)
    exact Prod.ext (congrArg (fun D => D X) (mfderiv_id (I := I) (x := x))) rfl
  have hchain :
      mfderiv I (I.prod 𝓘(ℝ, F))
          (fun q => (⟨q, L q (P q)⟩ : TotalSpace F V)) x X =
        mfderiv (I.prod J) (I.prod 𝓘(ℝ, F))
          (fun z : M × N => (⟨z.1, L z.1 z.2⟩ : TotalSpace F V))
          (x, P x) W := by
    exact (mfderiv_comp_apply x hL hdiag X).trans
      (congrArg (fun Y : TangentSpace (I.prod J) (x, P x) =>
        mfderiv (I.prod J) (I.prod 𝓘(ℝ, F))
          (fun z : M × N => (⟨z.1, L z.1 z.2⟩ : TotalSpace F V))
          (x, P x) Y) hpair)
  have hsplit :
      mfderiv (I.prod J) (I.prod 𝓘(ℝ, F))
          (fun z : M × N => (⟨z.1, L z.1 z.2⟩ : TotalSpace F V))
          (x, P x) W =
        mfderiv I (I.prod 𝓘(ℝ, F))
            (fun q => (⟨q, L q (P x)⟩ : TotalSpace F V)) x X +
          mfderiv J (I.prod 𝓘(ℝ, F))
            (fun y => (⟨x, L x y⟩ : TotalSpace F V)) (P x)
            (mfderiv I J P x X) :=
    mfderiv_prod_eq_add_apply (v := W) hL
  have hcov := congrArg
    (fun Y : TangentSpace (I.prod 𝓘(ℝ, F)) (⟨x, L x (P x)⟩ : TotalSpace F V) =>
      cov.connector (⟨x, L x (P x)⟩ : TotalSpace F V) Y)
    (hchain.trans hsplit)
  simpa only [map_add, cov.connector_mfderiv_section hsection X,
    cov.connector_mfderiv_section hfrozen X,
    cov.connector_mfderiv_const_base_of_mdifferentiable hfixed] using hcov

end CovariantDerivative
end

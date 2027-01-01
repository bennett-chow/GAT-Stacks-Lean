/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ComplexTwoForm
public import Smoothability.Topology.VectorBundleRestrictScalars
public import TauCeti.Topology.VectorBundle.EulerClass

/-! # The actual canonical cotangent line and its Euler map

The fibres are the alternating complex two-covectors of the actual complex tangent bundle.
Scalar restriction retains the original total-space topology. A nowhere-zero holomorphic
volume form kills the actual Euler map by the proved homotopy of sections in that bundle.
-/

public section
noncomputable section

open Bundle CategoryTheory
open scoped Manifold ContDiff

namespace Smoothability

local instance canonicalEulerLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.instLinear

/-- Model fibre for the canonical cotangent line on a complex surface. -/
abbrev CanonicalLineModel := (ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ

variable (M : Type) [TopologicalSpace M] [ChartedSpace (ℂ × ℂ) M]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) 1 M]

/-- The actual alternating square of the complex cotangent bundle. -/
abbrev CanonicalLine (x : M) := TangentSpace 𝓘(ℂ, ℂ × ℂ) x [⋀^Fin 2]→L[ℂ] ℂ

/-- The underlying real vector bundle uses the original alternating-bundle topology. -/
instance canonicalLine_realVectorBundle : VectorBundle ℝ CanonicalLineModel (CanonicalLine M) :=
  vectorBundle_restrictScalars ℝ ℂ CanonicalLineModel (CanonicalLine M)

/-- Any nowhere-zero holomorphic volume form makes the actual canonical Euler map zero.
This assertion is about the original Thom pair and zero-section pullback. -/
theorem canonicalLine_eulerMap_eq_zero (η : ComplexTwoForm M)
    (hη : η.IsHolomorphic) (hη0 : ∀ x, η x ≠ 0) (n : ℕ) :
    TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
      CanonicalLineModel (CanonicalLine M) n = 0 :=
  TauCeti.eulerClass_eq_zero_of_forall_ne_zero CanonicalLineModel (CanonicalLine M)
    hη.continuous hη0 n

end Smoothability

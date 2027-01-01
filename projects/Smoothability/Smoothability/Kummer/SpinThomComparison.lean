/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Kummer.SpinThomLocalComparison
public import Smoothability.Kummer.SpinThomNormalization
public import Smoothability.Topology.RelativeFiniteCoverComparison
/-! # Global original relative comparison for Kummer Spin-frame evaluation. -/
public section
noncomputable section
open Bundle CategoryTheory Set TauCeti
open scoped Manifold
namespace Smoothability.Kummer
local notation "IC" => 𝓘(ℂ, ℂ × ℂ)
local notation "IR" => 𝓘(ℝ, ℂ × ℂ)
local notation "TM" => TangentBundle IR Surface
local notation "T" => thomPair (ℂ × ℂ) (TangentSpace IR : Surface → Type)

/-- The genuine Spin-frame map is an original relative homology isomorphism through degree six. -/
theorem isIso_surfaceSpinThomMap_homology (k : Type) [CommRing k] [IsSemisimpleRing k]
    (n : ℕ) (hn : n ≤ 6) :
    IsIso (TopPair.singularHomologyMap surfaceSpinThomMap (ModuleCat.of k k) n) := by
  let p : TopCat.of TM ⟶ TopCat.of Surface := TopCat.ofHom
    ⟨π (ℂ × ℂ) (TangentSpace IR : Surface → Type),
      FiberBundle.continuous_proj (ℂ × ℂ) (TangentSpace IR)⟩
  let U : Surface → Set Surface := fun a =>
    (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet
  have ho (a) : IsOpen (U a) := (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).open_baseSet
  have hc : ⋃ a, U a = univ := Set.eq_univ_of_forall (fun x =>
    Set.mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt (ℂ × ℂ) (TangentSpace IC) x⟩)
  apply isIso_relativeHomologyMap_of_compact_baseCover
    (ModuleCat.of k k) surfaceSpinFrameMap surfaceSpinFrameMap_mapsTo p U ho 6
    (hcover := hc) (n := n) (hn := hn)
  intro a V hV hVU q hq
  exact isIso_surfaceSpinFrameMap_local_homology a V hVU k q hq

/-- The same original map induces a field cohomology isomorphism through degree six. -/
theorem isIso_surfaceSpinThomMap_cohomology (K : Type) [Field K] (n : ℕ) (hn : n ≤ 6) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) surfaceSpinThomMap n) := by
  have := isIso_surfaceSpinThomMap_homology K n hn
  exact isIso_relativeCohomologyMap_of_homology_iso K surfaceSpinThomMap n

/-- Passing to the genuine trivial-bundle total space preserves that comparison. -/
theorem isIso_surfaceSpinTrivialThomMap_cohomology (K : Type) [Field K]
    (n : ℕ) (hn : n ≤ 6) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) surfaceSpinTrivialThomMap n) := by
  let R := ModuleCat.of K K
  let C := TopPair.singularCohomologyFunctor R K R n
  have := isIso_surfaceSpinThomMap_cohomology K n hn
  have : IsIso (TopPair.singularCohomologyMap (R := R) (k := K) (M := R)
      surfaceSpinTrivialThomProductIso.hom n) :=
    (C.mapIso surfaceSpinTrivialThomProductIso.op).isIso_hom
  rw [surfaceSpinTrivialThomMap, TopPair.singularCohomologyMap_comp]
  infer_instance

/-- The original tangent Thom square of the actual Kummer surface vanishes. -/
theorem surface_tangent_thom_square_zero :
    relativeSqTwoFour T (modTwoTangentThomClassFour IR Surface (by simp)) = 0 := by
  let R := ModuleCat.of (ZMod 2) (ZMod 2)
  have := isIso_surfaceSpinTrivialThomMap_cohomology (ZMod 2) 6 le_rfl
  apply (asIso (TopPair.singularCohomologyMap (R := R) (k := ZMod 2) (M := R)
    surfaceSpinTrivialThomMap 6)).toLinearEquiv.injective
  change TopPair.singularCohomologyMap surfaceSpinTrivialThomMap 6
      (relativeSqTwoFour T (modTwoTangentThomClassFour IR Surface (by simp))) =
    TopPair.singularCohomologyMap surfaceSpinTrivialThomMap 6 0
  rw [map_zero]
  exact surfaceSpinTrivialThomMap_tangent_square_zero
end Smoothability.Kummer

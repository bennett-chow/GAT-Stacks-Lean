/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.WeakDevelopment
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic

/-! # Continuous weak MC coframes develop to actual C¹ local diffeomorphisms -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold Set Metric
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [T2Space G] [I.Boundaryless]
private local instance : CompleteSpace P := FiniteDimensional.complete ℝ P

omit [FiniteDimensional ℝ E] [T2Space G] in
/-- At regularity C¹, an invertible actual logarithmic differential gives an
actual C¹ local inverse. No smoothness beyond the given open domain is required. -/
theorem isLocalDiffeomorphAt_C1_of_leftTrivializedDifferential_equiv
    (f : P → G) {U : Set P} (hf : ContMDiffOn 𝓘(ℝ, P) I 1 f U) (hU : IsOpen U)
    {x : P} (hx : x ∈ U) (e : P ≃L[ℝ] E)
    (he : ∀ v : P, leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f x v = e v) :
    IsLocalDiffeomorphAt 𝓘(ℝ, P) I 1 f x := by
  let A : P ≃L[ℝ] E := e.trans
    (show E ≃L[ℝ] E from leftTranslateTangentEquiv (I := I) (f x))
  have hd : mfderiv 𝓘(ℝ, P) I f x = A.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    change P at v
    apply (maurerCartan (I := I) (f x)).injective
    change leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f x v =
      (leftTranslateTangentEquiv (I := I) (f x)).symm
        (leftTranslateTangentEquiv (I := I) (f x) (e v))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact he v
  have hmd := (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hinv : (mfderiv 𝓘(ℝ, P) I f x).IsInvertible := ⟨A, hd.symm⟩
  have hcoord : (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, P) I x f)
      (extChartAt 𝓘(ℝ, P) x x)).IsInvertible := by
    rwa [hmd.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ] at hinv
  obtain ⟨Φ, hxΦ, _, heq⟩ :=
    DifferentialGeometry.Coordinates.exists_partialDiffeomorph_of_contMDiffOn
      (n := 1) le_rfl (by simp) hU hx hf hcoord
  exact ⟨Φ, hxΦ, heq⟩

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace P] [BorelSpace P] {μ : MeasureTheory.Measure P} [μ.IsAddHaarMeasure]

/-- A continuous coframe satisfying the actual weak MC equation has a normalized
local C¹ developing map with its actual logarithmic differential, and an actual
C¹ local inverse at every point of the produced neighborhood. -/
theorem exists_C1_local_development_of_weak_coframe
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) (hc : c 0 = 1)
    {omega : P → P →L[ℝ] E} {U : Set P} (hU : IsOpen U) (hzero : (0 : P) ∈ U)
    (homega : ContinuousOn omega U)
    (hweak : HasWeakMaurerCartanEquationOn (I := I) (G := G) omega U μ)
    (hcoframe : ∀ x ∈ U, Function.Bijective (omega x)) :
    ∃ r > 0, ball (0 : P) r ⊆ U ∧ ∃ f : P → G,
      ContMDiffOn 𝓘(ℝ, P) I 1 f (ball (0 : P) r) ∧ f 0 = 1 ∧
      ∀ x ∈ ball (0 : P) r,
        (show P →L[ℝ] E from leftTrivializedDifferential
          (I := I) (J := 𝓘(ℝ, P)) f x) = omega x ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, P) I 1 f x := by
  obtain ⟨r, hr, hrU, f, hf, hfzero, hdf⟩ :=
    exists_C1_local_development_of_weak c hc hU hzero homega hweak
  refine ⟨r, hr, hrU, f, hf, hfzero, fun x hx => ⟨hdf x hx, ?_⟩⟩
  let e : P ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (omega x).toLinearMap (hcoframe x (hrU hx))).toContinuousLinearEquiv
  apply isLocalDiffeomorphAt_C1_of_leftTrivializedDifferential_equiv f hf isOpen_ball hx e
  intro v
  exact congrArg (fun A : P →L[ℝ] E => A v) (hdf x hx)

end LieGroup

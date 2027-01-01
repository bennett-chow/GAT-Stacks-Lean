/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticUniformOrbits
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticIsometryEquivariance
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Spatial translation and its action on the physical heat generator -/
open Set Bamler MetricFlow
open scoped Topology ENNReal BoundedContinuousFunction
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u v
variable {X : Type u} [TopologicalSpace X] {sm : (X → ℝ) → Prop}
  {Δ D : (X → ℝ) → X → ℝ}

/-- Smooth one-parameter spatial symmetries with infinitesimal operator D.
The principal spatial operator Δ commutes with each translation. -/
structure HeatTranslation (sm : (X → ℝ) → Prop) (Δ D : (X → ℝ) → X → ℝ) where
  map : ℝ → X ≃ₜ X
  continuous : Continuous (fun z : ℝ × X => map z.1 z.2)
  zero : ∀ x, map 0 x = x
  add : ∀ a b x, map a (map b x) = map (a + b) x
  inv : ∀ a, (map a).symm = map (-a)
  smooth : ∀ a φ, sm φ → sm (φ ∘ map a)
  direction : ∀ φ, sm φ → ∀ r x, HasDerivAt (fun a => φ (map a x)) (D φ (map r x)) r
  direction_smooth : ∀ φ, sm φ → sm (D φ)
  direction_compact : ∀ φ, sm φ → HasCompactSupport φ → HasCompactSupport (D φ)
  principal : ∀ a φ, sm φ → ∀ x, Δ (φ ∘ map a) x = Δ φ (map a x)

namespace HeatTranslation
variable (A : HeatTranslation sm Δ D)

/-- The drift term commutes with translations by the group law. -/
theorem direction_comp (a : ℝ) {φ : X → ℝ} (hφ : sm φ) (x : X) :
    D (φ ∘ A.map a) x = D φ (A.map a x) := by
  have h₁ := A.direction (φ ∘ A.map a) (A.smooth a φ hφ) 0 x
  rw [A.zero] at h₁
  have h₂ := (A.direction φ hφ a x).comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_add a)
    (by simp)
  apply h₁.unique
  simpa only [Function.comp_def, A.add, id_eq, mul_one] using h₂

/-- Commutation on the actual original drifted heat probabilities. -/
theorem kernel_comp {J : Set ℝ} {F : MetricFlow.{v} J} (e : SliceCoordinates X F)
    {d : J → X → X → ℝ≥0∞}
    (he : IsGeometricPresentation e d sm (fun _ φ x => Δ φ x + D φ x))
    (a : ℝ) (s t : J) (hst : s < t) (hJ : Icc (s : ℝ) t ⊆ J)
    {φ : X → ℝ} (hφ : sm φ) (hK : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x)
    {r : ℝ} (hr : r ∈ Icc (s : ℝ) t) (x : X) :
    kernelEvolutionIn e s (φ ∘ A.map a) r x = kernelEvolutionIn e s φ r (A.map a x) := by
  have Hop (b : ℝ) (u : X → ℝ) (hu : sm u) (y : X) :
      Δ (u ∘ A.map b) y + D (u ∘ A.map b) y = Δ u (A.map b y) + D u (A.map b y) :=
    congrArg₂ (· + ·) (A.principal b u hu y) (A.direction_comp b hu y)
  apply he.kernelEvolution_comp_symmetry (A.map a) (A.smooth a)
    (by rw [A.inv]; exact A.smooth _) (fun _ => Hop a)
    (by rw [A.inv]; exact fun _ => Hop _) s t hst hJ hφ hK hn hr x

private def boundedTest {φ : X → ℝ} (hc : Continuous φ) (hK : HasCompactSupport φ) : X →ᵇ ℝ :=
  (⟨⟨φ, hc⟩, hK⟩ : CompactlySupportedContinuousMap X ℝ).toBoundedContinuousFunction

/-- The orbit of a smooth compact test is differentiable in the uniform norm,
so its derivative can be passed through any weakly continuous family of laws. -/
theorem exists_bounded_test_orbit (hc : ∀ φ, sm φ → Continuous φ) {φ : X → ℝ}
    (hφ : sm φ) (hK : HasCompactSupport φ) :
    ∃ b b' : ℝ → X →ᵇ ℝ, (∀ a x, b a x = φ (A.map a x)) ∧
      (∀ a x, b' a x = D φ (A.map a x)) ∧ ∀ a, HasDerivAt b (b' a) a := by
  let Ψ := fun a => (⟨A.map a, (A.map a).continuous⟩ : C(X, X))
  have hD := A.direction_smooth φ hφ
  have hK' := A.direction_compact φ hφ hK
  let b₀ := boundedTest (hc _ hφ) hK
  let b₁ := boundedTest (hc _ hD) hK'
  let b₂ := boundedTest (hc _ (A.direction_smooth _ hD)) (A.direction_compact _ hD hK')
  let b := fun a => b₀.compContinuous (Ψ a)
  let b' := fun a => b₁.compContinuous (Ψ a)
  refine ⟨b, b', fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  apply hasDerivAt_uniform_of_bounded_second b b' (fun r x => b₂ (A.map r x))
    (A.direction φ hφ) (A.direction _ hD) (norm_nonneg b₂)
  exact fun r x => b₂.norm_coe_le_norm (A.map r x)

end HeatTranslation
end
end BryantBlueprint.SphericalEnd

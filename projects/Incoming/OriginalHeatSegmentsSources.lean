/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatSegments
import OriginalHeatDistanceSources

/-! # The heat profile quotient on the original carriers -/
noncomputable section
open DifferentialGeometry Manifold Filter Set
open DifferentialGeometry.Geometry.Curvature
open scoped Topology BoundedContinuousFunction ENNReal Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
variable [T2Space M] [PreconnectedSpace M]
variable {X : Type*} [MetricSpace X] [CompactSpace X]
local notation "II" => 𝓘(ℝ, E)

/-- Construct the projection, limits and fitted curves together.
No separation of points or inverse Lipschitz bound is assumed. -/
def nativePhysicalQuotientContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (G : Set X) (j : G → M) : Prop :=
  Dense G → ∀ (a T B : ℝ) (W : TopologicalSpace.Opens M)
      (F : ℝ → (M →ᵇ ℝ) → X → ℝ) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    let e := fun s => riemannianEDistOf (S.family.metric s)
    let unit := fun s (f : M →ᵇ ℝ) => ∀ u v, edist (f u) (f v) ≤ e s u v
    let Y := fun s => {g : X → ℝ | ∃ f, unit s f ∧ F s f = g}
    nativeCommonHeatNets S G j T → a < T → 0 ≤ B → (∀ z, j z ∈ (W : Set M)) →
    (∀ s ∈ Ioo a T, ∀ u v, e s u v ≤ ENNReal.ofReal B) →
    (∀ z : G, ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 (j z),
      ∀ᶠ s in 𝓝[<] T, ∀ u ∈ V, e s (j z) u ≤ ENNReal.ofReal ε) →
    (∀ s ∈ Ioo a T, ∀ z : G, ∃ L : (M →ᵇ ℝ) →ₗ[ℝ] ℝ,
      L 1 = 1 ∧ (∀ f : M →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ L f) ∧ ∀ f, L f = F s f z) →
    (∀ z : G, ∀ b : M →ᵇ ℝ, HasCompactSupport b → tsupport (b : M → ℝ) ⊆ (W : Set M) →
      ContMDiff II 𝓘(ℝ) ∞ b → (∀ x, b x ∈ Icc (0 : ℝ) 1) → b (j z) = 1 →
      Tendsto (fun s => F s b z) (𝓝[<] T) (𝓝 1)) →
    (∀ s ∈ Ioo a T, ∀ f, unit s f → LipschitzWith 1 (F s f) ∧
      (∀ x : G, Tendsto (fun t => P s t f (j x)) (𝓝[<] T) (𝓝 (F s f x))) ∧
      ∀ t ∈ Ioo s T, ∀ u v, edist (P s t f u) (P s t f v) ≤ e t u v) →
    ∃ J : X → C(X, ℝ), let p := Set.rangeFactorization J
      Function.Surjective p ∧ LipschitzWith 1 p ∧ CompactSpace (Set.range J) ∧
      (∀ x y : Set.range J, ∃ γ : ℝ → Set.range J,
        LipschitzWith 1 γ ∧ γ 0 = x ∧ γ (dist x y) = y ∧
        ∀ s ∈ Icc (0 : ℝ) (dist x y), ∀ t ∈ Icc (0 : ℝ) (dist x y),
          dist (γ s) (γ t) = |s - t|) ∧
      (∀ x y, J x y = dist (p x) (p y)) ∧
      (∀ x y : G, Tendsto (fun t => e t (j x) (j y)) (𝓝[<] T) (𝓝 (edist (p x) (p y)))) ∧
      (∀ s ∈ Ioo a T, ∀ f, unit s f → ∀ x y,
        dist (F s f x) (F s f y) ≤ dist (p x) (p y)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, ∀ x, ∃ (z : G) (f : M →ᵇ ℝ), unit t f ∧
        (∀ u, f u = (e t (j z) u).toReal) ∧ ∀ y, |F t f y - dist (p x) (p y)| ≤ ε) ∧
      TendstoUniformly (fun t (p : X × X) => nativeHeatGap (Y t) p.1 p.2)
        (fun w => dist (p w.1) (p w.2)) (𝓝[<] T)

/-- The fitted curves live on the range, before any separation argument. -/
theorem native_physical_quotient {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (G : Set X) (j : G → M) :
    nativePhysicalQuotientContract S G j := by
  intro hG a T B W F P e unit Y hn ha hB hj hdiam hloc hL hb hprop
  obtain ⟨J, hJ, hval, hd, hall, hw, hu⟩ := native_physical_distance S G j hG a T B W F P
    ha hB hj hdiam hloc hL hb hprop
  let p := Set.rangeFactorization J
  have hp : Function.Surjective p := Set.rangeFactorization_surjective
  have hl : LipschitzWith 1 p := fun _ _ => hJ _ _
  obtain ⟨hc, hgeo⟩ := native_heat_segments S G j p hp hl T hn hd
  exact ⟨J, hp, hl, hc, hgeo, hval, hd, hall, hw, hu⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_physical_quotient))

end DifferentialGeometry.PDE.RicciFlow
end

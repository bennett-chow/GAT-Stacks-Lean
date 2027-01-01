/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the initial current and scalar tests.
-/
import GaugeCurrent

/-! # The initial trace in the affine background

In each local test the affine background tends to the initial form.
Integration by parts places both spatial derivatives on the test function.
-/

noncomputable section
open Bundle Manifold ComplexManifold Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology

namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
private local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := V)

/-- Test the potentials only against the coefficients of ddᶜ of a compactly
supported function. The two constant tangent directions are arbitrary. -/
def WeakPotentialTests (φ : ℝ → C^∞⟮II, V; ℝ⟯) (u : V → ℝ) : Prop :=
  ∀ (D : Set E) (ψ : E → V), IsOpen D → InjOn ψ D →
    (∀ z ∈ D, ContMDiffAt IC IC ∞ ψ z ∧ Function.Injective (mfderiv II II ψ z)) →
    ∀ (v w : E) (η : E → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ D →
    Tendsto (fun s => ∫ z, φ s (ψ z) * modelDdc η z v w ∂modelHaar)
      (𝓝[>] 0) (𝓝 (∫ z, u (ψ z) * modelDdc η z v w ∂modelHaar))

/-- For the given affine family, weak attainment of the initial current
is equivalent to the scalar tests. No convergence of additive constants is needed. -/
theorem weak_initial_iff_potential_tests {T : ℝ} (hT : 0 < T)
    {ωₜ : ℝ → DifferentialForm II V 2} {A B : DifferentialForm II V 2}
    {φ : ℝ → C^∞⟮II, V; ℝ⟯} {u : V → ℝ}
    (hωₜ : ∀ s ∈ Ioo 0 T, ωₜ s = (1 - s / T) • A + (s / T) • B +
      manifoldDdc J (φ s) (φ s).contMDiff) :
    WeakInitialForms ωₜ A u ↔ WeakPotentialTests φ u := by
  unfold WeakInitialForms WeakPotentialTests
  refine forall_congr' fun D => forall_congr' fun ψ => forall_congr' fun ho =>
    forall_congr' fun _ => forall_congr' fun hψ => forall_congr' fun v =>
    forall_congr' fun w => forall_congr' fun η => forall_congr' fun hη =>
    forall_congr' fun hk => forall_congr' fun hs => ?_
  let L := fun C : DifferentialForm II V 2 =>
    ∫ z, currentComponent C ψ v w z * η z ∂modelHaar
  let P := fun f : V → ℝ => ∫ z, f (ψ z) * modelDdc η z v w ∂modelHaar
  let b := fun s => (1 - s / T) * L A + (s / T) * L B
  have hb : Tendsto b (𝓝[>] 0) (𝓝 (L A)) := by
    have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hd := ht.div_const T
    have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).sub hd
    simpa only [b, zero_div, sub_zero, one_mul, zero_mul, add_zero] using
      (h₁.mul_const (L A)).add (hd.mul_const (L B))
  have he : (fun s => L (ωₜ s)) =ᶠ[𝓝[>] 0] (fun s => b s + P (φ s)) := by
    filter_upwards [Ioo_mem_nhdsGT hT] with s hs'
    let C := manifoldDdc J (φ s) (φ s).contMDiff
    have hA := gauge_form_integrable A D ψ ho hψ v w η hη hk hs
    have hB := gauge_form_integrable B D ψ ho hψ v w η hη hk hs
    have hC := gauge_form_integrable C D ψ ho hψ v w η hη hk hs
    have hp : P (φ s) = L C :=
      gauge_current_parts (φ s) D ψ ho (fun z hz => (hψ z hz).1) v w η hη hk hs
    have hsum (z : E) : currentComponent (ωₜ s) ψ v w z * η z =
        (1 - s / T) * (currentComponent A ψ v w z * η z) +
        (s / T) * (currentComponent B ψ v w z * η z) +
        currentComponent C ψ v w z * η z := by
      rw [hωₜ s hs']
      change ((1 - s / T) * currentComponent A ψ v w z +
        (s / T) * currentComponent B ψ v w z + currentComponent C ψ v w z) * η z = _
      rw [add_mul, add_mul, mul_assoc, mul_assoc]
    rw [hp]
    simp only [b, L, hsum]
    have hAB : Integrable (fun z => (1 - s / T) * (currentComponent A ψ v w z * η z) +
        (s / T) * (currentComponent B ψ v w z * η z)) modelHaar :=
      (hA.const_mul (1 - s / T)).add (hB.const_mul (s / T))
    rw [integral_add hAB hC,
      integral_add (hA.const_mul (1 - s / T)) (hB.const_mul (s / T)),
      integral_const_mul, integral_const_mul]
  change Tendsto (fun s => L (ωₜ s)) (𝓝[>] 0) (𝓝 (L A + P u)) ↔
    Tendsto (fun s => P (φ s)) (𝓝[>] 0) (𝓝 (P u))
  constructor
  · intro h
    simpa only [add_sub_cancel_left] using (h.congr' he).sub hb
  intro h
  exact (hb.add h).congr' he.symm

end MMPCheck
end

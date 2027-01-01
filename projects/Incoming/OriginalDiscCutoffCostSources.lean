/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCutoffCost
import OriginalDiscTripleMaximumSources

/-! # A first metric derivative estimate uniform in the last clock -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry FCapacityCanonicalApproximation

/-- The cutoff first derivative bound is independent of the
last regular clock. Its left side uses the physical pullback. -/
def nativeDiscFirstEstimateContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → (∀ t ∈ D.regular, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
  ∀ x : M,
    let c := chartAt E x
    let H := fun r => pullbackMetricCoefficients (S.family.metric r) c.symm
    ∀ (V : Set E) (ψ : E → ℝ) (R L : ℝ), IsCompact V → V ⊆ c.target →
      (∀ z ∈ V, ContDiffAt ℝ ∞ ψ z) → (∀ z ∈ V, ψ z ≠ 0 → V ∈ 𝓝 z) →
      1 ≤ R → 0 ≤ L → ∃ C : ℝ, 0 ≤ C ∧
      ∀ s t : ℝ, s ≤ t → t - s ≤ L → Icc s t ⊆ D.regular →
        (∀ r ∈ Icc s t, ∀ z ∈ V, ∀ a : E,
          ‖a‖ ^ 2 ≤ R * H r z a a ∧ H r z a a ≤ R * ‖a‖ ^ 2) →
        ∀ z ∈ V, ∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
          |(t - s) * ψ z * fderiv ℝ (fun p => H t p a d) z v| ≤ C

open private metric_derivative from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerConnection
open private direction_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeUniformContact
open private cutoff_component_bound from OriginalUniformContactSources

omit [SigmaCompactSpace M] in
/-- Metric compatibility expresses each first derivative as
two lowered components in the same chart and metric. -/
theorem native_disc_first_estimate {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscFirstEstimateContract S := by
  intro hS hg x c H V ψ R L hc hu hψ hi hr hL
  let b := Tensor.Coordinates.chartModelBasis E
  obtain ⟨K, hk, hcost⟩ := native_disc_cutoff_cost b V ψ R L hc hψ hr hL
  let B := Real.sqrt (nativeTraceCeiling K * (R * R * R))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨B + B, add_nonneg hB hB, ?_⟩
  intro s t hst hl hI hell z hz a d v ha hd hv
  obtain ⟨G, he, heq, _, hpos⟩ := native_disc_physical_rates S hS hg x
  let ρ := fun r p => (r - s) * ψ p
  have hρ : ContinuousOn (Function.uncurry ρ) (Icc s t ×ˢ V) := by
    have hψ' : ContinuousOn ψ V := fun p hp => (hψ p hp).continuousAt.continuousWithinAt
    exact (continuousOn_fst.sub continuousOn_const).mul
      (hψ'.comp continuousOn_snd (fun _ h => h.2))
  have horder (r) (hr' : r ∈ Icc s t) (p) (hp : p ∈ V) (u : E) :
      ‖u‖ ^ 2 ≤ R * G r p u u ∧ G r p u u ≤ R * ‖u‖ ^ 2 := by
    rw [heq _ (hI hr') p (hu hp)]
    exact hell r hr' p hp u
  have ht : t ∈ Icc s t := right_mem_Icc.mpr hst
  have htr := native_disc_triple_bound S hS hg x G he s t R K V ρ hI hc hu hk hρ
    (fun y _ => by simp [ρ])
    (fun _ _ y hy hn => hi y hy (fun he' => hn (by simp [ρ, he'])))
    (fun r h p hp => direction_bound R hr (G r p) (horder r h p hp))
    (fun r h p hp => hcost s r h.1 ((sub_le_sub_right h.2 s).trans hl) p hp
      (G r p) (horder r h p hp)) t ht z hz
  have hgt := (hpos t (hI ht)).1
  have hz' := hu hz
  have hlen (u : E) (h : ‖u‖ ≤ 1) : 0 ≤ G t z u u ∧ G t z u u ≤ R := by
    constructor
    · by_cases h₀ : u = 0
      · simp [h₀]
      exact ((hgt.2 z hz').2 u h₀).le
    · have h₁ := pow_le_pow_left₀ (norm_nonneg u) h 2
      rw [one_pow] at h₁
      exact (horder t ht z hz u).2.trans (mul_le_of_le_one_right (zero_le_one.trans hr) h₁)
  have hm := (native_kahler_connection E c.target (G t) hgt z hz').2.2.2.2.1
  have hsym : ∀ u w, G t z u w = G t z w u := hgt.1.2.2.1 z hz'
  have hel : (fun p => H t p a d) =ᶠ[𝓝 z] fun p => G t p a d := by
    filter_upwards [c.open_target.mem_nhds hz'] with p hp
    rw [heq _ (hI ht) p hp]
  rw [hel.fderiv_eq, metric_derivative (G t) z ((hgt.2 z hz').1.differentiableAt (by simp)),
    hm, hsym a (nativeKahlerGamma (G t) z v d), mul_add]
  exact (abs_add_le _ _).trans (add_le_add
    (cutoff_component_bound K R _ _ _ _ hk hr (hlen d hd) (hlen a ha) (hlen v hv) (htr d a v))
    (cutoff_component_bound K R _ _ _ _ hk hr (hlen a ha) (hlen d hd) (hlen v hv) (htr a d v)))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_first_estimate))

end DifferentialGeometry.PDE.RicciFlow
end

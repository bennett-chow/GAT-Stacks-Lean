/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscParabolicContact
import OriginalDiscJointChartSources

/-! # Absorption at contact for the actual Kähler solution -/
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

/-- Use only cutoff, trace and direction bounds at contact.
No forcing value or derivative is bounded in this estimate. -/
def nativeDiscFlowContactContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → (∀ t ∈ D.regular, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
  ∀ x : M,
    let c := chartAt E x
    let α := fun r =>
      DifferentialForm.chartPullback c (canonicalFundamentalForm (S.family.metric r))
    let b := Tensor.Coordinates.chartModelBasis E
    ∀ G : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ, (∀ r p a d, G r p a d = α r p ![a, Complex.I • d]) →
    ∀ t ∈ D.regular, ∀ z ∈ c.target, ∀ e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      Matrix.of (fun i j => G t z (e i) (e j)) = 1 →
      let T := fun r p => ∑ i, G r p (b i) (b i)
      let P := nativeParallelField (G t) z
      let N := fun (r : ℝ) (a p : E) => G r p (P a p) (P a p)
      ∀ a d v : E, G t z a a = 1 → G t z d d = 1 → G t z v v = 1 →
      ∀ (ρ : ℝ → E → ℝ) (s K m k : ℝ),
        let A := nativeTraceWeight K
        let Q := fun r => N r a * N r d * N r v
        let B := fun r => nativeConnectionComponent (G r) (P a) (P d) (P v)
        let F := fun r p => (ρ r p * B r p) ^ 2 + (A * T r p - m) * Q r p
        s < t → 1 ≤ K → ContDiffAt ℝ ∞ (ρ t) z → HasDerivAt (fun r => ρ r z) k t →
        |ρ t z| ≤ K → |k + nativeMetricTrace e z (ρ t)| ≤ K →
        (∑ i, (fderiv ℝ (ρ t) z (e i)) ^ 2) ≤ K → T t z ≤ K → (∑ i, (b.repr v i) ^ 2) ≤ K →
        m = (ρ t z * B t z) ^ 2 + A * T t z →
        IsLocalMax (F t) z → IsMaxOn (fun r => F r z) (Icc s t) t → m ≤ nativeTraceCeiling K

open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass
open private clock_metric_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockSolution

omit [SigmaCompactSpace M] in
/-- Identify each stationary witness by its entries before
using its coercivity with the time rates of the physical family. -/
theorem native_disc_flow_contact {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscFlowContactContract S := by
  intro hS hg x c α b G he t ht z hz e ho T P N a d v ha hd hv ρ s K m k A Q B F
    hst hK hρ dρ hr hc hj htrace hw hm hx hu
  obtain ⟨G', he', _, _, h⟩ := native_disc_physical_rates S hS hg x
  have heq : G' = G := by
    ext r p l j
    exact (he' r p l j).trans (he r p l j).symm
  subst G'
  obtain ⟨hT, rates⟩ := (h t ht).2 z hz e ho
  obtain ⟨hq, hq', dQ, dB⟩ := rates a d v ha hd hv
  let Ω := canonicalFundamentalForm (S.family.metric t)
  have h₁ : IsReal11 Ω := (hermitian_reference _ (hg t ht).1).1
  have h₂ : ∀ y, PosAt Ω y := by
    have hp := clock_metric_pair _ (hg t ht)
    intro y u hne
    unfold Ω
    rw [← hp]
    exact (S.family.metric t).pos y u hne
  have heo : Matrix.of (fun i j => α t z ![e i, Complex.I • e j]) = 1 := by
    simpa only [he] using ho
  obtain ⟨G₁, hG₁, _, h₃⟩ := native_chart_coercivity Ω h₁ h₂ (hg t ht).2 x
  obtain ⟨G₂, hG₂, _, h₄⟩ := native_chart_denominator Ω h₁ h₂ (hg t ht).2 x
  have hmatch₁ : G₁ = G t := by
    ext p l j
    exact (hG₁ p l j).trans (he t p l j).symm
  have hmatch₂ : G₂ = G t := by
    ext p l j
    exact (hG₂ p l j).trans (he t p l j).symm
  subst G₁ G₂
  obtain ⟨hs, hn, hbound⟩ := h₃ z hz b e heo
  obtain ⟨_, hQ, _, _, hval, hB, _⟩ := h₄ z hz b e heo a d v ha hd hv
  let L := fun p => Real.log (Real.sqrt (Matrix.of (fun i j => G t p (b i) (b j))).det)
  let H := ∑ i, nativeKahlerForcing L (b i) (b i) z
  have hl : L = fun p => Real.log (Real.sqrt
      (Matrix.of (fun i j => α t p ![b i, Complex.I • b j])).det) := by
    unfold L
    simp only [he]
  refine native_disc_parabolic_contact e z ρ B T Q s t K m k H (∑ i, (b.repr v i) ^ 2)
    hst hK hρ hB hs hQ hq hq' dρ dB hT dQ ?_ ?_ hr hc hj htrace hw hm hx hu
  · unfold H
    rw [hl]
    exact hn
  have hb : B t z = G t z (nativeKahlerGamma (G t) z v d) a := hval
  rw [hb]
  unfold H
  rw [hl]
  exact hbound a d v ha hd

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_flow_contact))

end DifferentialGeometry.PDE.RicciFlow
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.ChartLieDerivative
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscJetRate
import OriginalDiscCompactTwistSources

/-! # Time cancellation for the three fixed affine fields -/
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

open FCapacityCanonicalApproximation

/-- With the prescribed scalar chart equation, the component
and the normalizing product both have zero parabolic derivative
at contact. The extensions use the connection at the one clock t. -/
def nativeDiscContactRateContract : Prop :=
  ∀ (Ω : Form E M 2), IsReal11 Ω → (∀ y, PosAt Ω y) →
    DifferentialForm.exteriorDerivative Ω = 0 → ∀ x : M,
    let c := chartAt E x
    let α := DifferentialForm.chartPullback c Ω
    ∀ (G : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ) (t : ℝ) (z : E), z ∈ c.target →
      (∀ p u w, G t p u w = α p ![u, Complex.I • w]) →
      (∀ᶠ r in 𝓝 t, nativePositiveChart c.target (G r)) →
      (∀ u w, ContDiffAt ℝ ∞ (fun p : ℝ × E => G p.1 p.2 u w) (t, z)) →
      ∀ b e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      Matrix.of (fun i j => G t z (e i) (e j)) = 1 →
      let L := fun p => Real.log (Real.sqrt (Matrix.of (fun i j => G t p (b i) (b j))).det)
      (∀ u w, ∀ᶠ p in 𝓝 z, HasDerivAt (fun r => G r p u w) (-(nativeKahlerForcing L u w p)) t) →
      let P := nativeParallelField (G t) z
      let N := fun (r : ℝ) (a p : E) => G r p (P a p) (P a p)
      ∀ a d v : E, G t z a a = 1 → G t z d d = 1 → G t z v v = 1 →
        let D := fun r => N r a * N r d * N r v
        let S := fun r => nativeConnectionComponent (G r) (P a) (P d) (P v)
        D t z = 1 ∧ fderiv ℝ (D t) z = 0 ∧
        HasDerivAt (fun r => D r z) (-(nativeMetricTrace e z (D t))) t ∧
        HasDerivAt (fun r => S r z) (-(nativeMetricTrace e z (S t))) t

omit [T2Space M] [SigmaCompactSpace M] in
/-- Identify the metric selected by the stationary theorem
entry by entry. At z only, the three time-independent fields
evaluate to a, d and v for the entire time variation. -/
theorem native_disc_contact_rate : nativeDiscContactRateContract (E := E) (M := M) := by
  intro Ω ho hp hc x c α G t z hz he hG hs b e h₁ L hrate P N a d v ha hd hv D S
  obtain ⟨H, hH, _, htrace⟩ := native_chart_denominator Ω ho hp hc x
  have hmatch : H = G t := by
    ext p u w
    exact (hH p u w).trans (he p u w).symm
  rw [hmatch] at htrace
  have he' : Matrix.of (fun i j => α z ![e i, Complex.I • e j]) = 1 := by
    simp only [he] at h₁
    exact h₁
  have hdata := htrace z hz b e he' a d v ha hd hv
  let F := nativeKahlerForcing L
  have hL : (fun p => Real.log
      (Real.sqrt (Matrix.of (fun i j => α p ![b i, Complex.I • b j])).det)) = L := by
    unfold L
    simp only [he]
  dsimp only at hdata
  rw [hL] at hdata
  obtain ⟨h₀, _, h₁', hD, _, _, hS⟩ := hdata
  have hP (w) : P w z = w := (native_parallel_affine E c.target (G t) hG.self_of_nhds z hz w).1
  have heN (r w) : N r w z = G r z w w := by simp only [N, hP]
  refine ⟨h₀, h₁', ?_, ?_⟩
  · have hN (w) : HasDerivAt (fun r => N r w z) (-(F w w z)) t := by
      simp only [heN]
      exact (hrate w w).self_of_nhds
    change nativeMetricTrace e z (D t) = F a a z + F d d z + F v v z at hD
    rw [hD]
    apply (((hN a).mul (hN d)).mul (hN v)).congr_deriv
    simp only [Pi.mul_apply, heN, ha, hd, hv]
    ring
  change 2 * nativeMetricTrace e z (S t) =
    fderiv ℝ (F a d) z v + fderiv ℝ (F (Complex.I • a) d) z (Complex.I • v) at hS
  have hx := native_disc_jet_rate c.target G t z F hz hG hs hrate a d v
  have heS (r) : S r z = G r z (nativeKahlerGamma (G r) z v d) a := by
    simp only [S, nativeConnectionComponent, hP]
  have hi := hx.div_const 2
  rw [← hS, show -(2 * nativeMetricTrace e z (S t)) / 2 =
    -nativeMetricTrace e z (S t) by ring] at hi
  apply hi.congr_of_eventuallyEq
  filter_upwards with r
  rw [heS]
  ring

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_contact_rate))

end DifferentialGeometry.PDE.RicciFlow
end

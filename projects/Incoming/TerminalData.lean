/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted terminal comparisons for the restart.
-/
import MatchedCurvature

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)


/-- Comparisons on the same open, with the specified normalized
incoming weight. The earlier time interval has length a. -/
def TerminalData (h k : SmoothRiemannianMetric II N) (m U : N → ℝ)
    (β σ : Form E N 2) (a c C : ℝ) : Prop :=
  0 < a ∧ 0 < c ∧ 0 < C ∧ CanonicalKahlerPotential.IsKahler h ∧
  CanonicalKahlerPotential.IsKahler k ∧
  Continuous m ∧ (∀ x, 0 < m x) ∧ IsFiniteMeasure (adaptedVolume h m) ∧
  (∃ M : ℝ, ∀ x, |U x| ≤ M) ∧
  ∃ (ht : ContMDiff II 𝓘(ℝ) ∞ (fun x => Real.log (m x))) (hu : ContMDiff II 𝓘(ℝ) ∞ U),
    (∀ (x : N) (v w : TangentSpace II x),
      ((-(1 / 2 : ℝ)) • σ + manifoldDdc J _ ht) x ![v, w] = ricciFormAt h x v w) ∧
    canonicalFundamentalForm k = β + manifoldDdc J _ hu ∧
    (∀ x, riemannianVolumeDensity h k x ≤ C * m x) ∧
    (∀ x, SemiposAt β x) ∧
    (∀ x, SemiposAt (canonicalFundamentalForm k - c • β) x) ∧
    ∀ x, SemiposAt ((-(1 / 2 : ℝ)) • σ + (2 * a)⁻¹ • β) x

/-- Apply the determinant theorem with the common reference recovered
from the two component identities. The same measure works at every
sufficiently small time. -/
theorem terminal_domination (h k : SmoothRiemannianMetric II N) (m U : N → ℝ)
    (β σ : Form E N 2) {a c C : ℝ} (hin : TerminalData h k m U β σ a c C)
    (p : N → ℝ) (cp : Continuous p) (hp : ∀ x, 0 < p x)
    (hs : ContMDiff II 𝓘(ℝ) ∞ (fun x => Real.log (p x))) (χ : Form E N 2)
    (hc : ∀ (x : N) (v w : TangentSpace II x),
      ((-(1 / 2 : ℝ)) • χ + manifoldDdc J _ hs) x ![v, w] = ricciFormAt h x v w)
    {L : ℝ} (hmin : ∀ x, L ≤ Real.log (m x / p x))
    {T b : ℝ} (hb : 0 < b) (hbT : b < T)
    {φ : ℝ → C^∞⟮II, N; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II N}
    (sol : PositiveSolution T β χ (adaptedVolume h p) φ g)
    (poles : ∀ r ∈ Ioo 0 T, ∃ f : C^∞⟮II, N; ℝ⟯, (∀ z : ℝ, IsCompact {x | z ≤ f x}) ∧
      (∀ x, f x ≤ 0) ∧ ∀ x, ∀ v : TangentSpace II x, let e := ![v, J x v]
        0 ≤ β x e + r * χ x e + manifoldDdc J f f.contMDiff x e)
    {ε : ℝ → ℝ} (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (initial : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |φ t x - U x| ≤ ε t) :
    ∃ D : ℝ, let ν := ENNReal.ofReal (Real.exp D / ((Module.finrank ℂ E).factorial : ℝ)) •
        adaptedVolume h m
      IsFiniteMeasure ν ∧ ∀ t ∈ Ioo 0 b,
        (∀ x, Real.exp (deriv (fun s => φ s x) t / 2 - Real.log (m x / p x)) ≤ Real.exp D) ∧
        riemannianVolumeMeasure II N (g t) ≤ ν := by
  obtain ⟨ha, hpos, -, -, hk, cm, hm, hfin, hU, ht, hu, hχ, hΘ, hR, hβ, hi, hr⟩ := hin
  obtain ⟨ρ, hplus, hminus⟩ := matched_curvature h p m hs ht χ σ hc hχ
  obtain ⟨D, hD⟩ := positive_determinant h k p m cp cm hp hm hs ht β χ _ ρ _ hplus hminus
    hpos (inv_nonneg.mpr (mul_pos two_pos ha).le) hmin (metricOfForm_of_hermitian hk.1)
    hR U hu hU hΘ hβ hi hr hb hbT sol poles hε initial
  exact ⟨D, Measure.smul_finite _ ENNReal.ofReal_ne_top, hD⟩

end MMPCheck
end

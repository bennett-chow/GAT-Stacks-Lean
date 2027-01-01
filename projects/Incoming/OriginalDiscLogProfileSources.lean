/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogProfile
import OriginalDiscPhysicalEnergySources

/-! # Uniform moving energy at arbitrary truncation levels -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.ConvexLogCutoff
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Sc" => C^∞⟮𝓘(ℝ, E), M; ℝ⟯
variable [T2Space M] [SigmaCompactSpace M]

/-- Uniform physical energy from a single background
comparison for the untruncated logarithm. -/
def nativeDiscLogSliceContract (g h : SmoothRiemannianMetric II M) : Prop :=
  let S := canonicalFundamentalForm g
  let B := canonicalFundamentalForm h
  let μ := riemannianVolumeMeasure II M g
  let ν := riemannianVolumeMeasure II M h
  CanonicalKahlerPotential.IsKahler g → CanonicalKahlerPotential.IsKahler h →
  IsFiniteMeasure ν →
  ∀ (L : Sc) (C : ℝ), (∀ z : ℝ, IsCompact {x | L x ≤ z}) →
    0 ≤ C → C < 1 → IsSemipositive11 (manifoldDdc J (-L) (-L).contMDiff + C • B) →
  ∀ k : ℕ, Module.finrank ℂ E = k + 2 →
    ∀ W : Form E M 2, IsClosedReal11 W → (∀ x v, v ≠ 0 → 0 < W x ![v, J x v]) →
      ∀ (H U A : ℝ) (u : Sc), 0 ≤ H → 0 ≤ U → 0 ≤ A →
      IsSemipositive11 (H • B - W) → (∀ x, |u x| ≤ U) →
      S - W = manifoldDdc J u u.contMDiff →
      let Q := differentialWedge L (manifoldDc J L L.contMDiff)
      let R : Form E M ((k + 2) * 2) := castForm (by omega) (wedge (formWedgePow W (k + 1)) Q)
      let P : Form E M ((k + 2) * 2) := castForm (by omega) (formWedgePow B (k + 2))
      (∀ b : Module.Basis (Fin ((k + 2) * 2)) ℝ E, IsComplexOriented b →
        ∀ x, R x (fun i => (b i : TangentSpace II x)) ≤
          A * P x (fun i => (b i : TangentSpace II x))) →
      ∀ r : ℝ, (∫ x, normGradSqFun g (fun y => rho (r - L y)) x ∂μ) ≤
        2 * ((k : ℝ) + 2) * (A + 4 * U * ((k : ℝ) + 1) * H ^ k) * ν.real univ

/-- The same bound works for every real truncation level.
The constant shift doubles the potential range exactly. -/
theorem native_disc_log_slice (g h : SmoothRiemannianMetric II M) :
    nativeDiscLogSliceContract g h := by
  unfold nativeDiscLogSliceContract
  intro S B μ ν hg hh hν L C hk hc hc' he k hd W hw hwp H U A u hH hU hA hdw hu hv Q R P hR r
  have cut := native_levi_cutoffs h hh L C hk hc he
  obtain ⟨f, hf, hs, hp, hm⟩ := native_disc_log_profile h hh L C hk hc hc' he r
  let w : Sc := u + ⟨fun _ => U, contMDiff_const⟩
  have hr (x) : w x ∈ Icc 0 (2 * U) := by
    change u x + U ∈ Icc 0 (2 * U)
    obtain ⟨hl, ht⟩ := abs_le.mp (hu x)
    constructor <;> linarith
  have hw' : S - W = manifoldDdc J w w.contMDiff := by
    have h' := manifoldDdc_add J u.contMDiff (contMDiff_const (c := U)) w.contMDiff
    rw [manifoldDdc_const, add_zero] at h'
    exact hv.trans h'.symm
  have ht := native_disc_reference_energy g h hg hh hν cut k hd W hw hwp H (2 * U) A w
    hH (by positivity) hA hdw hr hw' f hs hp
    (fun b hb x => (hm (k + 1) b hb W hw hwp x).trans (hR b hb x))
  have hle := ht.2
  rw [show 2 * (2 * U) = 4 * U by ring] at hle
  rw [← show (⇑f) = fun y => rho (r - L y) from funext hf]
  exact hle

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_log_slice))

end DifferentialGeometry.PDE.RicciFlow
end

/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu restart argument.
-/
import SpatialSmoothingBound
import SpatialSmoothingReference
import SpatialSmoothingClass
import OriginalChartPowerSources

/-! # The spatial zero-order bound on a smooth resolution

The given smooth implicit steps need neither uniform bounds nor a choice
of additive constants. Construct the comparison functions by solving the
approximate Poisson problems with their actual mass constraints.
-/

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

attribute [local instance] ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- An actual smooth step in a thickened pullback class. The factor ρ is
the total reference volume in the units used for the Monge–Ampère measure.
The implicit equation is imposed on the entire resolution. -/
theorem spatial_resolution_bound (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahlerPotential.IsKahler g) (A : DifferentialForm II M 2)
    (hA : IsClosedReal11 A) (hsem : ∀ x, SemiposAt A x)
    (patch : ∃ U : Set M, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, PosAt A x)
    {δ : ℕ → ℝ} (hδ : ∀ j, δ j ∈ Ioc 0 1) (lim : Tendsto δ atTop (𝓝 0))
    (f u : ℕ → Sc) {v : ℕ → M → ℝ} {F : M → ℝ} {ρ h B : ℝ}
    (hρ : 0 < ρ) (hh : 0 < h) (hf : ∀ j x, 0 < f j x) (hv : ∀ j x, |v j x| ≤ B) :
    let β := canonicalFundamentalForm g
    let θ := fun j => A + δ j • β
    let J := canonicalRealTangentJ (E := E) (M := M)
    let Ω := fun j (w : Sc) => θ j + manifoldDdc J w w.contMDiff
    let ν := riemannianVolumeMeasure II M g
    let μ := (ν univ)⁻¹ • ν
    HasKltSmoothing μ (fun j x => f j x) F →
    (∀ j x, PosAt (Ω j (u j)) x) →
    (∀ j x, ρ * volumeRatio (Ω j (u j)) β x =
      Real.exp ((u j x - v j x) / (2 * h)) * f j x) →
    ∃ U : ℝ, ∀ j x, |u j x| ≤ U := by
  intro β θ J Ω ν μ data pos eq
  let : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : ν.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : μ.IsOpenPosMeasure :=
    Measure.isOpenPosMeasure_smul ν (ENNReal.inv_ne_zero.mpr (measure_ne_top ν univ))
  obtain ⟨hμ, balance⟩ := native_poisson_balance ν (isOpen_univ.measure_ne_zero _ univ_nonempty)
  let _ : IsProbabilityMeasure μ := hμ
  let L := fun j => ∫ x, volumeRatio (θ j) β x ∂μ
  let l := ∫ x, volumeRatio A β x ∂μ
  obtain ⟨hβ, hβp, recover, _⟩ := native_disc_class_bounds g isCompact_univ hg
  obtain ⟨hl, limit, hL, hθ, hθp, closed, H, upper⟩ :=
    spatial_smoothing_class g hg A hA hsem patch μ hδ lim
  have make := spatial_smoothing_reference μ β θ f data hf (L := L) hρ hL
    (d := ρ * l) (mul_pos hρ hl) (limit.const_mul ρ) hβ hβp hθ hθp upper
  have references : ∃ W R : ℝ, ∀ j, ∃ (r : Sc) (c : ℝ), 0 < c ∧ |Real.log c| ≤ R ∧
      (∀ x, -W ≤ r x ∧ r x ≤ 0) ∧ (∀ x, PosAt (Ω j r) x) ∧
      ∀ x, c * f j x / 2 ≤ ρ * volumeRatio (Ω j r) β x ∧
        ρ * volumeRatio (Ω j r) β x ≤ 2 * c * f j x := by
    apply make
    · intro k hk
      obtain ⟨C, hC, bound⟩ := native_resolution_moment g (H • β) k hk
      exact ⟨C, hC, fun w hw low => bound w hw.1 hw.2 low⟩
    intro j G hG normG
    have solve := native_fixed_poisson_half β (θ j) hβ hβp (hθ j) (hθp j) (closed j)
      (L j • G) (fun x => mul_pos (hL j) (hG x))
    rw [recover hβ hβp] at solve
    have mass := balance (volumeRatio (θ j) β) G (L j) rfl normG
    obtain ⟨w, hw, zero, good, law⟩ := solve mass
    exact ⟨w, ⟨⟨hw, zero⟩, good⟩, law⟩
  obtain ⟨W, R, ref⟩ := references
  refine ⟨W + B + 2 * h * (R + Real.log 2), ?_⟩
  intro j
  obtain ⟨r, c, hc, shift, size, hr, target⟩ := ref j
  exact spatial_step_bound (θ j) β r (u j) (hθ j) hβ (hθp j) hβp hρ hh hc (hf j)
    shift size (hv j) hr (pos j) target (eq j)

end MMPCheck

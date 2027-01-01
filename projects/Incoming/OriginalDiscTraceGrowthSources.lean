/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTraceGrowth
import OriginalDiscSchwarzMassSources

/-! # Logarithmic growth from the original polynomial bound -/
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
variable [T2Space M] [CompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩

/-- Choose the upper coefficient on the compact resolution.
The exponent comes from the lower metric bound on each slab. -/
def nativeDiscSchwarzGrowthContract (h : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler h →
  ∀ (B : Form E M 2) (r : ℝ), IsClosedReal11 B → 0 < r →
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Ω : TopologicalSpace.Opens M,
      let A := DifferentialForm.pullback (Subtype.val : Ω → M) contMDiff_subtype_val B
      let G := h.restrictOpen Ω
      ∀ (g : ℝ → SmoothRiemannianMetric II Ω) (Q : ℝ → Ω → ℝ)
        (T : ℝ) (R L : Ω → ℝ),
        (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t)) →
        (∀ x, 0 < R x ∧ L x = 1 - Real.log (R x)) →
        (∀ x, ∃ F : C^∞⟮II, Ω; ℝ⟯,
          (∀ u : TangentSpace II x, let e := ![u, J x u]
            r * manifoldDdc J F F.contMDiff x e ≤ A x e) ∧
          ∀ t ∈ Ioo 0 T, 4 * Q t x = laplacian (LeviCivita (g t)) (g t) F x) →
        ∀ (J₀ : Set ℝ) (N : ℕ), J₀ ⊆ Ioo 0 T →
          (∀ t ∈ J₀, ∀ x, ∀ v, (Real.exp (-(N : ℝ)) * R x ^ N) * G.inner x v v ≤
            (g t).inner x v v) →
          ∀ t ∈ J₀, ∀ x, Q t x ≤ D * Real.exp ((N : ℝ) * L x)

open private ambient_upper from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockAmbient
open private kahler_open from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover

/-- Fix the upper coefficient before choosing a slab. The same
exceptional logarithm accounts for both factors in the metric bound. -/
theorem native_disc_schwarz_growth (h : SmoothRiemannianMetric II M) :
    nativeDiscSchwarzGrowthContract h := by
  intro hh B r hb hr
  obtain ⟨H, hH, hdom⟩ := ambient_upper h hh.1 B hb
  refine ⟨(Module.finrank ℝ E : ℝ) * H / (4 * r), by positivity, ?_⟩
  intro Ω A G g Q T R L hg hR hlocal J₀ N hJ hm t ht x
  obtain ⟨F, hF, he⟩ := hlocal x
  have hw := hJ ht
  apply native_disc_trace_growth (g t) (hg t hw) G A H r (kahler_open h hh Ω).1
    hH.le hr (hdom H le_rfl Ω) x F (Q t x) ((N : ℝ) * L x) hF (he t hw)
  have hexp : Real.exp (-((N : ℝ) * L x)) = Real.exp (-(N : ℝ)) * R x ^ N := by
    rw [(hR x).2, show -((N : ℝ) * (1 - Real.log (R x))) =
      -(N : ℝ) + N * Real.log (R x) by ring, Real.exp_add, Real.exp_nat_mul,
      Real.exp_log (hR x).1]
  rw [hexp]
  exact hm t ht x

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_schwarz_growth))

end DifferentialGeometry.PDE.RicciFlow
end

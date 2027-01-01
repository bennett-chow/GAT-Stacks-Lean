/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRelativeRicci
import OriginalStaticSchwarzSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Bounds from the log density and its complex Hessian -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := M)

open FCapacityCanonicalApproximation
variable [CompactSpace M] [ConnectedSpace M]

open ComplexManifold
variable [T2Space M]

/-- Measure both physical volumes in the original reference units.
The only derivative bound concerns their logarithmic difference. -/
def nativeLogMetricContract : Prop :=
  ∀ (h θ : DifferentialForm II M 2), IsReal11 h → (∀ y, PosAt h y) →
    IsReal11 θ → (∀ y, PosAt θ y) → DifferentialForm.exteriorDerivative θ = 0 →
    ∀ D S : ℝ, 0 ≤ D → 0 ≤ S →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : C^∞⟮II, M; ℝ⟯),
      let Ω := θ + manifoldDdc JJ u u.contMDiff
      IsReal11 Ω → (∀ y, PosAt Ω y) → (∀ y, volumeRatio Ω h y ≤ S) →
      ∀ f : C^∞⟮II, M; ℝ⟯,
      (∀ y, f y = Real.log (volumeRatio Ω h y) - Real.log (volumeRatio θ h y)) →
      (∀ (y : M) (v : TangentSpace II y),
        |manifoldDdc JJ f f.contMDiff y ![v, JJ y v]| ≤ D * θ y ![v, JJ y v]) →
      (∀ y z, u y - u z ≤ C) ∧ ∀ (y : M) (v : TangentSpace II y),
        θ y ![v, JJ y v] ≤ C * Ω y ![v, JJ y v] ∧
        Ω y ![v, JJ y v] ≤ C * θ y ![v, JJ y v]

variable [Nontrivial E]

/-- Cancel the common reference inside the physical square roots.
The comparison metric comes from the closed thickening. -/
theorem native_log_ellipticity : nativeLogMetricContract (E := E) (M := M) := by
  intro h θ hh hhp ht htp hc D S hd hs
  obtain ⟨K, hk, hK⟩ := native_relative_ricci θ ht htp hc
  obtain ⟨C, hC, hbound⟩ := native_ricci_ellipticity h θ hh hhp ht htp hc
    (K + D) S (add_nonneg hk hd) hs
  refine ⟨C, hC, ?_⟩
  intro u Ω ho hop hS f hf hD
  have hclosed : DifferentialForm.exteriorDerivative Ω = 0 := by
    unfold Ω manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add, hc, DifferentialForm.exteriorDerivative_sq,
      zero_add]
  apply hbound u ho hop hS
  refine hK Ω ho hop hclosed f D hd ?_ hD
  intro y
  have ht0 := (twistedGram_posDef ht (htp y)).det_pos
  have hh0 := (twistedGram_posDef hh (hhp y)).det_pos
  have ho0 := (twistedGram_posDef ho (hop y)).det_pos
  have ha := volumeRatio_pos ho (hop y) hh (hhp y)
  have hb := volumeRatio_pos ht (htp y) hh (hhp y)
  rw [hf y, ← Real.log_div ha.ne' hb.ne']
  congr 1
  unfold volumeRatio
  rw [← Real.sqrt_div (div_nonneg ho0.le hh0.le)]
  congr 1
  field_simp

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_log_ellipticity))

end DifferentialGeometry.PDE.RicciFlow
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAffineComponent
import OriginalAffineCommutationSources
import RicciFlow.Analysis.Complex.CanonicalKahlerParallelism
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # The connection component on the original chart -/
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := M)

open FCapacityCanonicalApproximation

open ComplexManifold

local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E

/-- Spatial forcing derivatives in fixed slots on the actual
metric, at the original point of parallelism. -/
def nativeChartComponentContract : Prop :=
  ∀ Ω : DifferentialForm II M 2, IsReal11 Ω → (∀ y, PosAt Ω y) →
    DifferentialForm.exteriorDerivative Ω = 0 → ∀ x : M,
    let c := chartAt E x
    let α := DifferentialForm.chartPullback c Ω
    let W := fun (b : Frame) (p : E) =>
      Matrix.of fun i j => α p ![b i, Complex.I • b j]
    ∃ G : E → E →L[ℝ] E →L[ℝ] ℝ, (∀ p v w, G p v w = α p ![v, Complex.I • w]) ∧
      nativePositiveChart c.target G ∧
      ∀ z ∈ c.target, ∀ b e : Frame, W e z = 1 →
      let L := fun p => Real.log (Real.sqrt (W b p).det)
      let Γ := nativeKahlerGamma G
      ∀ (u w V : E → E) (A D C : E →L[ℝ] E),
        nativeAffineJet u A → nativeAffineJet w D → nativeAffineJet V C →
        A = -Γ z (u z) → D = -Γ z (w z) → C = -Γ z (V z) →
        ContDiffAt ℝ ∞ (nativeConnectionComponent G u w V) z ∧
        2 * nativeMetricTrace e z (nativeConnectionComponent G u w V) =
          fderiv ℝ (nativeKahlerForcing L (u z) (w z)) z (V z) +
          fderiv ℝ (nativeKahlerForcing L (Complex.I • u z) (w z)) z (Complex.I • V z)

open scoped Matrix.Norms.Elementwise
open ComplexManifold.PotentialCurrent

/-- Evaluate the component with the same metric and unaltered
fixed basis in the log volume of the original chart. -/
theorem native_chart_component : nativeChartComponentContract (E := E) (M := M) := by
  intro Ω ho hp hc x c α W
  obtain ⟨G, hg, hpos, heq⟩ := native_chart_affine Ω ho hp hc x
  refine ⟨G, hg, hpos, ?_⟩
  intro z hz b e he L Γ
  have hcov := (native_chart_trace Ω ho hp hc x G hg).1
  have hw (d : Frame) (p : E) : W d p = Matrix.of (fun i j => G p (d i) (d j)) := by
    ext i j
    exact (hg p _ _).symm
  have hd : ContDiffAt ℝ ∞ (W b) z := by
    have h₁ := (hpos.2 z hz).1
    have h₂ : W b = fun p => Matrix.of (fun i j => G p (b i) (b j)) :=
      funext (hw b)
    rw [h₂]
    refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    exact (h₁.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hb (d : Frame) : W d z = gram d (α z) (J₀ E) := by
    ext i j
    rw [gram_apply]
    rfl
  have hk : 0 < (W b z).det := by
    rw [hb, gram_det_basis e b, ← hb, he, Matrix.det_one, mul_one]
    exact sq_pos_of_ne_zero (basis_toMatrix_det_ne_zero e b)
  have hl : ContDiffAt ℝ ∞ L z := by
    have hd' : ContDiffAt ℝ ∞ (fun p => (W b p).det) z :=
      Matrix.contDiff_det.contDiffAt.comp z hd
    exact (Real.contDiffAt_log.mpr (Real.sqrt_pos.mpr hk).ne').comp z (hd'.sqrt hk.ne')
  refine native_affine_component E c.target G hpos hcov z hz e ((hw e z).symm.trans he)
    L hl ?_
  intro p hpt d hde
  exact heq p hpt b d ((hw d p).trans hde)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_component))

end DifferentialGeometry.PDE.RicciFlow
end

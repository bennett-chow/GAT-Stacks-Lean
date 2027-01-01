/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePotentialDirection
import OriginalPotentialTraceSources
import RicciFlow.Analysis.Complex.CanonicalKahlerParallelism
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # The differentiated equation in the original chart -/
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

/-- The actual chart derivative of the centered scalar. The
density and the trace use b and d respectively. -/
def nativeChartPotentialDirectionContract : Prop :=
  ∀ (θ : DifferentialForm II M 2) (u : C^∞⟮II, M; ℝ⟯),
    let Ω := θ + manifoldDdc JJ u u.contMDiff
    IsReal11 Ω → (∀ y, PosAt Ω y) → DifferentialForm.exteriorDerivative θ = 0 →
    ∀ x : M, let c := chartAt E x
    let W := fun (b : Frame) (p : E) => Matrix.of fun i j =>
      DifferentialForm.chartPullback c Ω p ![b i, Complex.I • b j]
    ∀ Θ : E → E →L[ℝ] E →L[ℝ] ℝ,
    (∀ p v w, Θ p v w = DifferentialForm.chartPullback c θ p ![v, Complex.I • w]) →
    ∀ z ∈ c.target, DifferentiableAt ℝ Θ z →
    ∀ b d : Frame, W d z = 1 →
      let L := fun p => Real.log (Real.sqrt (W b p).det)
      ∀ (a : ℝ) (v : E),
        nativeMetricTrace d z (fun p => fderiv ℝ (fun y => u (c.symm y) - a) p v) =
          -(2 * fderiv ℝ L z v) - nativeFrozenTraceMap d (fderiv ℝ Θ z v)

open scoped Matrix.Norms.Elementwise
open ComplexManifold.PotentialCurrent

/-- On the original chart use the fixed density basis b. Its
volume differs from that of the frame frozen at z by one constant. -/
theorem native_chart_potential_direction :
    nativeChartPotentialDirectionContract (E := E) (M := M) := by
  intro θ u Ω ho hp hc x c W Θ hΘ z hz ht b e he
  let α := DifferentialForm.chartPullback c Ω
  have hcl : DifferentialForm.exteriorDerivative Ω = 0 := by
    unfold Ω manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add, hc, DifferentialForm.exteriorDerivative_sq,
      zero_add]
  obtain ⟨G, hg, hpos, _⟩ := native_chart_connection Ω ho hp hcl x
  have hA : ContDiffAt ℝ ∞ (W e) z := by
    have hd := (hpos.2 z hz).1
    have hw : W e = fun p => Matrix.of (fun i j => G p (e i) (e j)) := by
      ext p i j
      exact (hg p _ _).symm
    rw [hw]
    refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    exact (hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hb (d : Frame) (p : E) : W d p = gram d (α p) (J₀ E) := by
    ext i j
    rw [gram_apply]
    rfl
  let k := (e.toMatrix b).det ^ 2
  have hk : 0 < k := sq_pos_of_ne_zero (basis_toMatrix_det_ne_zero e b)
  have hdet (p : E) : (W b p).det = k * (W e p).det := by
    rw [hb, hb, gram_det_basis e b]
  let L := fun (d : Frame) (p : E) => Real.log (Real.sqrt (W d p).det)
  have h₀ : 0 < (W e z).det := by simp [he]
  have hcont : ContinuousAt (fun p => (W e p).det) z :=
    (Matrix.contDiff_det (𝕜 := ℝ) (n := 1)).continuous.continuousAt.comp hA.continuousAt
  have hadd : L b =ᶠ[𝓝 z] fun p => Real.log (Real.sqrt k) + L e p := by
    filter_upwards [hcont.eventually (lt_mem_nhds h₀)] with p h₁
    unfold L
    rw [hdet, Real.sqrt_mul hk.le,
      Real.log_mul (Real.sqrt_pos.mpr hk).ne' (Real.sqrt_pos.mpr h₁).ne']
  intro L' a v
  have hw : (fun p => Matrix.of fun i j => G p (e i) (e j)) = W e := by
    ext p i j
    exact hg p _ _
  refine native_potential_direction E c.target G Θ (fun y => u (c.symm y)) hpos
    (fun p h => (native_chart_ddc x u p h).1) ?_ z hz ht e L' (by rw [hw]; exact he)
    ?_ a v
  · intro p h w
    rw [hg, hΘ]
    exact congrArg (fun t : ℝ => DifferentialForm.chartPullback c θ p
      ![w, Complex.I • w] + t) ((native_chart_ddc x u p h).2 w)
  refine ⟨Real.log (Real.sqrt k), ?_⟩
  change L b =ᶠ[𝓝 z] fun p => Real.log (Real.sqrt k) +
    Real.log (Real.sqrt (((fun p => Matrix.of fun i j => G p (e i) (e j)) p).det))
  rw [hw]
  exact hadd

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_potential_direction))

end DifferentialGeometry.PDE.RicciFlow
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLogHessian
import OriginalKahlerConnectionSources
import RicciFlow.Analysis.Complex.CanonicalKahlerParallelism
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Real Hessian in a different constant chart basis -/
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

/-- The chart log density may use the fixed basis b while
the two traces use e, orthonormal only at z. -/
def nativeChartLogHessianContract : Prop :=
  ∀ Ω : DifferentialForm II M 2, IsReal11 Ω → (∀ y, PosAt Ω y) →
    DifferentialForm.exteriorDerivative Ω = 0 → ∀ x : M,
    let c := chartAt E x
    let α := DifferentialForm.chartPullback c Ω
    let W := fun (b : Frame) (p : E) =>
      Matrix.of fun i j => α p ![b i, Complex.I • b j]
    ∀ z ∈ c.target, ∀ b e : Frame, W e z = 1 → ∀ v w : E,
    2 * fderiv ℝ (fderiv ℝ (fun p => Real.log (Real.sqrt (W b p).det))) z v w =
      (∑ i, fderiv ℝ (fderiv ℝ (fun p => W e p i i)) z v w) -
        ∑ i, ∑ j, fderiv ℝ (fun p => W e p i j) z v * fderiv ℝ (fun p => W e p j i) z w

open scoped Matrix.Norms.Elementwise
open ComplexManifold.PotentialCurrent

/-- Changing from e to b adds one constant near z. The two
matrix traces are then evaluated using e throughout. -/
theorem native_chart_log_hessian : nativeChartLogHessianContract (E := E) (M := M) := by
  intro Ω ho hp hc x c α W z hz b e he v w
  obtain ⟨G, hg, hpos, _⟩ := native_chart_connection Ω ho hp hc x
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
  have hder : fderiv ℝ (L b) =ᶠ[𝓝 z] fderiv ℝ (L e) := by
    filter_upwards [hadd.fderiv (𝕜 := ℝ)] with p h₁
    rw [h₁, fderiv_const_add]
  have hint := native_log_hessian E (W e) z hA he v w
  have hx : fderiv ℝ (fderiv ℝ (L b)) z = fderiv ℝ (fderiv ℝ (L e)) z :=
    hder.fderiv_eq
  unfold L at hx
  rw [hx]
  exact hint

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_log_hessian))

end DifferentialGeometry.PDE.RicciFlow
end

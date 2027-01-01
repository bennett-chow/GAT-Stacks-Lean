/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Kahler.RicciFormComplexTrace
import DifferentialGeometry.Geometry.Connection.ConnectionForm

/-! # Levi–Civita connection coefficients in a holomorphic tangent chart

The base directions are real. Parallelism of the complex structure gives
complex linearity in the vector being differentiated.
-/
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Kahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] IsManifold.complexToReal

private abbrev tangentChart (p : M) := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p

omit [FiniteDimensional ℂ E] in
private theorem tangentChart_frame_I (p : M) (v : E) :
    (fun y => (tangentChart (E := E) p).symmL ℝ y (Complex.I • v)) =
    applyComplexStructure (fun y => (tangentChart (E := E) p).symmL ℝ y v) := by
  funext y
  by_cases hy : y ∈ (tangentChart (E := E) p).baseSet
  · simp only [applyComplexStructure_apply, Trivialization.symmL_apply _ hy]
    exact trivializationAt_symm_complexStructureL p (by simpa [tangentChart] using hy) v
  · simp only [applyComplexStructure_apply, Trivialization.symmL_apply_of_notMem _ hy]
    exact (complexStructureL E).map_zero.symm

/-- In a tangent chart the Levi–Civita connection matrix commutes with multiplication by i. -/
theorem leviCivita_connectionForm_I {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hJ : IsComplexParallel g) (p : M) {x : M} (hx : x ∈ (chartAt E p).source)
    (X : TangentSpace 𝓘(ℝ, E) x) (v : E) :
    (LeviCivita g).connectionForm (tangentChart (E := E) p) x X (Complex.I • v) =
      Complex.I • (LeviCivita g).connectionForm (tangentChart (E := E) p) x X v := by
  let e := tangentChart (E := E) p
  have hb : x ∈ e.baseSet := by simpa [e, tangentChart] using hx
  let s := fun y => e.symmL ℝ y v
  have hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% s) x := by
    apply ContMDiffAt.mdifferentiableAt (n := 1) _ one_ne_zero
    rw [e.contMDiffAt_section_iff hb]
    apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hb] with y hy
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy]
    exact e.continuousLinearMapAt_symmL hy v
  have hcov := sub_eq_zero.mp (hJ s x hs X)
  change LeviCivita g (applyComplexStructure s) x X =
      Complex.I • (show E from LeviCivita g s x X) at hcov
  rw [CovariantDerivative.connectionForm_apply _ e hb,
    CovariantDerivative.connectionForm_apply _ e hb, tangentChart_frame_I]
  change e.continuousLinearMapAt ℝ x (LeviCivita g (applyComplexStructure s) x X) = _
  have hchart (u : E) : e.continuousLinearMapAt ℝ x (Complex.I • u : E) =
      Complex.I • e.continuousLinearMapAt ℝ x u := by
    exact (e.continuousLinearMapAt_apply_of_mem ℝ hb _).trans
      ((trivializationAt_complexI_smul p hx u).trans
        (congrArg (fun z : E => Complex.I • z) (e.continuousLinearMapAt_apply_of_mem ℝ hb u).symm))
  exact (congrArg (fun u : E => e.continuousLinearMapAt ℝ x u) hcov).trans (hchart _)

/-- The chart endomorphism of the Levi–Civita connection, over the complex scalars. -/
def leviCivitaComplexForm {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (hJ : IsComplexParallel g)
    (p : M) {x : M} (hx : x ∈ (chartAt E p).source) (X : TangentSpace 𝓘(ℝ, E) x) :
    E →ₗ[ℂ] E where
  toFun := (LeviCivita g).connectionForm (tangentChart (E := E) p) x X
  map_add' := map_add _
  map_smul' z v := by
    let A := (LeviCivita g).connectionForm (tangentChart (E := E) p) x X
    have hr (r : ℝ) (w : E) : A ((r : ℂ) • w) = (r : ℂ) • A w := by
      simpa only [Complex.coe_smul] using A.map_smul r w
    change A (z • v) = z • A v
    rw [← Complex.re_add_im z]
    simp only [add_smul, mul_smul, map_add, hr]
    rw [show A (Complex.I • v) = Complex.I • A v from leviCivita_connectionForm_I hJ p hx X v]

/-- Sum of complex diagonal entries in a fixed complex basis. Defined on real
endomorphisms so that differentiation can be performed over the real base. -/
def complexDiagonal (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    (E →L[ℝ] E) →L[ℝ] ℂ :=
  ∑ i, ((b.coord i).toContinuousLinearMap.restrictScalars ℝ).comp
    (ContinuousLinearMap.apply ℝ E (b i))

/-- On complex-linear endomorphisms the sum is independent of the basis. -/
theorem complexDiagonal_restrict (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (A : E →ₗ[ℂ] E) :
    complexDiagonal b (A.toContinuousLinearMap.restrictScalars ℝ) = LinearMap.trace ℂ E A := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp [complexDiagonal, Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]

/-- Scalar connection coefficient in the determinant of the given tangent chart. -/
def leviCivitaDeterminantForm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p x : M) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ :=
  (complexDiagonal (Module.finBasis ℂ E)).comp
    ((LeviCivita g).connectionForm (tangentChart (E := E) p) x)

theorem leviCivitaDeterminantForm_eq_trace {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hJ : IsComplexParallel g) (p : M) {x : M} (hx : x ∈ (chartAt E p).source)
    (X : TangentSpace 𝓘(ℝ, E) x) :
    leviCivitaDeterminantForm g p x X = LinearMap.trace ℂ E (leviCivitaComplexForm hJ p hx X) := by
  exact complexDiagonal_restrict (Module.finBasis ℂ E) (leviCivitaComplexForm hJ p hx X)

end RicciFlow.Geometry.Kahler

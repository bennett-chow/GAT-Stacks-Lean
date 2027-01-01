module

public import Continuation.DiracCurvatureIntegral.GramVolume
public import Continuation.DiracCurvatureIntegral.ChartSign
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Chart.Basic

/-! The original oriented volume form recovers the original Riemannian chart density. -/
public section
noncomputable section
open Bundle Riemannian.Tensor
open scoped Manifold
namespace TauCeti
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- The volume form on the actual tangent chart basis is the Riemannian chart
density with the exact model and chart orientation signs. -/
theorem Manifold.OrientationLift.volumeForm_basisAt
    (l : Manifold.OrientationLift I M (Fin (Module.finrank ℝ E)))
    {α x : M} (hx : x ∈ (chartAt H α).source) :
    let _ : Fact (Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E) := ⟨rfl⟩
    (l.orientationAt x).volumeForm
      ((trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E)
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)) =
      (Orientation.signBasis l.modelOrientation (Module.finBasis ℝ E) : ℝ) *
        (l.signAt α x : ℝ) * chartVolumeDensity (I := I) α x := by
  let _ : Fact (Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E) := ⟨rfl⟩
  intro _
  have he : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  have hgram : chartGramMatrix (I := I) α x = Matrix.gram ℝ
      ((trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) he) := by
    ext i j
    simp only [chartGramMatrix_apply, chartLocalFrame_apply_of_mem_chart_source α hx,
      Matrix.gram_apply]
  rw [Orientation.volumeForm_apply_basis_eq_signBasis_mul_sqrt_det_gram,
    l.signBasis_basisAt (Module.finBasis ℝ E) hx, chartVolumeDensity_def, hgram]
  simp only [Units.val_mul, Int.cast_mul]

/-- For a top form that is a scalar multiple of the original metric volume form at
one point, its signed chart coefficient is precisely the metric density times that
scalar. The two orientation signs cancel, including in dimension zero. -/
theorem RoughForm.signedInChartAt_eq_density_mul_of_eq_smul_volumeForm
    (l : Manifold.OrientationLift I M (Fin (Module.finrank ℝ E)))
    (φ : RoughForm I M ℝ (Module.finrank ℝ E)) {α x : M}
    (hx : x ∈ (chartAt H α).source) (a : ℝ)
    (hφ : let _ : Fact (Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E) := ⟨rfl⟩
      (φ x).toAlternatingMap = a • (l.orientationAt x).volumeForm) :
    (Orientation.signBasis l.modelOrientation (Module.finBasis ℝ E) : ℝ) *
      φ.signedInChartAt (Module.finBasis ℝ E) α (fun z => l.signAt α z)
        (extChartAt I α x) = chartVolumeDensity (I := I) α x * a := by
  let _ : Fact (Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E) := ⟨rfl⟩
  let e := trivializationAt E (TangentSpace I) α
  have he : x ∈ e.baseSet := by simpa only [e, TangentBundle.trivializationAt_baseSet] using hx
  have hx' : x ∈ (extChartAt I α).source := by simpa only [extChartAt_source] using hx
  have hcoord : φ.inChartAt α (extChartAt I α x) (Module.finBasis ℝ E) =
      φ x (e.basisAt (Module.finBasis ℝ E) he) := by
    rw [φ.inChartAt_chart_apply α hx']
    congr 1
    funext i
    rw [Bundle.Trivialization.basisAt, Module.Basis.map_apply,
      Bundle.Trivialization.linearEquivAt_symm_apply, ← e.symmL_apply (R := ℝ) he]
    exact congrArg (fun A : E →L[ℝ] E => A (Module.finBasis ℝ E i))
      (TangentBundle.symmL_trivializationAt_eq_core hx).symm
  have heval : φ x (e.basisAt (Module.finBasis ℝ E) he) =
      a * (l.orientationAt x).volumeForm (e.basisAt (Module.finBasis ℝ E) he) :=
    congrArg (fun A : (TangentSpace I x) [⋀^Fin (Module.finrank ℝ E)]→ₗ[ℝ] ℝ =>
      A (e.basisAt (Module.finBasis ℝ E) he)) hφ
  rw [φ.signedInChartAt_apply_of_mem_source _ _ _ hx', hcoord, heval,
    l.volumeForm_basisAt hx]
  have hu (u : ℤˣ) : (u : ℝ) * (u : ℝ) = 1 := by
    exact_mod_cast Int.isUnit_mul_self u.isUnit
  calc
    _ = ((Orientation.signBasis l.modelOrientation (Module.finBasis ℝ E) : ℝ) *
        (Orientation.signBasis l.modelOrientation (Module.finBasis ℝ E) : ℝ)) *
        ((l.signAt α x : ℝ) * (l.signAt α x : ℝ)) *
        chartVolumeDensity (I := I) α x * a := by ring
    _ = _ := by rw [hu, hu, one_mul, one_mul]

end TauCeti

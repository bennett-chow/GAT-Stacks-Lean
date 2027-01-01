import Continuation.SignatureCoordinateDivergence.Divergence
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth compactly supported model flux associated to a chart test. -/
noncomputable section
open Bundle Filter Set TopologicalSpace Smoothability DifferentialGeometry
open TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology Distributions
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The i-th density weighted inverse metric flux of φ, as a genuine model test function. -/
def chartTestFlux (g : SmoothRiemannianMetric I M) (a : M) {Ω : Opens E}
    (ht : (Ω : Set E) ⊆ (extChartAt I a).target) (φ : 𝓓(Ω, ℝ)) (i : Fin (Module.finrank ℝ E)) :
    𝓓(Ω, ℝ) := by
  classical
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let χ := extChartAt I a
  let e := trivializationAt E (TangentSpace I) a
  let b := Module.finBasis ℝ E
  let J := fun z : E => chartVolumeDensity (I := I) a (χ.symm z)
  let A := fun z : E => Riemannian.Tensor.chartInvGramMatrix (I := I) a (χ.symm z)
  let F := fun z : E => J z * ∑ j, A z i j * fderiv ℝ (φ : E → ℝ) z (b j)
  have hz {z : E} (h : z ∉ tsupport (φ : E → ℝ)) : F z = 0 := by
    simp [F, fderiv_of_notMem_tsupport ℝ h]
  have hs : tsupport F ⊆ tsupport (φ : E → ℝ) :=
    closure_minimal (fun z h => by
      by_contra hn
      exact h (hz hn)) (isClosed_tsupport _)
  refine ⟨F, contDiff_iff_contDiffAt.mpr (fun z => ?_),
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans φ.tsupport_subset⟩
  by_cases hΩ : z ∈ Ω
  · have hzt := ht hΩ
    have hx : χ.symm z ∈ e.baseSet := by
      simpa only [e, χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using
        χ.map_target hzt
    have hinv : ContMDiffAt 𝓘(ℝ, E) I ∞ χ.symm z :=
      ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) a) z hzt).contMDiffAt
        (Filter.mem_of_superset (Ω.isOpen.mem_nhds hΩ) ht)
    have hJ : ContDiffAt ℝ ∞ J z :=
      (((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) a).contMDiffAt
        (e.open_baseSet.mem_nhds hx)).comp z hinv).contDiffAt
    have hA (j) : ContDiffAt ℝ ∞ (fun w => A w i j) z :=
      (((Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) a i j).contMDiffAt
        (e.open_baseSet.mem_nhds hx)).comp z hinv).contDiffAt
    refine hJ.mul (ContDiffAt.sum fun j _ => (hA j).mul ?_)
    exact ((ContinuousLinearMap.apply ℝ ℝ (b j)).contDiff.comp
      (φ.contDiff.fderiv_right (m := ∞) (by simp))).contDiffAt
  · have hn : z ∉ tsupport (φ : E → ℝ) := fun h => hΩ (φ.tsupport_subset h)
    have he : F =ᶠ[𝓝 z] (fun _ : E => (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport (φ : E → ℝ)).isOpen_compl.mem_nhds hn] with w hw
      exact hz hw
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem chartTestFlux_apply (g : SmoothRiemannianMetric I M) (a : M) {Ω : Opens E}
    (ht : (Ω : Set E) ⊆ (extChartAt I a).target) (φ : 𝓓(Ω, ℝ)) (i : Fin (Module.finrank ℝ E))
    (z : E) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let x := (extChartAt I a).symm z
    chartTestFlux g a ht φ i z = chartVolumeDensity (I := I) a x *
      ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := I) a x i j *
        fderiv ℝ (φ : E → ℝ) z (Module.finBasis ℝ E j) := rfl

end DifferentialGeometry.Geometry.Operator

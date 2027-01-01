import Continuation.SignatureCoordinateDivergence.Flux
import Continuation.SignatureDensityDivergence.WeightedDivergence

/-! The scalar Laplacian of a compact chart test in divergence form. -/
noncomputable section
open Bundle Filter Set TopologicalSpace Smoothability DifferentialGeometry
open DifferentialGeometry.Geometry.Connection TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology Distributions
namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- On its actual model open, the native scalar Laplacian of the compactly supported pulled-back
test, times the original volume density, is the coordinate divergence of J times inverse Gram
times the ordinary model differential. -/
theorem chartVolumeDensity_mul_laplacian_chartTestPullback
    (g : SmoothRiemannianMetric I M) (a : M) {Ω : Opens E}
    (ht : (Ω : Set E) ⊆ (extChartAt I a).target)
    (φ : 𝓓(Ω, ℝ)) {y : E} (hy : y ∈ Ω) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let χ := extChartAt I a
    let b := Module.finBasis ℝ E
    let J := fun z : E => chartVolumeDensity (I := I) a (χ.symm z)
    let A := fun z : E => Riemannian.Tensor.chartInvGramMatrix (I := I) a (χ.symm z)
    J y * laplacian (LeviCivita g) g (chartTestPullback a ht φ) (χ.symm y) =
      ∑ i, fderiv ℝ (fun z => J z * ∑ j, A z i j * fderiv ℝ (φ : E → ℝ) z (b j)) y (b i) := by
  classical
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let χ := extChartAt I a
  let x := χ.symm y
  let e := trivializationAt E (TangentSpace I) a
  let b := Module.finBasis ℝ E
  let δ := chartVolumeDensity (I := I) a
  let ψ := chartTestPullback a ht φ
  let Y := gradientFun g (ψ : M → ℝ)
  have hx : x ∈ e.baseSet := by
    simpa only [e, χ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      χ.map_target (ht hy)
  have hi : I.IsInteriorPoint x := chartTest_interior a ht hy
  have hxy : χ x = y := χ.right_inv (ht hy)
  have hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun z => TotalSpace.mk' E z (Y z)) x :=
    (gradientFun_smooth g ψ.contMDiff).mdifferentiableAt (by simp)
  have hdiv : laplacian (LeviCivita g) g ψ x = TauCeti.Manifold.divergence I Y x := by
    change LinearMap.trace ℝ (TangentSpace I x) (LeviCivita g Y x).toLinearMap = _
    rw [LeviCivita_eq_current_on_differentiable g Y x hY]
    rfl
  let q := fun (i : Fin (Module.finrank ℝ E)) (z : M) => δ z * e.localFrameCoeff I b i z (Y z)
  have hδ : MDifferentiableAt I 𝓘(ℝ) δ x :=
    ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) a).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hq (i) : MDifferentiableAt I 𝓘(ℝ) (q i) x :=
    hδ.mul (mdifferentiableAt_localFrameCoeff b hx hY i)
  calc
    δ x * laplacian (LeviCivita g) g ψ x = δ x * TauCeti.Manifold.divergence I Y x :=
      congrArg (δ x * ·) hdiv
    _ = ∑ i, mvfderiv I (q i) x (e.localFrame b i x) :=
      chartVolumeDensity_mul_divergence a x hx Y hY
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have hm := mvfderiv_localFrame_eq_fderiv_chart b a x hx hi (q i) (hq i) i
      change mvfderiv I (q i) x (e.localFrame b i x) =
        fderiv ℝ (q i ∘ χ.symm) (χ x) (b i) at hm
      rw [hxy] at hm
      refine hm.trans (congrArg (fun L : E →L[ℝ] ℝ => L (b i)) ?_)
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [Ω.isOpen.mem_nhds hy] with z hz
      exact congrArg (δ (χ.symm z) * ·) (chartTestPullback_gradient_coeff g a ht φ hz i)

end DifferentialGeometry.Geometry.Operator

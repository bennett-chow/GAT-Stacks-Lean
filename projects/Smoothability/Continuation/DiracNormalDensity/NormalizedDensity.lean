import Continuation.DiracNormalDensity.SliceDensity

/-! Normalize the actual parametric metric density by its actual center value. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M)

/-- The actual density relative to its value at the original parameter origin. -/
def normalizedParamDensity (Ψ : E → M) (v : E) : ℝ :=
  paramDensity g Ψ v / paramDensity g Ψ 0

@[simp] theorem normalizedParamDensity_apply (Ψ : E → M) (v : E) :
    normalizedParamDensity g Ψ v = paramDensity g Ψ v / paramDensity g Ψ 0 := rfl

/-- Center normalization uses the actual nonzero density, without assigning it a new value. -/
theorem normalizedParamDensity_zero (Ψ : E → M) (h₀ : paramDensity g Ψ 0 ≠ 0) :
    normalizedParamDensity g Ψ 0 = 1 := div_self h₀

/-- The normalized density remains positive where both original densities are positive. -/
theorem normalizedParamDensity_pos (Ψ : E → M) {v : E}
    (hv : 0 < paramDensity g Ψ v) (h₀ : 0 < paramDensity g Ψ 0) :
    0 < normalizedParamDensity g Ψ v := div_pos hv h₀

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
  (e : OpenPartialHomeomorph (P × E) (P × M))
  (hbase : ∀ p ∈ e.source, (e p).1 = p.1)
  (he : ContMDiffOn (IP.prod 𝓘(ℝ, E)) (IP.prod I) ∞ e e.source)
  (hinv : ContMDiffOn (IP.prod I) (IP.prod 𝓘(ℝ, E)) ∞ e.symm e.target)
  (hzero : MapsTo (fun p : P × E => (p.1, (0 : E))) e.source e.source)
include hbase he hinv hzero

/-- On a source containing the corresponding origins, the normalized density is jointly smooth. -/
theorem contMDiffOn_normalizedParamDensity_slice :
    ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : P × E => normalizedParamDensity g (fun v => (e (p.1, v)).2) p.2) e.source := by
  have hJ := contMDiffOn_paramDensity_slice g e hbase he hinv
  have hJ₀ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : P × E => paramDensity g (fun v => (e (p.1, v)).2) 0) e.source :=
    hJ.comp (contMDiff_fst.prodMk contMDiff_const).contMDiffOn hzero
  exact hJ.div₀ hJ₀ (fun p hp => (paramDensity_slice_pos g e hbase he hinv (hzero hp)).ne')

end DifferentialGeometry.Integral.Measure

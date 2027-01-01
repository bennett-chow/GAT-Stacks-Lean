import Continuation.SignatureChartEllipticity.Compact
import Continuation.SignatureCoordinateDivergence.Flux

/-! Positivity and smoothness of the native volume-weighted inverse chart metric. -/
noncomputable section
open Bundle Set TopologicalSpace Filter Riemannian.Tensor TauCeti TauCeti.PDE DifferentialGeometry
open scoped ContDiff Manifold Matrix Topology
namespace Smoothability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The coefficient of the original bilinear energy in the chosen chart frame. -/
def weightedInverseChartMetric (g : SmoothRiemannianMetric I M) (a : M) (y : E) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let x := (extChartAt I a).symm y
  chartVolumeDensity (I := I) a x • chartInvGramMatrix (I := I) a x

theorem weightedInverseChartMetric_posDef (g : SmoothRiemannianMetric I M) (a : M)
    {y : E} (hy : y ∈ (extChartAt I a).target) : (weightedInverseChartMetric g a y).PosDef := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hx : (extChartAt I a).symm y ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I a).map_target hy
  exact (posDef_chartGramMatrix (I := I) a hx).inv.smul (chartVolumeDensity_pos (I := I) a hx)

theorem contDiffOn_weightedInverseChartMetric_entry (g : SmoothRiemannianMetric I M) (a : M)
    {Ω : Opens E} (ht : (Ω : Set E) ⊆ (extChartAt I a).target)
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun y => weightedInverseChartMetric g a y i j) Ω := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let χ := extChartAt I a
  let e := trivializationAt E (TangentSpace I) a
  intro y hy
  have hx : χ.symm y ∈ e.baseSet := by
    simpa only [e, χ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      χ.map_target (ht hy)
  have hχ := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) a) y (ht hy)).contMDiffAt
    (Filter.mem_of_superset (Ω.isOpen.mem_nhds hy) ht)
  have hJ := (((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) a).contMDiffAt
    (e.open_baseSet.mem_nhds hx)).comp y hχ).contDiffAt
  have hG := (((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) a i j).contMDiffAt
    (e.open_baseSet.mem_nhds hx)).comp y hχ).contDiffAt
  exact (hJ.mul hG).contDiffWithinAt

/-- Uniform lower and upper bounds for the native principal coefficient on every compact
subset of the true chart patch, after any fixed injective change of coefficient directions. -/
theorem exists_uniformlyEllipticOn_weightedInverseChartMetric
    (g : SmoothRiemannianMetric I M) (a : M) {Ω : Opens E}
    (ht : (Ω : Set E) ⊆ (extChartAt I a).target) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix (Fin (Module.finrank ℝ E)) ι ℝ)
    (hC : Function.Injective C.mulVec) :
    ∃ l L : ℝ, UniformlyEllipticOn K (fun y => Cᴴ * weightedInverseChartMetric g a y * C) l L := by
  apply exists_uniformlyEllipticOn_of_posDef_compact hK
  · have hA : ContinuousOn (weightedInverseChartMetric g a) K :=
      continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
        ((contDiffOn_weightedInverseChartMetric_entry g a ht i j).continuousOn.mono hKΩ)
    exact ((continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const).comp_continuousOn hA
  · exact fun y hy =>
      (weightedInverseChartMetric_posDef g a (ht (hKΩ hy))).conjTranspose_mul_mul_same hC

end Smoothability

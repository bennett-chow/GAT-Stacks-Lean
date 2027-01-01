/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace.
-/
import ScalarFrame
import ScalarLevi
import ScalarPullback

/-! # The proper-time metric supplies the compact chart tests

Use the inverse chart differential in each tangent slot. A real
orthonormal basis of the model supplies both Gram determinants and
the trace used to bound the speed.
-/

open Bundle Manifold ComplexManifold Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold Topology

noncomputable section
namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
private local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := M)
local notation "Sc" => C^∞⟮II, M; ℝ⟯
local notation "b₀" => stdOrthonormalBasis ℝ E

def initialChartMetric (g : SmoothRiemannianMetric II M) (x : M) (v y : E) : ℝ :=
  pullbackMetricCoefficients g (chartAt E x).symm y v v

def initialChartGram (g : SmoothRiemannianMetric II M) (x : M) (y : E) :=
  scalarGram (b₀).toBasis (pullbackMetricCoefficients g (chartAt E x).symm y)

def initialChartMass (g : SmoothRiemannianMetric II M) (x : M) (y : E) : ℝ :=
  ∑ _i : Fin (Module.finrank ℂ E), (initialChartGram g x y).det ^ ((Module.finrank ℝ E : ℝ)⁻¹)

def initialChartDensity (h : SmoothRiemannianMetric II M) (R : M → ℝ) (x : M) (y : E) : ℝ :=
  Real.sqrt (initialChartGram h x y).det * R ((chartAt E x).symm y)

def initialChartBackground (A : DifferentialForm II M 2) (x : M) (y : E) : ℝ :=
  ∑ i, 2 * scalarChartDiagonal A x (b₀ i) y

omit [FiniteDimensional ℂ E] in
theorem initial_metric_continuous (g : SmoothRiemannianMetric II M) (x : M) (v : E) :
    ContinuousOn (initialChartMetric g x v) (chartAt E x).target := by
  have hc := IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) x
  have hG := (native_disc_pullback_metric g _ hc).2.1.continuousOn
  exact (hG.clm_apply continuousOn_const).clm_apply continuousOn_const

theorem initial_mass_continuous (g : SmoothRiemannianMetric II M) (x : M) :
    ContinuousOn (initialChartMass g x) (chartAt E x).target := by
  have hc := IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) x
  have hd := scalar_gram_continuous (b₀).toBasis g hc
  exact continuousOn_finsetSum Finset.univ fun _ _ =>
    hd.rpow_const (fun _ _ => Or.inr (by positivity))

theorem initial_density_regular (h : SmoothRiemannianMetric II M) (x : M) {R : M → ℝ}
    (hR : Continuous R) (hr : ∀ x, 0 < R x) :
    ContinuousOn (initialChartDensity h R x) (chartAt E x).target ∧
      ∀ y ∈ (chartAt E x).target, 0 < initialChartDensity h R x y := by
  have hc := IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) x
  have hd := scalar_gram_continuous (b₀).toBasis h hc
  refine ⟨hd.sqrt.mul (hR.comp_continuousOn (chartAt E x).continuousOn_symm), ?_⟩
  intro y hy
  exact mul_pos (Real.sqrt_pos.mpr (scalar_gram_posDef (b₀).toBasis h hc hy).det_pos) (hr _)

theorem initial_background_continuous (A : DifferentialForm II M 2) (x : M) :
    ContinuousOn (initialChartBackground A x) (chartAt E x).target :=
  continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_const.mul (scalar_chart_diagonal_continuous A x (b₀ i))

/-- The ordinary second derivatives in the pairing against the initial current.
Use the actual chart representative, even when its extension off the chart
differs from the supplied smooth function. -/
theorem initial_plane_entry {g : SmoothRiemannianMetric II M} {A χ : DifferentialForm II M 2}
    {t : ℝ} {f : Sc} (hg : CanonicalKahler.Hermitian g)
    (he : canonicalFundamentalForm g = A + t • χ + manifoldDdc J f f.contMDiff)
    (x : M) (v : E) {y : E} (hy : y ∈ (chartAt E x).target)
    {F : E → ℝ} (hF : F =ᶠ[𝓝 y] (⇑f ∘ (chartAt E x).symm)) :
    2 * (initialChartMetric g x v y - scalarChartDiagonal A x v y) =
      fderiv ℝ (fderiv ℝ F) y v v +
        fderiv ℝ (fderiv ℝ F) y (Complex.I • v) (Complex.I • v) +
          t * (2 * scalarChartDiagonal χ x v y) := by
  have hc := IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) x
  exact scalar_actual_coefficient hg he (contMDiffAt_symm_of_mem_maximalAtlas hc hy) hF v

variable [T2Space M] [SigmaCompactSpace M]

/-- Use equal positive factors of the real Gram determinant. Their sum
is bounded by half the real trace, with no choice of eigenvectors. -/
theorem initial_mass_speed (h g : SmoothRiemannianMetric II M) (A : DifferentialForm II M 2)
    (x : M) {y : E} (hy : y ∈ (chartAt E x).target)
    (hn : 0 < Module.finrank ℂ E) {R : M → ℝ} (hr : ∀ z, 0 < R z) :
    (∃ e : Fin (Module.finrank ℂ E) → ℝ, (∀ i, 0 < e i) ∧
      initialChartMass g x y = ∑ i, e i ∧
        2 * Real.log (riemannianVolumeDensity h g ((chartAt E x).symm y) /
          R ((chartAt E x).symm y)) = 2 * Real.log ((∏ i, e i) / initialChartDensity h R x y)) ∧
    4 * initialChartMass g x y ≤ initialChartBackground A x y +
      ∑ i, 2 * (initialChartMetric g x (b₀ i) y - scalarChartDiagonal A x (b₀ i) y) := by
  have hc := IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) x
  obtain ⟨_, hp, he, hl⟩ := scalar_frame_speed (b₀).toBasis h g hc hy hn (R := R) (hr _)
  refine ⟨⟨_, hp, rfl, he⟩, ?_⟩
  have hm : 2 * initialChartMass g x y ≤ ∑ i, initialChartMetric g x (b₀ i) y := hl
  unfold initialChartBackground
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ 2 * ∑ i, initialChartMetric g x (b₀ i) y := by linarith only [hm]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring

end MMPCheck
end

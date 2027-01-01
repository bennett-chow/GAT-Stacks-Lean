/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.BoundRadiusScaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

/-!
# Bamler two-sided curvature radius (ER-REG-curvature-radius)

Bamler arXiv:2008.07093v3 Definition10.1 and integrated iteration136
def:curvature-radius. Actual intrinsic curvature and canonical parabolic flow.
Compactness supplies uniform positivity; no kernel existence or pseudolocality
is assumed or constructed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Topology ENNReal ContDiff Manifold
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

/-- The actual two-sided curvature condition on fixed spatial worldlines.
The spatial ball uses the reference-time metric; the time window is intersected with `D`. -/
abbrev IsCurvatureRadius (S : SolutionOn (I := I) (M := M) D) (x : M) (t r : ℝ) : Prop :=
  IsParabolicBoundRadius (fun s => riemannianEDistOf (S.base.metric s))
    (fun s y => Real.sqrt (normSq0S (S.base.metric s) y 4 (S.base.rm04 s y)))
    D.carrier x t r

/-- Bamler's extended curvature radius, using the actual intrinsic Riemann tensor. -/
def curvatureRadius (S : SolutionOn (I := I) (M := M) D) (x : M) (t : ℝ) : ℝ≥0∞ :=
  parabolicBoundRadius (fun s => riemannianEDistOf (S.base.metric s))
    (fun s y => Real.sqrt (normSq0S (S.base.metric s) y 4 (S.base.rm04 s y)))
    D.carrier x t

/-- Positive intrinsic curvature at the reference point forces a finite radius. -/
theorem curvatureRadius_ne_top_of_pos (S : SolutionOn (I := I) (M := M) D)
    {t : ℝ} (ht : t ∈ D.carrier) (x : M)
    (hRm : 0 < Real.sqrt (normSq0S (S.base.metric t) x 4 (S.base.rm04 t x))) :
    curvatureRadius S x t ≠ ⊤ :=
  parabolicBoundRadius_ne_top_of_pos ht (riemannianEDistOf_self (S.base.metric t) x) hRm

/-- Every positive radius strictly below the true curvature radius is admissible. -/
theorem isCurvatureRadius_of_lt (S : SolutionOn (I := I) (M := M) D)
    {x : M} {t r : ℝ} (hr : 0 < r) (h : ENNReal.ofReal r < curvatureRadius S x t) :
    IsCurvatureRadius S x t r := isParabolicBoundRadius_of_lt hr h

/-- A uniform positive admissible radius on any compact set of times in the actual domain. -/
theorem exists_uniform_curvatureRadius [CompactSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : Set ℝ} (hK : IsCompact K) (hKD : K ⊆ D.carrier) :
    ∃ r > 0, ∀ t ∈ K, ∀ x, IsCurvatureRadius S x t r :=
  exists_uniform_parabolicBoundRadius hS.continuousOn_riemannNorm hK hKD

/-- Positive curvature radius at every supplied time, including time endpoints. -/
theorem curvatureRadius_pos [CompactSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.carrier) (x : M) : 0 < curvatureRadius S x t :=
  parabolicBoundRadius_pos_of_continuous hS.continuousOn_riemannNorm ht x

/-- A finite curvature radius is itself admissible on the exact intersected closed time window. -/
theorem isCurvatureRadius_toReal [CompactSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hD : D.carrier.OrdConnected) {t : ℝ} (ht : t ∈ D.carrier) (x : M)
    (hf : curvatureRadius S x t ≠ ⊤) :
    IsCurvatureRadius S x t (curvatureRadius S x t).toReal :=
  isParabolicBoundRadius_toReal hD ht hS.continuousOn_riemannNorm_time
    (curvatureRadius_pos S hS ht x) hf

/-- Flatness on the supplied time domain gives infinite radius, including on noncompact spaces. -/
theorem curvatureRadius_eq_top_of_flat (S : SolutionOn (I := I) (M := M) D)
    (hflat : ∀ s ∈ D.carrier, ∀ y, S.base.rm04 s y = 0) (x : M) (t : ℝ) :
    curvatureRadius S x t = ⊤ := by
  apply parabolicBoundRadius_eq_top_iff.mpr
  intro r hr
  refine ⟨hr,?_⟩
  intro s hs _ y _
  dsimp only
  rw [hflat s hs y]
  have hz : normSq0S (S.base.metric s) y 4 0 = 0 :=
    ((tensor0SMetricData (S.base.metric s) y 4).inner_self_eq_zero_iff 0).2 rfl
  rw [hz,Real.sqrt_zero]
  exact sq_nonneg _

/-- The canonical parabolic rescaling bijects admissible radii with their length-scaled values. -/
theorem isCurvatureRadius_parabolicSolution_iff
    (S : SolutionOn (I := I) (M := M) D) (τ c : ℝ) (hc : 0 < c)
    (hτ : τ ∈ D.carrier) (t : ℝ) (x : M) (r : ℝ) :
    IsCurvatureRadius (parabolicSolution S τ c hc hτ) x t (Real.sqrt c*r) ↔
      IsCurvatureRadius S x (parabolicTime τ c t) r := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsManifold I 1 M := inferInstance
  have hscale := isParabolicBoundRadius_rescale_iff
    (fun s => riemannianEDistOf (S.base.metric s))
    (fun s y => Real.sqrt (normSq0S (S.base.metric s) y 4 (S.base.rm04 s y)))
    D.carrier x τ t (Real.sqrt c) r (Real.sqrt_pos.mpr hc)
  rw [Real.sq_sqrt hc.le] at hscale
  unfold IsCurvatureRadius
  simp only [parabolicTime]
  rw [← hscale]
  apply Iff.of_eq
  congr 1
  · funext s y z
    exact edistOf_scale c hc (S.base.metric (parabolicTime τ c s)) y z
  · funext s y
    rw [parabolicRmNormSq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr hc.le)]
    simp only [div_eq_mul_inv,mul_comm,parabolicTime]

/-- Exact length scaling for the actual canonical parabolically rescaled flow.
Both finite and infinite curvature radii are included. -/
theorem curvatureRadius_parabolicSolution
    (S : SolutionOn (I := I) (M := M) D) (τ c : ℝ) (hc : 0 < c)
    (hτ : τ ∈ D.carrier) (t : ℝ) (x : M) :
    curvatureRadius (parabolicSolution S τ c hc hτ) x t =
      ENNReal.ofReal (Real.sqrt c) * curvatureRadius S x (parabolicTime τ c t) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsManifold I 1 M := inferInstance
  have hscale := parabolicBoundRadius_rescale
    (fun s => riemannianEDistOf (S.base.metric s))
    (fun s y => Real.sqrt (normSq0S (S.base.metric s) y 4 (S.base.rm04 s y)))
    D.carrier x τ t (Real.sqrt c) (Real.sqrt_pos.mpr hc)
  rw [Real.sq_sqrt hc.le] at hscale
  unfold curvatureRadius
  simp only [parabolicTime]
  rw [← hscale]
  congr 1
  · funext s y z
    exact edistOf_scale c hc (S.base.metric (parabolicTime τ c s)) y z
  · funext s y
    rw [parabolicRmNormSq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr hc.le)]
    simp only [div_eq_mul_inv,mul_comm,parabolicTime]

end DifferentialGeometry.PDE.RicciFlow

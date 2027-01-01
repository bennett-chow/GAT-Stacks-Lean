/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Flow.Speed
import RicciFlow.Geometry.Measure.CompactFlowVolume
import RicciFlow.Geometry.Measure.LocalSmoothTestExt
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-! Local volume conservation for the actual compact flow is proved from a
speed bound and divergence zero on an outer ball. The speed estimate supplies
backward trajectory containment, so the target inner-ball measure equality
requires no assumed flow-invariance or volume-preservation property. -/

noncomputable section
namespace RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open MeasureTheory Filter Bundle Manifold Set
open scoped Topology Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A compact smooth field whose divergence vanishes on the outer ball
preserves compact smooth tests on the inner ball for the derived buffered
time interval. The speed bound proves the needed backward containment. -/
theorem integral_comp_compactFlow_eq_of_divergence_eq_zero_on_ball
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hX : HasCompactSupport X)
    (o : M) {r R L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T)
    (hbuffer : L * T ≤ R - r)
    (hbound : ∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ L)
    (hdiv : ∀ x ∈ riemannianBallOf g o R, divergenceG g X x = 0)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ riemannianBallOf g o r) {t : ℝ} (ht : |t| < T) :
    let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
    (∫ x, f (curveAt (fun y => X y) hc x t) ∂riemannianVolumeMeasure I M g) =
      ∫ x, f x ∂riemannianVolumeMeasure I M g := by
  dsimp only
  let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
  let Φ := fun s x => curveAt (fun y => X y) hc x s
  let F := fun s => ∫ x, f (Φ s x) ∂riemannianVolumeMeasure I M g
  have hd (s : ℝ) (hs : s ∈ Ioo (-T) T) : HasDerivAt F 0 s := by
    have hv := hasDerivAt_integral_comp_compactFlow g X hX hf hfc s
    have heq : (∫ x, f (Φ s x) * divergenceG g X x ∂riemannianVolumeMeasure I M g) = 0 := by
      apply integral_eq_zero_of_ae
      apply Eventually.of_forall
      intro x
      change f (Φ s x) * divergenceG g X x = 0
      by_cases hx : f (Φ s x) = 0
      · rw [hx, zero_mul]
      have hmem := hfs (subset_tsupport f (Function.mem_support.mpr hx))
      have htravel := curveAt_mem_riemannianBallOf g X hc hL hbound hmem
        (t := -s) ((mul_le_mul_of_nonneg_left
          (by simpa only [abs_neg] using (abs_lt.mpr hs).le) hL).trans hbuffer)
      have hinv : Φ (-s) (Φ s x) = x :=
        (curveAtDiffeomorph (fun y => X y) X.contMDiff hc s).symm_apply_apply x
      change Φ (-s) (Φ s x) ∈ riemannianBallOf g o R at htravel
      rw [hinv] at htravel
      rw [hdiv x htravel, mul_zero]
    change HasDerivAt F (-(∫ x, f (Φ s x) * divergenceG g X x
      ∂riemannianVolumeMeasure I M g)) s at hv
    simpa only [heq, neg_zero] using hv
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) (abs_lt.mp ht)
    (show (0 : ℝ) ∈ Ioo (-T) T from ⟨by linarith, hT⟩)
  simpa only [F, Φ, curveAt_zero] using he

/-- On the inner ball, the actual pushforward measure equals the original
Riemannian volume throughout the buffered local divergence-free time interval. -/
theorem map_compactFlow_restrict_ball_of_divergence_eq_zero_on_ball
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hX : HasCompactSupport X)
    (o : M) {r R L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T)
    (hbuffer : L * T ≤ R - r)
    (hbound : ∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ L)
    (hdiv : ∀ x ∈ riemannianBallOf g o R, divergenceG g X x = 0)
    {t : ℝ} (ht : |t| < T) :
    let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
    (Measure.map (fun x => curveAt (fun y => X y) hc x t)
      (riemannianVolumeMeasure I M g)).restrict (riemannianBallOf g o r) =
      (riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o r) := by
  dsimp only
  let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
  let Φ := curveAtDiffeomorph (fun y => X y) X.contMDiff hc t
  let μ := riemannianVolumeMeasure I M g
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.Regular := inferInstance
  let : (Measure.map Φ μ).Regular := Measure.Regular.map Φ.toHomeomorph
  change (Measure.map Φ μ).restrict _ = μ.restrict _
  apply restrict_eq_of_integral_smooth_compact_eq_on (I := I)
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const)
  intro f hf hfc hfs
  rw [integral_map Φ.continuous.aemeasurable hf.continuous.aestronglyMeasurable]
  exact integral_comp_compactFlow_eq_of_divergence_eq_zero_on_ball
    g X hX o hL hT hbuffer hbound hdiv hf hfc hfs ht
end RicciFlow.Geometry

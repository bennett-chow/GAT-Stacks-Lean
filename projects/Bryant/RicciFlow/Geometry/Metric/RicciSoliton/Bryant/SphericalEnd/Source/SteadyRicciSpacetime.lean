/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyScalarDissipation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SpacetimeMomentRecovery

/-! # Vanishing spacetime Ricci energy in the physical blowdown regime -/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler Topology
open scoped ENNReal NNReal ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates M G} {d : Iio (0 : ℝ) → M → M → ℝ≥0∞}

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Twice the intrinsic squared Ricci norm is a smooth scalar on a steady soliton. -/
theorem smooth_steady_ricci_dissipation (hs : gradientRicciSoliton g (-f) 0) :
    ContMDiff I₄ 𝓘(ℝ) ∞ (fun x => 2 * normSq0S g x 2 (metricRicciAt g x)) := by
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g,metricScalar_smooth g⟩
  let U := fun x => 2 * normSq0S g x 2 (metricRicciAt g x)
  change ContMDiff _ _ _ U
  have heq : U = fun x => -weightedLaplacian g (-f) R x := by
    funext x
    have hh := gradientRicciSoliton_weightedLaplacian_scalar hs x
    change weightedLaplacian g (-f) R x = _ at hh
    rw [hh,zero_mul,zero_sub,neg_neg]
  rw [heq]
  exact (weightedLaplacian_contMDiff g (-f) R).neg

/-- Full integrated squared Ricci curvature of the genuine source rows,
uniformly in the terminal point and the length of the strict-past interval. -/
theorem _root_.BryantBlueprint.SmoothCylindricalModel.lintegral_ricci_dissipation_le
    (S : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x + g.inner x (gradFun g f x) (gradientFun g u x)))
    (r : Iio (0 : ℝ)) (q : M) {a b : ℝ} (hab : a ≤ b) (hb : b < r) :
    (∫⁻ s in Ioc a b, pastExtendedMean e r q
      (fun x => 2 * normSq0S g x 2 (metricRicciAt g x)) s) ≤ ENNReal.ofReal (2 / ((r : ℝ)-b)) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  let U := fun x => 2 * normSq0S g x 2 (metricRicciAt g x)
  have hU : ContMDiff I₄ 𝓘(ℝ) ∞ U := smooth_steady_ricci_dissipation S.steady
  have h0 (x : M) : 0 ≤ U x := mul_nonneg (by norm_num) (normSq0S_nonneg _ _ _ _)
  apply lintegral_pastExtendedMean_le_of_compact_tests e r q hab hb U
  intro n
  obtain ⟨L,hL,hKL,_⟩ := exists_compact_between (isCompact_compactCovering M n) isOpen_univ
    (subset_univ _)
  obtain ⟨φ,hzero,hone,h01⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) I₄
    isOpen_interior.isClosed_compl (isCompact_compactCovering M n).isClosed
    (disjoint_left.mpr fun _ hx hxK => hx (hKL hxK))
  have hs : HasCompactSupport (φ : M → ℝ) := HasCompactSupport.intro' hL hL.isClosed
    (fun _ hx => hzero (fun h => hx (interior_subset h)))
  let w : C^∞⟮I₄, M; ℝ⟯ := ⟨fun x => φ x * U x,φ.contMDiff.mul hU⟩
  have hw (x : M) : 0 ≤ w x := mul_nonneg (h01 x).1 (h0 x)
  have hwr (x : M) : w x ≤ U x := mul_le_of_le_one_left (h0 x) (h01 x).2
  refine ⟨w,w.contMDiff.continuous,hs.mul_right,hw,fun y hy => ?_,
    continuousOn_pastTestMean e r q w hb
      (he.continuous_integral_backwardProbabilityIn r q w.contMDiff hs.mul_right hw
        w.contMDiff.continuous),
    S.integral_ricci_dissipation_test_le he w hs.mul_right hw hwr r q hab hb⟩
  change φ y * U y = _
  rw [hone hy]
  exact one_mul _

/-- The elapsed-time bound gives vanishing along every scale sequence and
every moving pole whenever the entire physical interval recedes into the past. -/
theorem _root_.BryantBlueprint.SmoothCylindricalModel.tendsto_ricci_dissipation_zero
    (S : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x + g.inner x (gradFun g f x) (gradientFun g u x)))
    {ι : Type*} {l : Filter ι} (r : ι → Iio (0 : ℝ)) (q : ι → M) (a b : ι → ℝ)
    (hab : ∀ᶠ i in l, a i ≤ b i) (hb : ∀ᶠ i in l, b i < r i)
    (ht : Tendsto (fun i => (r i : ℝ) - b i) l atTop) :
    Tendsto (fun i => ∫⁻ s in Ioc (a i) (b i), pastExtendedMean e (r i) (q i)
      (fun x => 2 * normSq0S g x 2 (metricRicciAt g x)) s) l (𝓝 0) := by
  apply tendsto_zero_of_reciprocal_time_bound ht
  filter_upwards [hab,hb] with i ha hb'
  exact S.lintegral_ricci_dissipation_le he _ _ ha hb'

end BryantBlueprint.SphericalEnd

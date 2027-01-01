/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticHeatComparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.HeatPresentation

/-! # Minimality of a bounded ordinary heat evolution on the complete static source

For nonnegative initial data the difference between its kernel evolution and
a nonnegative competitor is bounded above. A comparison using distance
cutoffs therefore applies without an upper bound on the competitor.
-/
open Set Filter MeasureTheory Bamler MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.PDE.RicciFlow
open scoped ENNReal Topology ContDiff Manifold
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [ConnectedSpace M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
  (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
  (hric : ∀ x (v w : TangentSpace I x), ricciTensor g x v w = 0)
local notation "Lap" => laplacian (LeviCivita g) g

include hg hric in
/-- A uniform upper bound on the difference gives heat comparison on any real slab. -/
theorem le_of_bounded_above_heat_difference {a b : ℝ} (hab : a < b) {φ : M → ℝ}
    {u v : ℝ → M → ℝ} (hu : HeatSolutionOn (ContMDiff I 𝓘(ℝ, ℝ) ∞) (fun _ => Lap) a b φ u)
    (hv : HeatSolutionOn (ContMDiff I 𝓘(ℝ, ℝ) ∞) (fun _ => Lap) a b φ v)
    (B : ℝ) (hB : ∀ r ∈ Icc a b, ∀ x, u r x - v r x ≤ B) :
    ∀ r ∈ Icc a b, ∀ x, u r x ≤ v r x := by
  let T := b - a
  let D := RealTimeInterval.ancient (T + 1)
  let G := flowG (SolutionOn.const g D)
  let q := fun r x => u (r + a) x - v (r + a) x
  have hT : 0 < T := sub_pos.mpr hab
  have hm : MapsTo (fun r : ℝ => r + a) (Icc 0 T) (Icc a b) :=
    fun r hr => ⟨by linarith [hr.1], by dsimp [T] at hr; linarith [hr.2]⟩
  have hmap' (r : ℝ) (hr : r ∈ Ioc 0 T) : r + a ∈ Ioc a b :=
    ⟨lt_add_of_pos_left _ hr.1, (hm ⟨hr.1.le, hr.2⟩).2⟩
  have ht (r : ℝ) (hr : r ∈ Ioc 0 T) (x : M) :
      HasDerivWithinAt (fun y => q y x) (Lap (u (r + a)) x - Lap (v (r + a)) x) (Icc 0 T) r := by
    have hh := (((hu.2.2 _ (hmap' r hr)).2 x).sub ((hv.2.2 _ (hmap' r hr)).2 x)).comp r
      ((hasDerivAt_id r).add_const a).hasDerivWithinAt hm
    simpa only [Function.comp_def, Pi.sub_apply, id_eq, mul_one, q] using hh
  have hs (r : ℝ) (hr : r ∈ Ioc 0 T) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (q r) :=
    ((hu.2.2 _ (hmap' r hr)).1).sub ((hv.2.2 _ (hmap' r hr)).1)
  have hcont := (hu.1.sub hv.1).comp
    ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
    (show MapsTo (fun z : ℝ × M => (z.1 + a, z.2)) (Icc 0 T ×ˢ univ) (Icc a b ×ˢ univ)
      from fun z hz => ⟨hm hz.1, hz.2⟩)
  have H := Analysis.nonpositive_of_heat_subsolution_and_cutoffs G T hT q B hcont
    (fun r hr hpos x => (ht r ⟨hpos, hr.2⟩ x).differentiableWithinAt)
    (fun r hr hpos => hs r ⟨hpos, hr.2⟩)
    (fun x => by simp [q, hu.2.1, hv.2.1]) (fun r hr x => hB _ (hm hr) x) (by
      intro r hr hpos x
      have hh : r ∈ Ioc 0 T := ⟨hpos, hr.2⟩
      have hsu := (hu.2.2 _ (hmap' r hh)).1
      have hsv := (hv.2.2 _ (hmap' r hh)).1
      have htime := (ht r hh x).derivWithin (uniqueDiffOn_Icc hT r hr)
      unfold parabolicOperatorWithDrift heatOperatorWithDrift laplacianAt driftTerm
      rw [htime]
      change _ - (Lap (q r) x + g.inner x 0 (gradientFun g (q r) x)) ≤ 0
      simp only [q, map_zero, zero_apply, add_zero, laplacian_sub (LeviCivita g) g
        (fun y => hsu.mdifferentiableAt (x := y) (by simp))
        (fun y => hsv.mdifferentiableAt (x := y) (by simp))
        (gradientFun_mdiffAt g hsu x) (gradientFun_mdiffAt g hsv x), sub_self, le_refl])
    (fun x => nonempty_heatBarrierCutoffSequence_of_ricciFlat g hg hric hT
      (fun _ h => by simp [D]; linarith [h.2]) (fun _ h => by simp [D]; linarith [h.2]) x)
  intro r hr x
  have hr' : r - a ∈ Icc 0 T := ⟨sub_nonneg.mpr hr.1, sub_le_sub_right hr.2 a⟩
  simpa only [q, sub_add_cancel, sub_nonpos] using H (r - a) hr' x

include hg hric in
/-- For an actual probability kernel, a complete Ricci-flat ordinary heat
presentation follows from the spatial distance and the separate heat equation. -/
theorem geometricPresentation_of_ordinary_solves
    {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates M F)
    {d : Iio (0 : ℝ) → M → M → ℝ≥0∞} (hd : ∀ t x y, edist (e t x) (e t y) = d t x y)
    (hsol : ∀ (s t : Iio (0 : ℝ)), s < t → Icc (s : ℝ) t ⊆ Iio 0 → ∀ φ : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
        HeatSolutionOn (ContMDiff I 𝓘(ℝ, ℝ) ∞) (fun _ => Lap) s t φ (kernelEvolutionIn e s φ)) :
    IsGeometricPresentation e d (ContMDiff I 𝓘(ℝ, ℝ) ∞) (fun _ => Lap) := by
  refine ⟨hd, hsol, ?_⟩
  intro s t hst hJ φ hφ hK hn v hv hvpos
  obtain ⟨B,hB⟩ := (hK.isCompact_range hφ.continuous).exists_bound_of_continuousOn
    (f := id) continuous_id.continuousOn
  apply le_of_bounded_above_heat_difference g hg hric hst (hsol s t hst hJ φ hφ hK hn) hv B
  intro r hr x
  refine (sub_le_self _ (hvpos r hr x)).trans ((le_abs_self _).trans ?_)
  unfold kernelEvolutionIn
  split
  next h =>
    simpa only [← Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := F.kernel s ⟨r, h.1⟩ h.2 (e _ x))
        (f := fun y => φ ((e s).symm y)) (Eventually.of_forall fun y =>
          hB _ (mem_range_self ((e s).symm y)))
  next => exact hB _ (mem_range_self x)

end
end BryantBlueprint.SphericalEnd

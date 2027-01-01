/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.SphericalMeasure
import HarmonicMaps.MeasureTheory.SharpSphericalImage
import HarmonicMaps.MeasureTheory.SphericalImage
import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance

/-! # Sharp original-geodesic-ball parameter images

A finite original-distance Lipschitz bound places every nonempty image in
one component. Its actual ball-cover measure has the exact Haar-normalized
parameter-image bound, including zero dimension and arbitrary subsets.
This is not a recurrence relative to an old physical image.

Source: Chow--Jiang--Naber, Chapter2, c:spherical:riemannian_parameter_image,
working revision V198.
-/

noncomputable section
open Set Metric MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.Riemannian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private theorem riemannian_spherical_image_le_on_component
    (g : SmoothRiemannianMetric I M) (p : M)
    (μ : Measure V) [Measure.IsAddHaarMeasure μ]
    {S : Set V} {f : V → M} {K : ℝ≥0}
    (hcomponent : MapsTo f S (connectedComponentOpen (I := I) p))
    (hlip : ∀ x ∈ S, ∀ y ∈ S,
      riemannianEDistOf g (f x) (f y) ≤ ENNReal.ofReal ((K : ℝ) * dist x y)) :
    (⨆ (δ : ℝ) (_ : 0 < δ),
      ⨅ (J : Set ℕ) (x : J → M) (r : J → ℝ) (_ : ∀ i, 0 < r i)
        (_ : ∀ i, r i ≤ δ) (_ : f '' S ⊆ ⋃ i, riemannianBallOf g (x i) (r i)),
          ∑' i, ENNReal.ofReal (r i) ^ Module.finrank ℝ V) ≤
      (K : ℝ≥0∞) ^ Module.finrank ℝ V * (μ S / μ (ball (0 : V) 1)) := by
  classical
  obtain ⟨m, _htop, hm, _hball⟩ := exists_metricSpace_connectedComponentOpen g p
  let C := connectedComponentOpen (I := I) p
  let : MetricSpace C := m
  let : TopologicalSpace C := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : MeasurableSpace C := @borel C m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : @BorelSpace C m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (@borel C m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) := ⟨rfl⟩
  let F : V → C := fun x => if hx : f x ∈ C then ⟨f x, hx⟩
    else connectedComponentPoint (I := I) p
  have hF (x : V) (hx : x ∈ S) : (F x : M) = f x := by
    dsimp only [F]
    rw [dite_eq_left (show f x ∈ C from hcomponent hx)]
  have hFLip : LipschitzOnWith K F S := by
    intro x hx y hy
    change @edist C m.toEDist (F x) (F y) ≤ (K : ℝ≥0∞) * edist x y
    rw [hm, hF x hx, hF y hy]
    simpa only [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ← edist_dist] using hlip x hx y hy
  have himage : F '' S = (Subtype.val : C → M) ⁻¹' (f '' S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hF x hx).symm⟩
    · rintro ⟨x, hx, heq⟩
      refine ⟨x, hx, Subtype.ext ?_⟩
      exact (hF x hx).trans heq
  have hS : f '' S ⊆ C := by
    rintro _ ⟨x, hx, rfl⟩
    exact hcomponent hx
  have hmass := hFLip.sphericalHausdorffMeasure_image_le_div_addHaar_ball μ
  rw [himage] at hmass
  have heq := sphericalHausdorffMeasure_connectedComponent_apply
    g p m hm (Module.finrank ℝ V) (f '' S) hS
  exact heq ▸ hmass

/-- A map that is Lipschitz in the original Riemannian extended distance has
the sharp spherical parameter-image bound. The target may be disconnected or
incomplete; the source subset need not be measurable and its mass may be infinite.
The exponent is the actual source dimension, including zero. -/
theorem riemannian_spherical_image_le_of_edist_le
    (g : SmoothRiemannianMetric I M) (μ : Measure V) [Measure.IsAddHaarMeasure μ]
    {S : Set V} {f : V → M} {K : ℝ≥0}
    (hlip : ∀ x ∈ S, ∀ y ∈ S,
      riemannianEDistOf g (f x) (f y) ≤ ENNReal.ofReal ((K : ℝ) * dist x y)) :
    (⨆ (δ : ℝ) (_ : 0 < δ),
      ⨅ (J : Set ℕ) (x : J → M) (r : J → ℝ) (_ : ∀ i, 0 < r i)
        (_ : ∀ i, r i ≤ δ) (_ : f '' S ⊆ ⋃ i, riemannianBallOf g (x i) (r i)),
          ∑' i, ENNReal.ofReal (r i) ^ Module.finrank ℝ V) ≤
      (K : ℝ≥0∞) ^ Module.finrank ℝ V * (μ S / μ (ball (0 : V) 1)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact riemannian_spherical_image_le_on_component g (f 0) μ
      (fun _ hx => hx.elim) hlip
  apply riemannian_spherical_image_le_on_component g (f x₀) μ ?_ hlip
  intro x hx
  apply DifferentialGeometry.Geometry.Metric.edistOf_ball_subset_connCompOpen
    g (f x₀) ((K : ℝ) * dist x₀ x + 1)
  exact (hlip x₀ hx₀ x hx).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < (K : ℝ) * dist x₀ x + 1)).mpr
      (by linarith))

end DifferentialGeometry.Geometry.Riemannian

end

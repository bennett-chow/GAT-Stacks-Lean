/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeRankTwo
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeQuotientTriangle
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeTripleRound

/-! # Measured model comparisons on a fixed strict-past slab

The coarse classification retains the actual metric and distinguished
probabilities on the two models with a planar end. Each such model has
one fixed reference law on its normalized slice. For the proper spherical
quotients only the normalized metric is needed; their probability may vary
arbitrarily. These are inputs concerning geometric models on the limiting
slab, independent of the heat kernels of the approximating flows.
-/
open Set MeasureTheory Real Bamler MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped NNReal ENNReal Topology Manifold ContDiff BoundedContinuousFunction
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u v
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩

/-- Observe one unit of rescaled time strictly before the terminal pole. -/
abbrev triangleSlab : Set ℝ := Ioc (-2) (-1)

/-- Time integral of the scale-normalized three-distances test. -/
def windowSlabProbe (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (D : ℝ≥0) : ℝ :=
  ∫ t in triangleSlab,
    sliceTripleDistanceProbe Q (triangleWindowTest D) (roundSlabMultiplier (-1)) t

/-- A fixed measured reference containing a Euclidean half-plane. -/
structure MeasuredHalfPlaneModel where
  Space : Type v
  [metric : MetricSpace Space]
  [secondCountable : SecondCountableTopology Space]
  [measurable : MeasurableSpace Space]
  [borel : BorelSpace Space]
  probability : ProbabilityMeasure Space
  fullSupport : probability.toMeasure.support = univ
  plane : Euc 2 → Space
  plane_dist : ∀ u v : Euc 2, 0 ≤ u 0 → 0 ≤ v 0 → dist (plane u) (plane v) = dist u v

attribute [instance] MeasuredHalfPlaneModel.metric MeasuredHalfPlaneModel.secondCountable
  MeasuredHalfPlaneModel.measurable MeasuredHalfPlaneModel.borel

/-- Build the measured reference from its Riemannian cover and deck
coordinate action. For the product the cover has one sheet; for the
twisted cylinder the second sheet changes the first axial sign. -/
def MeasuredHalfPlaneModel.ofFoldedCover
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace (Euc 4) N] [IsManifold (𝓡 4) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 2) M) (h : SmoothRiemannianMetric (𝓡 4) N)
    (p : M × Euc 2 → N)
    (hp : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, Euc 2)) (𝓡 4) ∞ p)
    (hcover : IsCoveringMap p)
    (hpull : localPullMetric h p hp = g.prod (euclideanMetric (E := Euc 2)))
    (hf : ∀ z w, p z = p w → |z.2 0| = |w.2 0| ∧ z.2 1 = w.2 1) (x : M)
    {Z : Type v} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : N → Z) (he : ∀ x y, edist (e x) (e y) = riemannianEDistOf h x y)
    (μ : ProbabilityMeasure Z) (hs : μ.toMeasure.support = univ) : MeasuredHalfPlaneModel.{v} where
  Space := Z
  probability := μ
  fullSupport := hs
  plane v := e (p (x,v))
  plane_dist u v hu hv := by
    rw [dist_edist, he, folded_plane_cover_edist g h p hp hcover hpull hf x u v hu hv, ← dist_edist]

/-- All normalized measured slices on the slab have the indicated reference.
The correspondence retains the full sampling law as well as distances. -/
def HasNormalizedHalfPlaneSlices (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (R : MeasuredHalfPlaneModel.{v}) : Prop :=
  ∀ t ∈ triangleSlab, ∃ ht : t ∈ Q.times, ∃ e : Q.flow.Slice ⟨t, ht⟩ → R.Space,
    Measurable e ∧ (Q.conjugate.probability ⟨t, ht⟩).toMeasure.map e = R.probability ∧
    ∀ x y, roundSlabMultiplier (-1) t * dist x y = dist (e x) (e y)

/-- On a normalized spherical quotient slice the radius of the round
covering sphere is two. Only the metric appears in this model condition. -/
def HasNormalizedProperSpaceFormSlices (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) : Prop :=
  ∃ D : RoundSphereQuotient.{0,u} (Euc 4) 3, Nontrivial D.Γ ∧
    ∀ t ∈ triangleSlab, ∃ ht : t ∈ Q.times, ∃ e : Q.flow.Slice ⟨t, ht⟩ → D.Q × ℝ,
      ∀ x y, roundSlabMultiplier (-1) t * dist x y = (riemannianEDistOf
        (Metric.cylinderMetric (scaleMetric 4 (by norm_num) D.gQuot)) (e x) (e y)).toReal

/-- The alternatives for the BCDMZ nonflat classification on a normalized
negative slab; the two planar references are shared across all subsequences. -/
def HasClassifiedTriangleSlab (R₁ R₂ : MeasuredHalfPlaneModel.{v})
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) : Prop :=
  IsRoundShrinkingCylinder Q ∨ HasNormalizedProperSpaceFormSlices Q ∨
    HasNormalizedHalfPlaneSlices Q R₁ ∨ HasNormalizedHalfPlaneSlices Q R₂

theorem MeasuredHalfPlaneModel.window_pos (R : MeasuredHalfPlaneModel.{v}) (D : ℝ≥0) (hD : 0 < D) :
    0 < tripleDistanceProbe (triangleWindowTest D) 1 R.probability :=
  measured_halfPlane_triangleWindow_positive R.probability R.fullSupport D hD R.plane R.plane_dist

private theorem integral_one_slab_of_eqOn {f : ℝ → ℝ} {c : ℝ}
    (h : EqOn f (fun _ => c) triangleSlab) :
    IntegrableOn f triangleSlab ∧ (∫ t in triangleSlab, f t) = c := by
  constructor
  · exact (integrableOn_const measure_Ioc_lt_top.ne).congr_fun h.symm measurableSet_Ioc
  · rw [setIntegral_congr_fun measurableSet_Ioc h, setIntegral_const]
    norm_num [triangleSlab, Real.volume_real_Ioc_of_le]

theorem HasNormalizedHalfPlaneSlices.window {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {R : MeasuredHalfPlaneModel.{v}} (h : HasNormalizedHalfPlaneSlices Q R) (D : ℝ≥0) :
    IntegrableOn (sliceTripleDistanceProbe Q (triangleWindowTest D) (roundSlabMultiplier (-1)))
      triangleSlab ∧
    windowSlabProbe Q D = tripleDistanceProbe (triangleWindowTest D) 1 R.probability := by
  apply integral_one_slab_of_eqOn
  intro t ht
  obtain ⟨hu, e, he, hμ, hd⟩ := h t ht
  rw [sliceTripleDistanceProbe, dite_eq_left hu]
  rw [tripleProbe_eq_integral_of_marginal _ 1 R.probability
    (Q.conjugate.probability ⟨t,hu⟩) he hμ]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  simp only [tripleDistances, hd, one_mul]

theorem HasNormalizedProperSpaceFormSlices.window {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (h : HasNormalizedProperSpaceFormSlices Q) (D : ℝ≥0) (hD : π ≤ D) :
    IntegrableOn (sliceTripleDistanceProbe Q (triangleWindowTest D) (roundSlabMultiplier (-1)))
      triangleSlab ∧ windowSlabProbe Q D = 0 := by
  obtain ⟨A, hA, h⟩ := h
  let : Nontrivial A.Γ := hA
  let : ConnectedSpace RoundLink := Subtype.connectedSpace
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp : 1 < Module.finrank ℝ (Euc 4))) 0 (by norm_num : 0 ≤ (1 : ℝ)))
  let : CompactSpace A.Q := A.proj_surjective.compactSpace A.proj_smooth.continuous
  let : ConnectedSpace A.Q := A.proj_surjective.connectedSpace A.proj_smooth.continuous
  apply integral_one_slab_of_eqOn
  intro t ht
  obtain ⟨hu, e, hd⟩ := h t ht
  rw [sliceTripleDistanceProbe, dite_eq_left hu]
  apply measured_scaled_cylinder_triangleWindow_zero _ D _ _ e hd
  intro x y
  rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    show √(4 : ℝ) = 2 by norm_num]
  linarith [sphericalQuotient_length_le_right A x y]

/-- Radii of the two geometric test windows. -/
def smallTriangleWidth : ℝ≥0 := ⟨π, Real.pi_pos.le⟩
def largeTriangleWidth : ℝ≥0 := ⟨2 * π, by positivity⟩

theorem round_windowSlabProbe {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (h : IsRoundShrinkingCylinder Q) (D : ℝ≥0) :
    IntegrableOn (sliceTripleDistanceProbe Q (triangleWindowTest D) (roundSlabMultiplier (-1)))
      triangleSlab ∧ windowSlabProbe Q D =
      sliceTripleDistanceProbe Q (triangleWindowTest D) (fun _ => 1) (-1) := by
  have H := round_slabTripleDistanceProbe h (triangleWindowTest D)
    (by norm_num : (-2 : ℝ) ≤ -1) (by norm_num : (-1 : ℝ) < 0)
  exact ⟨H.1, by
    simpa only [windowSlabProbe, triangleSlab, show (-1 : ℝ) - -2 = 1 by norm_num, one_mul]
      using H.2⟩

theorem round_windowSlabProbe_values {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (h : IsRoundShrinkingCylinder Q) :
    0 < windowSlabProbe Q smallTriangleWidth ∧ windowSlabProbe Q largeTriangleWidth = 0 := by
  constructor
  · rw [(round_windowSlabProbe h _).2]
    obtain ⟨ht, hh⟩ := measured_round_triangleWindow_positive h
    simpa [smallTriangleWidth, sliceTripleDistanceProbe, ht] using hh
  · rw [(round_windowSlabProbe h _).2]
    exact round_large_triangleWindow_zero h

/-- There are at most four values of either window under the measured
classification, irrespective of the number of finite spherical space forms. -/
theorem HasClassifiedTriangleSlab.window_values
    {R₁ R₂ : MeasuredHalfPlaneModel.{v}} {Q Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (h : HasClassifiedTriangleSlab R₁ R₂ Q) (h₀ : IsRoundShrinkingCylinder Q₀)
    (D : ℝ≥0) (hD : π ≤ D) :
    IntegrableOn (sliceTripleDistanceProbe Q (triangleWindowTest D) (roundSlabMultiplier (-1)))
      triangleSlab ∧
    windowSlabProbe Q D ∈ ({windowSlabProbe Q₀ D, 0,
      tripleDistanceProbe (triangleWindowTest D) 1 R₁.probability,
      tripleDistanceProbe (triangleWindowTest D) 1 R₂.probability} : Set ℝ) := by
  rcases h with h | h | h | h
  · refine ⟨(round_windowSlabProbe h D).1, Or.inl ?_⟩
    rw [(round_windowSlabProbe h D).2, (round_windowSlabProbe h₀ D).2]
    exact round_sliceTripleDistanceProbe_eq h h₀ _
  · exact ⟨(h.window D hD).1, Or.inr (Or.inl (h.window D hD).2)⟩
  · exact ⟨(h.window D).1, Or.inr (Or.inr (Or.inl (h.window D).2))⟩
  · exact ⟨(h.window D).1, Or.inr (Or.inr (Or.inr (h.window D).2))⟩

/-- Equality with both window observations of the full round cylinder
rules out every other geometrically classified alternative. -/
theorem HasClassifiedTriangleSlab.round_of_equal_windows
    {R₁ R₂ : MeasuredHalfPlaneModel.{v}} {Q Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (h : HasClassifiedTriangleSlab R₁ R₂ Q) (h₀ : IsRoundShrinkingCylinder Q₀)
    (hsmall : windowSlabProbe Q smallTriangleWidth = windowSlabProbe Q₀ smallTriangleWidth)
    (hlarge : windowSlabProbe Q largeTriangleWidth = windowSlabProbe Q₀ largeTriangleWidth) :
    IsRoundShrinkingCylinder Q := by
  have hs := (round_windowSlabProbe_values h₀).1
  have hl := hlarge.trans (round_windowSlabProbe_values h₀).2
  have hp : 0 < largeTriangleWidth := show (0 : ℝ) < 2 * π by positivity
  rcases h with h | h | h | h
  · exact h
  · exact False.elim (hs.ne (hsmall.symm.trans (h.window smallTriangleWidth le_rfl).2).symm)
  · exact False.elim ((R₁.window_pos _ hp).ne ((h.window _).2.symm.trans hl).symm)
  · exact False.elim ((R₂.window_pos _ hp).ne ((h.window _).2.symm.trans hl).symm)

end
end BryantBlueprint.SphericalEnd

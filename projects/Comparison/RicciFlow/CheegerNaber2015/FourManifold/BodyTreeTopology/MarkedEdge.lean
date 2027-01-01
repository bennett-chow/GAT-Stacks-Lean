import RicciFlow.CheegerNaber2015.FourManifold.BodyTreeTopology.NeckCut
import RicciFlow.CheegerNaber2015.FourManifold.BodyTreeTopology.TerminalChart

/-! Actual original paired collars and the cylinder filling the space between them. -/

noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  VolumeScales HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {Q : RoundSphereQuotient.{0, 0} V 3} {g : SmoothRiemannianMetric (𝓡 4) M} {p : M}
  {a b ε s : ℝ} {P : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}

/-- Take one original marked body collar by changing just the unit of the radial variable. -/
theorem IsInwardQuotientChart.exists_end (H : IsInwardQuotientChart g p Q a b ε P)
    (hε : 0 < ε) (hε' : 5 * ε ≤ 1 / 64) (hs : 0 < s) (ha : a < s / 2) (hb : 2 * s < b) :
    ∃ h : FixedModelBodyEnd g Q, h.center = p ∧ h.scale = s⁻¹ ∧
      h.embedding = rescaledRoundShellMap Q P hs ∧
      IsBoundaryRadius Q (scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs)) g) p
        (rescaledRoundShellMap Q P hs) h.radius := by
  have hm := H.marked_rescaled hε (by linarith) hs ha hb
  obtain ⟨u,hu⟩ := hm.toIsMarkedRoundShellApproximation.exists_boundary_radius hε'
  exact ⟨⟨p,s⁻¹,inv_pos.mpr hs,_,5*ε,hε',hm,u,hu⟩,rfl,rfl,rfl,hu⟩

/-- The two original collars of the selected child. Their level sets use the same spherical
coordinate throughout the compact bridge, including at both attachment faces. -/
structure BodyNeckEdge (g : SmoothRiemannianMetric (𝓡 4) M) (p : M)
    (Q : RoundSphereQuotient.{0, 0} V 3) (inner outer : ℝ) where
  map : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞
  inner_pos : 0 < inner
  outer_pos : 0 < outer
  inner_lt_outer : inner < outer
  first : FixedModelBodyEnd g Q
  second : FixedModelBodyEnd g Q
  first_center : first.center = p
  second_center : second.center = p
  first_scale : first.scale = inner⁻¹
  second_scale : second.scale = outer⁻¹
  first_map : first.embedding = rescaledRoundShellMap Q map inner_pos
  second_map : second.embedding = rescaledRoundShellMap Q map outer_pos
  cylinder : ∀ c ∈ Ioo (11/8 : ℝ) (13/8), {x | c ≤ first.radius x ∧ second.radius x ≤ c} =
    map '' {z : positiveRadius × Q.Q | c*inner ≤ z.1.val ∧ z.1.val ≤ c*outer}
  source : (fun z : positiveRadius × Q.Q => z.1.val) ⁻¹' Ioo (inner/2) (2*outer) ⊆ map.source

/-- The terminal scale and outer dyadic scale from the original seed already leave enough space
for two collars strictly inside the same neck. -/
theorem exists_bodyNeckEdge_of_terminal_chart {hg : RiemannianMetricComplete g} {δ : ℝ} {x : M}
    (A : TerminalBodySeed g hg δ x) {ε : ℝ} (hε : 0 < ε) (hε' : 5 * ε ≤ 1 / 64)
    (H : IsInwardQuotientChart g A.center Q (dyadicRadius A.last / 2)
      (2 * dyadicRadius A.index) ε P) :
    Nonempty (BodyNeckEdge g A.center Q (5 * dyadicRadius A.last / 4)
      (dyadicRadius A.index / 8)) := by
  let inner := 5*dyadicRadius A.last/4
  let outer := dyadicRadius A.index/8
  have hr := dyadicRadius_pos A.last
  have hR := dyadicRadius_pos A.index
  have hd := A.depth A.last A.greatest
  have hi : 0 < inner := by dsimp [inner]; positivity
  have ho : 0 < outer := by dsimp [outer]; positivity
  have hio : inner < outer := by dsimp [inner,outer]; linarith
  have ha : dyadicRadius A.last/2 < inner/2 := by dsimp [inner]; linarith
  have hb : 2*outer < 2*dyadicRadius A.index := by dsimp [outer]; linarith
  obtain ⟨f,hfc,hfs,hfm,hf⟩ := H.exists_end hε hε' hi ha (by linarith)
  obtain ⟨e,hec,hes,hem,he⟩ := H.exists_end hε hε' ho (by linarith) hb
  refine ⟨⟨P,hi,ho,hio,f,e,hfc,hec,hfs,hes,hfm,hem,?_,?_⟩⟩
  · intro c hc
    exact H.region_between_cuts (by linarith) hi ho ha hb hf he hc
  · exact fun z hz => H.source ⟨ha.trans hz.1,hz.2.trans hb⟩

end DifferentialGeometry.FourManifold

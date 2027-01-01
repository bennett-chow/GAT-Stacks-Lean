import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanVolume.UnitConvergence
import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.InteriorCharts
import RicciFlow.CheegerNaber2015.FourManifold.OrbitVolume.RoundGroup

/-! Lower volume from genuine full-rank harmonic coordinates on a large Euclidean observation. -/
noncomputable section
open Set Metric Filter MeasureTheory Manifold WithLp
open scoped ENNReal Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open Integral.Measure DifferentialGeometry.Geometry Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle
local notation "V" => EuclideanSpace ℝ (Fin 4)
universe u

/-- The observation scale is chosen first. The same lower density holds on the original
s-ball for each sufficiently accurate Euclidean observation at scale sR. -/
theorem exists_euclidean_ball_volume_criterion {c : ℝ} (hc : 0 < c)
    (hw : c < euclideanUnitBallVolume 4) :
    ∃ R > (1 : ℝ), ∃ d > (0 : ℝ), d ≤ 1 ∧ ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
      (_ : RiemannianMetricComplete g) (p : M) (s : ℝ) (_ : 0 < s),
      RicciBoundedBelow g (-3*d/s^2) →
      letI := Manifold.metrizableSpace (𝓡 4) M
      letI := g.toPseudoMetricSpace
      letI := borel M
      letI : BorelSpace M := ⟨rfl⟩
      HasOpenBallApproximation p (0 : V) (R*s) (d*s) → ENNReal.ofReal (c*s^4) ≤
        riemannianVolumeMeasure (𝓡 4) M g (riemannianBallOf g p s) := by
  obtain ⟨η,hη,_,hV⟩ := exists_full_rank_splitting_volume_tolerance.{u} 4 (by decide)
    (sub_pos.mpr hw)
  obtain ⟨d,hd,hd1,hR,H⟩ := exists_splitting_of_based_product_approximation.{u,0} 4 (by decide)
    (by norm_num : (0 : ℝ) < 2) hη
  let a := min d η
  have ha : 0 < a := lt_min hd hη
  refine ⟨d⁻¹,by linarith,a,ha,(min_le_left ..).trans hd1,?_⟩
  intro M _ _ _ _ _ _ _ g hg p s hs hRic
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hA
  let G := scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs)) g
  have hRc : RicciBoundedBelow G (-3*a) := by
    have h := hRic.scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs))
    convert h using 1
    field_simp
  have hA' : letI := G.toPseudoMetricSpace
      HasOpenBallApproximation p (0 : V) d⁻¹ a := by
    change @HasOpenBallApproximation M _ ((scaleMetric (s⁻¹ ^ 2) _ g).toPseudoMetricSpace) _ _ _ _ _
    rw [SmoothRiemannianMetric.toPseudoMetricSpace_tangent_scale g s hs]
    apply HasOpenBallApproximation.rescale_euclidean (inv_pos.mpr hs)
    simpa only [div_inv_eq_mul] using hA
  let e := IsometryEquiv.withLpProdUnique 2 V PUnit.{1}
  have weaken (a' : ℝ) (hle : a ≤ a') : RicciBoundedBelow G (-((4 - 1 : ℕ) : ℝ) * a') := by
    intro x z
    have hz : 0 ≤ G.inner x z z := by
      by_cases h : z = 0
      · simp [h]
      · exact (G.pos x z h).le
    apply le_trans (mul_le_mul_of_nonneg_right ?_ hz) (hRc x z)
    norm_num
    linarith
  have htuple : ∃ u : Fin 4 → M → ℝ, (∀ j, u j p = 0) ∧ IsComponentSplittingOnBall G u p 2 η := by
    let := G.toPseudoMetricSpace
    obtain ⟨F,hbase,hdis,hden⟩ := hA'.mono_error (min_le_left d η)
    have hD : RicciBoundedBelow G (-((4-1:ℕ):ℝ)*d) := weaken d (min_le_left ..)
    have he0 : e.symm 0 = toLp 2 ((0 : V),PUnit.unit) := rfl
    obtain ⟨u,hu,hspl,_⟩ := H M G (hg.scaleMetric _ _) p hD PUnit.unit
      (fun x => e.symm (F x)) (fun x hx => by rw [hbase x hx]; exact he0)
      (fun x y => by rw [e.symm.dist_eq]; exact hdis x y) (by
        intro z hz
        have hz' : e z ∈ ball (0 : V) (d⁻¹-d) := by
          change dist (e z) 0 < _
          rw [← e.symm.dist_eq,e.symm_apply_apply,he0]
          exact hz
        obtain ⟨x,hx⟩ := hden (e z) hz'
        exact ⟨x,by rw [← e.dist_eq,e.apply_symm_apply]; exact hx⟩)
    exact ⟨u,hu,hspl⟩
  obtain ⟨u,hu,hspl⟩ := htuple
  have hvol := hV M G (hg.scaleMetric _ _) p u
    (weaken η (min_le_right ..)) hspl hu
  rw [sub_sub_cancel] at hvol
  have he := Geometry.Measure.riemannianVolumeMeasure_ball_ge_scaleMetric_iff g (s⁻¹ ^ 2)
    (sq_pos_of_pos (inv_pos.mpr hs)) p s (ENNReal.ofReal c)
  rw [Real.sqrt_sq (inv_nonneg.mpr hs.le),inv_mul_cancel₀ hs.ne',finrank_euclideanSpace_fin,
    ENNReal.ofReal_one,one_pow,mul_one,← ENNReal.ofReal_pow hs.le,
    ← ENNReal.ofReal_mul hc.le] at he
  exact he.mp hvol

end DifferentialGeometry.FourManifold

import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SeedsKL84VolumeDeficit_O10
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CylinderReferenceModel

/-!
# A contained deficit ball gives an interior scalar-curvature bound
Standalone companion to the Ricci Flow Stacks Project, Foundations.
Paper dependency: qinz1yang/differential-geometry, commit
bafefb7ce5ce7e40417641d67e6e95727b7bba1f (Lean 4.35.0-rc3).
-/

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open GC.LongTime GC.LongTime.Ch12
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Book.CanonicalDeficit

universe u

/-- If a ball of radius 2d about y stays inside the volume-test region, the
canonical-neighborhood bound has the natural interior scale d. -/
theorem scalar_bound_at_interior_margin (C₁ C₂ : ℝ) :
    ∃ L : ℝ, 0 < L ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
        [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I3 M),
      RiemannianMetricComplete (I := I3) g → ∀ {η : ℝ}, η < 1/100 → ∀ Λ : ℝ,
      (∀ x, Λ < metricScalarAt g x →
        ∃ W : SpatialCanonicalWitness g η C₁ C₂ x, W.capTubeHasNeckChart η) →
      ∀ (p y : M) (r d ε : ℝ), 0 < d → d ≤ r → ε ≤ 3/4 →
      riemannianBallOf g y (2*d) ⊆ riemannianBallOf g p r →
      (∀ (z : M) (b : ℝ), 0 < b → b ≤ r →
        riemannianBallOf g z b ⊆ riemannianBallOf g p r →
        ENNReal.ofReal ((1-ε) * euclideanUnitBallVolume 3 * b^3) ≤ ballVolume g z b) →
      metricScalarAt g y ≤ max Λ ((L/d)^2) := by
  obtain ⟨L, hL, deficit⟩ := canonical_volume_deficit_O10.{u} C₁ C₂
  refine ⟨L, hL, ?_⟩
  intro M _ _ _ _ _ g hg η hη Λ charts p y r d ε hd hdr hε hmargin hsubballs
  by_contra! hbad
  obtain ⟨W, hcap⟩ := charts y ((le_max_left _ _).trans_lt hbad)
  obtain ⟨z, b, hdist, hb, hbr, hbadVol⟩ := deficit g hg hη W hcap
  have hs := Real.sqrt_pos.mpr W.Q_pos
  have hsmall : L / Real.sqrt (metricScalarAt g y) < d := by
    have hx := Real.lt_sqrt_of_sq_lt ((le_max_right _ _).trans_lt hbad)
    rw [div_lt_iff₀ hd] at hx
    rwa [div_lt_iff₀ hs, mul_comm d]
  have hzd : riemannianEDistOf g y z < ENNReal.ofReal d :=
    hdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg hL.le hs.le)).2 hsmall)
  have hfits : riemannianBallOf g z b ⊆ riemannianBallOf g p r := by
    intro x hx
    apply hmargin
    change riemannianEDistOf g y x < ENNReal.ofReal (2*d)
    rw [two_mul, ENNReal.ofReal_add hd.le hd.le]
    have hxle : riemannianEDistOf g z x ≤ ENNReal.ofReal d :=
      hx.le.trans (ENNReal.ofReal_le_ofReal (hbr.trans hsmall.le))
    exact (riemannianEDistOf_triangle g y z x).trans_lt
      (ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxle) hzd hxle)
  have hgood := hsubballs z b hb ((hbr.trans hsmall.le).trans hdr) hfits
  have hunit : 1 ≤ (1 - ε) * euclideanUnitBallVolume 3 := by
    rw [euclideanUnitBallVolume_three_eq]
    have hmin : 1 / 4 ≤ 1 - ε := by linarith
    nlinarith [Real.pi_gt_three,
      mul_le_mul_of_nonneg_right hmin Real.pi_pos.le]
  have hle : b^3 ≤ (1-ε)*euclideanUnitBallVolume 3*b^3 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hunit (show 0 ≤ b^3 by positivity)
  exact (not_le.mpr hbadVol) ((ENNReal.ofReal_le_ofReal hle).trans hgood)

/-- The preceding geometric estimate at every post-surgery time of an analytic
surgery profile. All high-scalar witnesses and cap-neck charts come from the profile.
The terminal volume hypothesis only tests balls contained in the original ball. -/
theorem surgery_scalar_on_three_quarter_ball {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (t : ℝ), 0 ≤ t →
      ∀ (p : (postStage F.observation t).Carrier) {r ε : ℝ}, 0 < r →
      r ≤ Hp.parameters.neckRadius t → ε ≤ 3/4 →
      (∀ (z : (postStage F.observation t).Carrier) (b : ℝ), 0 < b → b ≤ r →
        riemannianBallOf (postMetric F.observation t) z b ⊆
          riemannianBallOf (postMetric F.observation t) p r →
        ENNReal.ofReal ((1-ε)*euclideanUnitBallVolume 3*b^3) ≤
          ballVolume (postMetric F.observation t) z b) →
      ∀ y ∈ riemannianBallOf (postMetric F.observation t) p (3*r/4),
        metricScalarAt (postMetric F.observation t) y ≤ A/r^2 := by
  obtain ⟨L, _, interior⟩ := scalar_bound_at_interior_margin.{u} Hp.C1 Hp.C2
  let A := max 1 ((8*L)^2)
  refine ⟨A, le_max_left _ _, ?_⟩
  intro t ht p r ε hr hneck hε hvol y hy
  let gT := postMetric F.observation t
  have hmargin : riemannianBallOf gT y (2*(r/8)) ⊆ riemannianBallOf gT p r := by
    intro x hx
    change riemannianEDistOf gT p x < ENNReal.ofReal r
    have hsplit : ENNReal.ofReal r = ENNReal.ofReal (3*r/4) + ENNReal.ofReal (2*(r/8)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf
    rw [hsplit]
    exact (riemannianEDistOf_triangle gT p y x).trans_lt
      (ENNReal.add_lt_add_of_lt_of_le (ne_top_of_lt hx) hy hx.le)
  have h := interior gT (RiemannianMetricComplete.of_compact _) Hp.epsilon_small
    ((Hp.parameters.neckRadius t)^2)⁻¹ (fun x hx => Hp.canonical t ht x hx)
    p y r (r/8) ε (by positivity) (by linarith) hε hmargin hvol
  refine h.trans (max_le ?_ ?_)
  · have hsq := pow_le_pow_left₀ hr.le hneck 2
    calc ((Hp.parameters.neckRadius t)^2)⁻¹ ≤ (r^2)⁻¹ := inv_anti₀ (by positivity) hsq
      _ = 1/r^2 := (one_div _).symm
      _ ≤ A/r^2 := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · calc (L/(r/8))^2 = (8*L)^2/r^2 := by ring
         _ ≤ A/r^2 := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

section RoundCylinder

local instance : Fact (Module.finrank ℝ ThreeSpace = 2+1) := ⟨by simp [ThreeSpace]⟩

/-- In the scalar-one product cylinder an R-ball fits inside an axial slab
of width 2R. Its volume is at most 16πR for every center and nonnegative radius. -/
theorem round_cylinder_volume_upper (p : Cylinder) {R : ℝ} (hR : 0 ≤ R) :
    DifferentialGeometry.Geometry.Collapse.ballVolume
        (DifferentialGeometry.Geometry.Metric.roundCylinderMetric (E := ThreeSpace) (n := 2)) p R
      ≤ ENNReal.ofReal (16*Real.pi*R) := by
  let g := DifferentialGeometry.Geometry.Metric.roundCylinderMetric (E := ThreeSpace) (n := 2)
  have heq : cylinderReference.metric 0 = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    have h := cylinderReference.inner_eq 0 le_rfl x v w
    apply h.trans
    rw [show g = DifferentialGeometry.Geometry.Metric.roundCylinderMetric (E := ThreeSpace) (n := 2) from rfl,
      DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner]
    simp only [sub_zero, mul_one]
    rfl
  have hin := cylinderReference.closedBall_subset_slab p hR
  rw [heq] at hin
  have hvol := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_roundCylinder_interval
    (p.2-R) (p.2+R)
  change riemannianVolumeMeasure IC Cylinder g (riemannianBallOf g p R) ≤ _
  have hsub : riemannianBallOf g p R ⊆ univ ×ˢ Icc (p.2-R) (p.2+R) := by
    intro x hx
    apply hin
    exact (show riemannianEDistOf g p x < ENNReal.ofReal R from hx).le
  refine (MeasureTheory.measure_mono hsub).trans_eq ?_
  rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The normalized cylindrical example in the book: scalar one, an upper bound
480π on the radius-30 ball, and a strict deficit relative even to 30 cubed. -/
theorem round_cylinder_thirty_deficit (p : Cylinder) :
    let g := DifferentialGeometry.Geometry.Metric.roundCylinderMetric (E := ThreeSpace) (n := 2)
    metricScalarAt g p = 1 ∧
      DifferentialGeometry.Geometry.Collapse.ballVolume g p 30 ≤ ENNReal.ofReal (480*Real.pi) ∧
      DifferentialGeometry.Geometry.Collapse.ballVolume g p 30 < ENNReal.ofReal ((30:ℝ)^3) := by
  intro g
  have hv := round_cylinder_volume_upper p (show (0:ℝ) ≤ 30 by norm_num)
  have hv' : DifferentialGeometry.Geometry.Collapse.ballVolume g p 30 ≤ ENNReal.ofReal (480*Real.pi) := by
    convert hv using 2; ring
  refine ⟨?_, hv', hv'.trans_lt ?_⟩
  · dsimp [g]; rw [DifferentialGeometry.Geometry.Curvature.metricScalarAt_roundCylinder]; norm_num
  · exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith [Real.pi_lt_four])

end RoundCylinder

end RicciFlow.Book.CanonicalDeficit

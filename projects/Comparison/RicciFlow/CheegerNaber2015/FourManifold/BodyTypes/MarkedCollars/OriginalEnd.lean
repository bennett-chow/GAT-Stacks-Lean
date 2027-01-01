import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedCollars.FaceJets

/-! The actual original outer and child collars, including scale, direction and angular mark. -/
noncomputable section
open Set Metric Filter Function Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]

/-- One of the prescribed original boundary components, including its true spherical
quotient parameterization and the normalized native metric in which the neck is measured. -/
structure MarkedBodyEnd (g : SmoothRiemannianMetric (𝓡 4) M) where
  Q : RoundSphereQuotient.{0,0} V 3
  center : M
  scale : ℝ
  scale_pos : 0 < scale
  embedding : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞
  error : ℝ
  error_le : error ≤ 1 / 64
  shell : IsMarkedC1RoundShellApproximation Q (scaleMetric (scale^2) (sq_pos_of_pos scale_pos) g)
    center (1 / 2) 2 error embedding
  radius : M → ℝ
  clipped : IsBoundaryRadius Q (scaleMetric (scale^2) (sq_pos_of_pos scale_pos) g)
    center embedding radius
  side : BodyCutSide
  level : ℝ
  level_mem : level ∈ Icc (23 / 16 : ℝ) (25 / 16)

variable {g : SmoothRiemannianMetric (𝓡 4) M}

def MarkedBodyEnd.face (h : MarkedBodyEnd g) : M → ℝ := bodyFaceCut h.side h.level ∘ h.radius

theorem MarkedBodyEnd.smooth_face (h : MarkedBodyEnd g) : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ h.face :=
  contMDiff_const.mul (h.clipped.smooth.sub contMDiff_const)

/-- The zero face is precisely the original embedded spherical quotient at the marked level. -/
theorem MarkedBodyEnd.zero_face (h : MarkedBodyEnd g) :
    {x | h.face x = 0} = range (fun z : h.Q.Q =>
      h.embedding (⟨h.level,show 0 < h.level by linarith [h.level_mem.1]⟩,z)) := by
  have eq : {x | h.face x = 0} = {x | h.radius x = h.level} :=
    Set.ext (fun _ => h.side.face_zero_iff h.level_mem)
  rw [eq]
  apply h.clipped.level_eq (r := ⟨h.level,show 0 < h.level by linarith [h.level_mem.1]⟩)
  change 11/8 < h.level ∧ h.level < 13/8
  exact ⟨by linarith [h.level_mem.1],by linarith [h.level_mem.2]⟩

/-- A closed metric region containing every departure from the retained plateau. -/
def MarkedBodyEnd.endRegion (h : MarkedBodyEnd g) : Set M :=
  let G := scaleMetric (h.scale^2) (sq_pos_of_pos h.scale_pos) g
  match h.side with
  | .keepInside => {x | 9/8 ≤ (riemannianEDistOf G x h.center).toReal}
  | .keepOutside => {x | (riemannianEDistOf G x h.center).toReal ≤ 15/8}

theorem MarkedBodyEnd.support_face [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (h : MarkedBodyEnd g) : tsupport (fun x => h.face x + 1) ⊆ h.endRegion := by
  let G := scaleMetric (h.scale^2) (sq_pos_of_pos h.scale_pos) g
  let := Manifold.metrizableSpace (𝓡 4) M
  let := G.toPseudoMetricSpace
  let d (x : M) := (riemannianEDistOf G x h.center).toReal
  have hd : Continuous d := by
    change Continuous (fun x : M => dist x h.center)
    exact continuous_id.dist continuous_const
  have hc : IsClosed h.endRegion := by
    cases he : h.side with
    | keepInside =>
      simpa only [endRegion,he] using (show IsClosed {x | (9/8:ℝ) ≤ d x} from
        isClosed_le continuous_const hd)
    | keepOutside =>
      simpa only [endRegion,he] using (show IsClosed {x | d x ≤ (15/8:ℝ)} from
        isClosed_le hd continuous_const)
  apply closure_minimal _ hc
  intro x hx
  change h.face x + 1 ≠ 0 at hx
  by_contra hn
  have hv : h.radius x = h.side.plateau := by
    cases he : h.side with
    | keepInside =>
      change h.radius x = 5/4
      have hh : ¬ 9/8 ≤ d x := by simpa only [endRegion,he,mem_ofPred_eq] using hn
      exact h.clipped.inside x (le_of_lt (lt_of_not_ge hh))
    | keepOutside =>
      change h.radius x = 7/4
      have hh : ¬ d x ≤ 15/8 := by simpa only [endRegion,he,mem_ofPred_eq] using hn
      exact h.clipped.outside x (le_of_lt (lt_of_not_ge hh))
  apply hx
  change bodyFaceCut h.side h.level (h.radius x) + 1 = 0
  rw [hv,face_plateau _ h.level_mem]; norm_num

end DifferentialGeometry.FourManifold

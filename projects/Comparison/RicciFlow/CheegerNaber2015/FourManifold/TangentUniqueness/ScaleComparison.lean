import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.Transport
import RicciFlow.Geometry.Metric.GHSimilarity

/-! Comparable small scales comparing to two spherical quotient models have the same label. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩
variable {X : Type*} [MetricSpace X]

/-- A marked metric observation of the actual space at a positive radius, in units of
that radius, with an entire Euclidean orbit space as comparison target. -/
def HasQuotientScaleObservation (x : X) (s : Ioi (0 : ℝ)) (Q : RoundSphereQuotient V 3)
    (R ε : ℝ) : Prop :=
  letI := deckFintype Q
  let a : Ioi (0 : ℝ) := ⟨s.val⁻¹,show 0 < s.val⁻¹ from inv_pos.mpr s.property⟩
  Nonempty (BallCorrespondence (RescaledSpace.ofOriginal a x) (orbitProjection Q.ρ.range 0) R ε)

theorem HasQuotientScaleObservation.change_scale {x : X} {s t : Ioi (0 : ℝ)}
    {Q : RoundSphereQuotient V 3} {R ε : ℝ} (H : HasQuotientScaleObservation x s Q R ε) :
    HasQuotientScaleObservation x t Q (s.val/t.val*R) (s.val/t.val*ε) := by
  let := deckFintype Q
  let a : Ioi (0 : ℝ) := ⟨s.val⁻¹,show 0 < s.val⁻¹ from inv_pos.mpr s.property⟩
  let b : Ioi (0 : ℝ) := ⟨t.val⁻¹,show 0 < t.val⁻¹ from inv_pos.mpr t.property⟩
  let k := s.val/t.val
  have hk : 0 < k := div_pos s.property t.property
  let f := ((RescaledSpace.equiv a X).symm.trans (RescaledSpace.equiv b X))
  have hf (u w : RescaledSpace a X) : dist (f u) (f w) = k * dist u w := by
    change t.val⁻¹ * @dist X _ u w = (s.val/t.val)*(s.val⁻¹ * @dist X _ u w)
    field_simp [(show 0 < s.val from s.property).ne',(show 0 < t.val from t.property).ne']
  exact ⟨H.some.mapSimilarities f (orbitDilationEquiv Q.ρ.range k hk) hk hf
    (dist_orbitDilationEquiv _ _ _) rfl (orbitDilationEquiv_origin ..)⟩

/-- A common threshold gives actual based global quotient isometry between the observations
at any two scales within a factor two. -/
theorem exists_comparable_scale_quotient_threshold
    (models : Finset (RoundSphereQuotient.{0, 0} V 3)) :
    ∃ ε > 0, ∀ {X : Type*} [MetricSpace X] (x : X) (s t : Ioi (0 : ℝ))
      (Q D : RoundSphereQuotient V 3), Q ∈ models → D ∈ models → t.val ≤ 2*s.val →
      s.val ≤ 2*t.val → HasQuotientScaleObservation x s Q 4 ε →
      HasQuotientScaleObservation x t D 4 ε → HasMarkedQuotientIsometry Q D := by
  obtain ⟨η,hη,H⟩ := exists_finite_quotient_ball_rigidity models 1
  let ε := min (1/4) (η/4)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have h₁ : ε ≤ 1/4 := min_le_left ..
  have h₂ : ε ≤ η/4 := min_le_right ..
  refine ⟨ε,hε,?_⟩
  intro X _ x s t Q D hQ hD hts hst hq hd
  let := deckFintype Q
  let := deckFintype D
  have hk : 1/2 ≤ s.val/t.val := (le_div_iff₀ t.property).mpr (by linarith)
  have hk' : s.val/t.val ≤ 2 := (div_le_iff₀ t.property).mpr hst
  have he : s.val/t.val*ε ≤ 2*ε := mul_le_mul_of_nonneg_right hk' hε.le
  let A := hq.change_scale (t := t) |>.some
  let T := A.symm.compOn hd.some (r := 1) (by linarith) (by norm_num)
    (by linarith) (by linarith)
  exact (H Q hQ D hD ⟨T.weaken (by norm_num) (by linarith)⟩).global (by norm_num)

end DifferentialGeometry.FourManifold

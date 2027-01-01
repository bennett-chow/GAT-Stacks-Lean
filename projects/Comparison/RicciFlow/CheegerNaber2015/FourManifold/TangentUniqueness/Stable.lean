import RicciFlow.CheegerNaber2015.FourManifold.TangentUniqueness.Observation
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-! Connectedness of positive scales gives one marked quotient at all small radii. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩
variable {X : Type*} [MetricSpace X] {x : X} {s : Ioi (0 : ℝ)}
  {Q D : RoundSphereQuotient.{0, 0} V 3}

theorem HasQuotientScaleObservation.weaken {R T ε η : ℝ}
    (H : HasQuotientScaleObservation x s Q R ε) (hT : T ≤ R) (hη : ε ≤ η) :
    HasQuotientScaleObservation x s Q T η := by
  let := deckFintype Q
  exact ⟨H.some.weaken hT hη⟩

theorem HasQuotientScaleObservation.of_marked_isometry {R ε : ℝ}
    (H : HasQuotientScaleObservation x s Q R ε) (h : HasMarkedQuotientIsometry Q D) :
    HasQuotientScaleObservation x s D R ε := by
  let := deckFintype Q
  let := deckFintype D
  obtain ⟨F,hF⟩ := h
  exact ⟨hF ▸ H.some.mapRight F⟩

/-- The same quotient works at every sufficiently small radius, for every requested
observation size and error. This follows from classification of all rescaling subsequences
and the connected scale interval. -/
theorem HasQuotientRescalingSubsequences.exists_uniform_model
    {models : Finset (RoundSphereQuotient.{0, 0} V 3)}
    (H : HasQuotientRescalingSubsequences x models) :
    ∃ Q ∈ models, ∀ R ε : ℝ, 0 ≤ R → 0 < ε → ∃ d > (0 : ℝ),
      ∀ s : Ioi (0 : ℝ), s.val < d → HasQuotientScaleObservation x s Q R ε := by
  classical
  obtain ⟨η,hη,hpair⟩ := exists_comparable_scale_quotient_threshold models
  obtain ⟨d,hd,Hd⟩ := H.small_observations x models (R := 4) (by norm_num) hη
  let I := Ioo (0:ℝ) d
  let unit (s : I) : Ioi (0:ℝ) := ⟨s.val,s.property.1⟩
  choose F hF h_obs using fun s : I => Hd (unit s) s.property.2
  let c : I := ⟨d/2,half_pos hd,half_lt_self hd⟩
  let E := {s : I | HasMarkedQuotientIsometry (F c) (F s)}
  have hloc (s : I) : ∀ᶠ t in 𝓝 s, HasMarkedQuotientIsometry (F s) (F t) := by
    have h₁ : s.val ∈ Ioo (s.val/2) (2*s.val) :=
      ⟨half_lt_self s.property.1,by linarith [s.property.1]⟩
    have hnh := continuous_subtype_val.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds h₁)
    filter_upwards [hnh] with t ht
    exact hpair x (unit s) (unit t) _ _ (hF s) (hF t) ht.2.le (by dsimp [unit]; linarith [ht.1])
      (h_obs s) (h_obs t)
  have hop : IsOpen E := isOpen_iff_mem_nhds.mpr fun s hs =>
    (hloc s).mono fun t ht => (show HasMarkedQuotientIsometry (F c) (F s) from hs).trans ht
  have hcop : IsOpen Eᶜ := isOpen_iff_mem_nhds.mpr fun s hs =>
    (hloc s).mono fun t ht hct => hs ((show HasMarkedQuotientIsometry (F c) (F t) from hct).trans
      ht.symm)
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hall : E = univ := (show IsClopen E from ⟨isOpen_compl_iff.mp hcop,hop⟩).eq_univ
    ⟨c,HasMarkedQuotientIsometry.refl _⟩
  refine ⟨F c,hF c,?_⟩
  intro R ε hR hε
  obtain ⟨a,ha,Ha⟩ := H.small_observations x models (R := max R 4) (hR.trans (le_max_left ..))
    (lt_min hε hη)
  refine ⟨min d a,lt_min hd ha,?_⟩
  intro s hs
  let t : I := ⟨s.val,s.property,hs.trans_le (min_le_left ..)⟩
  obtain ⟨D,hD,hD'⟩ := Ha s (hs.trans_le (min_le_right ..))
  have hdouble : s.val ≤ 2*s.val := by linarith [show 0 < s.val from s.property]
  have hsame := hpair x s (unit t) D (F t) hD (hF t)
    hdouble hdouble
    (hD'.weaken (le_max_right ..) (min_le_right ..)) (h_obs t)
  have hct : HasMarkedQuotientIsometry (F c) (F t) :=
    (show t ∈ E from hall ▸ mem_univ _)
  exact (hD'.weaken (le_max_left ..) (min_le_left ..)).of_marked_isometry (hsame.trans hct.symm)

end DifferentialGeometry.FourManifold

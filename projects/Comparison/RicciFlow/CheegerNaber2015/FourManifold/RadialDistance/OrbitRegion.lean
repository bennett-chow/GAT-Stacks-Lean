import RicciFlow.CheegerNaber2015.FourManifold.RadialDistance.FullParameters
import RicciFlow.CheegerNaber2015.FourManifold.RadialDistance.Band
import RicciFlow.CheegerNaber2015.FourManifold.PinchedQuotient.Observation

/-! One radius-preserving local isometry of the entire punctured four-balls. -/
noncomputable section
open Set Manifold Metric Filter Function TopologicalSpace Metric.SplitCone
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
variable (Q : RoundSphereQuotient V 3) [Fintype Q.ρ.range]
local notation "o" => orbitProjection Q.ρ.range (0 : V)
local notation "P" => radialInterval 0 4 × Q.Q

/-- Genuine orbit polar coordinates truncated to the same original radial range. -/
def orbitFourParameters (p : P) : puncturedFourBall o :=
  let r : positiveRadius := ⟨p.1.val,p.1.property.1⟩
  ⟨quotientRay Q r p.2,by
    change 0 < dist (quotientRay Q r p.2) o ∧ dist (quotientRay Q r p.2) o < 4
    rw [dist_quotientRay_origin]; exact p.1.property⟩

theorem radius_orbitFourParameters (p : P) : markedRadius o (orbitFourParameters Q p) = p.1.val :=
  dist_quotientRay_origin Q _ _

/-- The whole punctured orbit ball, equipped with its actual Hausdorff orbit distance. -/
def orbitFourHomeomorph : P ≃ₜ puncturedFourBall o := by
  let := Q.proj_surjective.compactSpace Q.proj_smooth.continuous
  let e := Diffeomorph.refl (𝓡 3) Q.Q ∞
  let A := puncturedOrbitHomeomorph Q e
  let j (p : P) : positiveRadius × Q.Q := (⟨p.1.val,p.1.property.1⟩,p.2)
  have hj : Continuous j := ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
    continuous_snd
  have hf : Continuous (orbitFourParameters Q) :=
    ((continuous_quotientRay Q e).comp hj).subtype_mk _
  let k (x : puncturedFourBall o) : {y : euclideanOrbitSpace Q.ρ.range // y ≠ o} :=
    ⟨x.val,dist_pos.mp x.property.1⟩
  have hk : Continuous k := continuous_subtype_val.subtype_mk _
  let R (x : puncturedFourBall o) : radialInterval 0 4 := ⟨markedRadius o x,x.property⟩
  have hR : Continuous R := (continuous_subtype_val.dist continuous_const).subtype_mk _
  let G (x : puncturedFourBall o) : P := (R x,(A.symm (k x)).2)
  have hG : Continuous G := hR.prodMk (continuous_snd.comp (A.symm.continuous.comp hk))
  have he (p : P) : k (orbitFourParameters Q p) = A (j p) := Subtype.ext rfl
  refine ⟨⟨orbitFourParameters Q,G,?_,?_⟩,hf,hG⟩
  · intro p
    apply Prod.ext
    · exact Subtype.ext (radius_orbitFourParameters Q p)
    · change (A.symm (k (orbitFourParameters Q p))).2 = p.2
      rw [he,A.symm_apply_apply]
  · intro x
    let s := A.symm (k x)
    have hy : quotientRay Q s.1 s.2 = x.val :=
      congrArg (fun u : {y : euclideanOrbitSpace Q.ρ.range // y ≠ o} => u.val)
        (A.apply_symm_apply (k x))
    have hval : s.1.val = markedRadius o x :=
      (dist_quotientRay_origin Q s.1 s.2).symm.trans (congrArg (fun y => dist y o) hy)
    have hh : (⟨markedRadius o x,x.property.1⟩ : positiveRadius) = s.1 := Subtype.ext hval.symm
    apply Subtype.ext
    change quotientRay Q ⟨markedRadius o x,x.property.1⟩ s.2 = x.val
    rw [hh,hy]

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] {b : Y}
namespace RoundRadialModel
variable (M : RoundRadialModel b) [Fintype M.quotient.ρ.range]
local notation "O" => orbitProjection M.quotient.ρ.range (0 : V)
local notation "T" => radialInterval 0 4 × M.quotient.Q

/-- One homeomorphism between the *entire* punctured four-balls, with agreement on every
individual canonical angular parameter simultaneously. -/
def puncturedOrbitChart : puncturedFourBall b ≃ₜ puncturedFourBall O :=
  M.fullPolarHomeomorph.symm.trans (orbitFourHomeomorph M.quotient)

theorem radius_puncturedOrbitChart (x : puncturedFourBall b) :
    markedRadius O (M.puncturedOrbitChart x) = markedRadius b x := by
  obtain ⟨p,rfl⟩ := M.fullPolarHomeomorph.surjective x
  change markedRadius O (orbitFourParameters M.quotient (M.fullPolarHomeomorph.symm
    (M.fullPolarHomeomorph p))) = _
  rw [M.fullPolarHomeomorph.symm_apply_apply,radius_orbitFourParameters]
  exact (M.radius_fullParameters p).symm

/-- The single coherent entire-ball parameterization carries all ambient distances locally,
even for neighborhoods arbitrarily close to the tip. -/
theorem local_distance_puncturedOrbitChart (x : puncturedFourBall b) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      dist (M.puncturedOrbitChart y).val (M.puncturedOrbitChart z).val = dist y.val z.val := by
  obtain ⟨p,rfl⟩ := M.fullPolarHomeomorph.surjective x
  obtain ⟨a,ha,ha₁,har⟩ : ∃ a > (0 : ℝ), a < 1 ∧ a < p.1.val :=
    ⟨min 1 p.1.val / 2,half_pos (lt_min zero_lt_one p.1.property.1),
      (half_lt_self (lt_min zero_lt_one p.1.property.1)).trans_le (min_le_left ..),
      (half_lt_self (lt_min zero_lt_one p.1.property.1)).trans_le (min_le_right ..)⟩
  let c := (max 1 p.1.val + 4) / 2
  have hm : max 1 p.1.val < 4 := max_lt (by norm_num) p.1.property.2
  have hc : c < 4 := by dsimp [c]; linarith
  have hc₁ : 1 < c := by dsimp [c]; linarith [le_max_left (1 : ℝ) p.1.val]
  have hrc : p.1.val < c := by dsimp [c]; linarith [le_max_right 1 p.1.val]
  obtain ⟨D⟩ := M.region.nonempty_radialDilation (sq_pos_of_pos ha) (show c ^ 2 < 16 by nlinarith)
  let j (q : T) : positiveRadius × M.quotient.Q := (⟨q.1.val,q.1.property.1⟩,q.2)
  have hj : Continuous j := ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
    continuous_snd
  obtain ⟨W,hW,he⟩ := M.local_orbit_distance D ha ha₁ hc₁ (j p) ⟨har,hrc⟩
  let B : Set T := j ⁻¹' W ∩ {q | q.1.val ∈ Ioo a c}
  have hB : B ∈ 𝓝 p := inter_mem (hj.continuousAt.preimage_mem_nhds hW)
    ((continuous_subtype_val.comp continuous_fst).continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds ⟨har,hrc⟩))
  refine ⟨M.fullPolarHomeomorph '' B,M.fullPolarHomeomorph.isOpenMap.image_mem_nhds hB,?_⟩
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  change dist
    (orbitFourParameters M.quotient (M.fullPolarHomeomorph.symm (M.fullPolarHomeomorph y))).val
      (orbitFourParameters M.quotient (M.fullPolarHomeomorph.symm (M.fullPolarHomeomorph z))).val =
    dist (M.fullParameters y).val (M.fullParameters z).val
  rw [M.fullPolarHomeomorph.symm_apply_apply,M.fullPolarHomeomorph.symm_apply_apply,
    M.fullParameters_eq D ha ha₁ hc₁ y hy.2,M.fullParameters_eq D ha ha₁ hc₁ z hz.2]
  exact (he _ hy.1 _ hz.1).symm

end RoundRadialModel
end DifferentialGeometry.FourManifold

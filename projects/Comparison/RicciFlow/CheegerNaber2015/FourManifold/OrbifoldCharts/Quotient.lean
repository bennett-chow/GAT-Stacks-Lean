import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldCharts.Capture
import RicciFlow.CheegerNaber2015.FourManifold.PinchedQuotient.Observation

/-! Topological quotient neighborhoods obtained by descending the actual original Cartesian maps. -/
noncomputable section
open Set Metric Filter Function
open scoped Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry
local notation "V" => EuclideanSpace ℝ (Fin 4)

/-- A neighborhood of the point is homeomorphic to an open neighborhood of the vertex of
the actual finite orthogonal quotient. The homeomorphism preserves the two marked points. -/
def HasTopologicalQuotientNeighborhood {Y : Type*} [MetricSpace Y]
    (Q : RoundSphereQuotient V 3) [Fintype Q.ρ.range] (o : Y) : Prop :=
  ∃ r > (0:ℝ), ∃ W : Set (euclideanOrbitSpace Q.ρ.range), IsOpen W ∧
    ∃ e : W ≃ₜ ball o r, ∃ w : W, w.val = orbitProjection Q.ρ.range 0 ∧ (e w).val = o

variable {S : ℕ → Type*} [∀ i, PseudoMetricSpace (S i)] {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    {p : ∀ i, S i} {o : Y} {a : ℕ → ℝ} {b ε : ℝ} {f : ∀ i, V → S i}
    {Q : RoundSphereQuotient V 3} [Fintype Q.ρ.range]

omit [ProperSpace Y] in
/-- The descended homeomorphism agrees pointwise with the prescribed Cartesian limit. -/
theorem IsInwardMetricCover.exists_quotient_homeomorph_of_limit
    (H : IsInwardMetricCover p (orbitProjection Q.ρ.range) a b ε f)
    {C : ExpandingPointedComparisons p o} (ha : Tendsto a atTop (𝓝 0))
    {U : Ultrafilter ℕ} {F : V → Y} (L : IsInwardMapLimit C f U b F)
    (hU : (U : Filter ℕ) ≤ atTop) (hb : 0 < b) (hε : ε ≤ 1 / 2) :
    ∃ W : Set (euclideanOrbitSpace Q.ρ.range), IsOpen W ∧ orbitProjection Q.ρ.range 0 ∈ W ∧
      ∃ e : W ≃ₜ ball o (b/4), ∀ z : W, ∀ x : V, orbitProjection Q.ρ.range x = z.val →
        (e z).val = F x := by
  classical
  let π := orbitProjection Q.ρ.range
  let z₀ := π (0:V)
  have hπ : LipschitzWith 1 π := LipschitzWith.of_dist_le_mul fun x y => by
    simpa using dist_orbitProjection_le Q.ρ.range x y
  have hr (x : V) : dist (π x) z₀ = ‖x‖ := dist_to_orbit_origin Q.ρ.range x
  let r := b/2
  let K := closedBall (0:V) r
  let D := closedBall z₀ r
  have hin (x : K) : ‖x.val‖ < b :=
    (mem_closedBall_zero_iff.mp x.property).trans_lt (half_lt_self hb)
  have hfib (x y : K) : F x.val = F y.val ↔ π x.val = π y.val :=
    H.fiber_limit ha L hU hπ hr hb hε (hin x) (hin y)
  let q (x : K) : D := ⟨π x.val,mem_closedBall.mpr
    ((hr _).trans_le (mem_closedBall_zero_iff.mp x.2))⟩
  have hq : Continuous q := (hπ.continuous.comp continuous_subtype_val).subtype_mk _
  have hs : Surjective q := by
    rintro ⟨z,hz⟩
    obtain ⟨x,hx⟩ := orbitProjection_surjective Q.ρ.range z
    change π x = z at hx
    have hm : x ∈ K := mem_closedBall_zero_iff.mpr (by rw [←hr,hx]; exact hz)
    exact ⟨⟨x,hm⟩,Subtype.ext hx⟩
  let s (x : D) := (hs x).choose
  have hsec (x : D) : q (s x) = x := (hs x).choose_spec
  let j (w : D) := F (s w).val
  have hag (x : K) : j (q x) = F x.val :=
    (hfib (s (q x)) x).mpr (congrArg Subtype.val (hsec (q x)))
  have hFc : Continuous (fun z : K => F z.val) := continuousOn_iff_continuous_domRestrict.mp
    ((H.continuousOn_limit ha L hU hb hε).mono (closedBall_subset_ball (half_lt_self hb)))
  have hj : Continuous j := (hq.isClosedMap.isQuotientMap hq hs).continuous_iff.mpr
    (hFc.congr fun x => (hag x).symm)
  let : ProperSpace (euclideanOrbitSpace Q.ρ.range) := properSpace_euclideanOrbitSpace _
  have hjemb : _root_.Topology.IsEmbedding j := (hj.isClosedEmbedding (by
    intro x y hxy
    have hh := (hfib (s x) (s y)).mp hxy
    exact (hsec x).symm.trans ((Subtype.ext hh).trans (hsec y)))).isEmbedding
  let I := ball z₀ r
  let ι : I → D := inclusion ball_subset_closedBall
  let h := j ∘ ι
  have hEmb : _root_.Topology.IsEmbedding h := hjemb.comp (.inclusion _)
  have hr₀ : 0 < r := half_pos hb
  let w₀ : I := ⟨z₀,mem_ball_self hr₀⟩
  have h₀ : h w₀ = o := (hag ⟨0,mem_closedBall_self hr₀.le⟩).trans L.base
  have hc : ball o (b/4) ⊆ range h := by
    intro y hy
    obtain ⟨z,hz,he⟩ := H.limit_captures_ball ha L hU hb hε hy
    have hri := H.radial_limit ha L hU (hin ⟨z,hz⟩) hb
    rw [he] at hri
    have hzr : ‖z‖ < r := by
      dsimp [r]
      nlinarith only [mem_ball.mp hy,(abs_le.mp hri).1,
        mul_le_mul_of_nonneg_right hε (norm_nonneg z)]
    exact ⟨⟨π z,mem_ball.mpr ((hr z).trans_lt hzr)⟩,(hag ⟨z,hz⟩).trans he⟩
  let T := h ⁻¹' ball o (b/4)
  let W := Subtype.val '' T
  have hW : IsOpen W := isOpen_ball.isOpenMap_subtype_val T (isOpen_ball.preimage hEmb.continuous)
  let A := (_root_.Topology.IsEmbedding.subtypeVal (p := fun z => z ∈ I)).homeomorphImage T
  let E := hEmb.homeomorphOfSubsetRange hc
  let w : T := ⟨w₀,by change h w₀ ∈ ball o (b/4); rw [h₀]; exact mem_ball_self (by positivity)⟩
  refine ⟨W,hW,⟨w₀,w.2,rfl⟩,A.symm.trans E,?_⟩
  intro z x hx
  let t := A.symm z
  have ht : t.val.val = z.val := congrArg Subtype.val (A.apply_symm_apply z)
  have hxr : x ∈ K := mem_closedBall_zero_iff.mpr (by
    rw [←hr,show π x = t.val.val from hx.trans ht.symm]
    exact (mem_ball.mp t.val.property).le)
  change j (ι t.val) = F x
  have hqt : q ⟨x,hxr⟩ = ι t.val := Subtype.ext (hx.trans ht.symm)
  rw [←hqt]
  exact hag ⟨x,hxr⟩

theorem IsInwardMetricCover.hasTopologicalQuotientNeighborhood
    (H : IsInwardMetricCover p (orbitProjection Q.ρ.range) a b ε f)
    (C : ExpandingPointedComparisons p o) (ha : Tendsto a atTop (𝓝 0))
    (hb : 0 < b) (hε : ε ≤ 1 / 2) : HasTopologicalQuotientNeighborhood Q o := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨F,L⟩ := H.exists_limit_map ha C hU hb
  obtain ⟨W,hW,h₀,e,he⟩ := H.exists_quotient_homeomorph_of_limit ha L hU hb hε
  exact ⟨b/4,by positivity,W,hW,e,⟨_,h₀⟩,rfl,(he _ 0 rfl).trans L.base⟩

end DifferentialGeometry.FourManifold

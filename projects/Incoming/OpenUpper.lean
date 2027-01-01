/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import OpenChord
import OpenSpeeds
import IntrinsicSegment
import TranslatedJoins
import UpperPartition
import IntrinsicCurves

/-! # Outgoing upper distances from scalar trace on the original open -/

noncomputable section
open Set Filter Manifold Bundle MeasureTheory Metric ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology ContDiff Manifold

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [ConnectedSpace G] [SigmaCompactSpace G]

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮II, G; ℝ⟯

open DifferentialGeometry.Integral.Measure

private local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [T2Space G] [ConnectedSpace G] [SigmaCompactSpace G] in
private theorem shifted_plane {g : SmoothRiemannianMetric II G} {A χ : DifferentialForm II G 2}
    {φ : Sc} {t : ℝ} (hg : CanonicalKahler.Hermitian g)
    (he : canonicalFundamentalForm g = A + t • χ + manifoldDdc J φ φ.contMDiff)
    (x : G) (v u : E) (hu : u + chartAt E x x ∈ (chartAt E x).target) :
    let c := chartAt E x
    let F := fun z => φ (c.symm (z + c x))
    initialChartMetric g x v (u + c x) = scalarChartDiagonal A x v (u + c x) +
      t * scalarChartDiagonal χ x v (u + c x) +
      (fderiv ℝ (fderiv ℝ F) u v v +
        fderiv ℝ (fderiv ℝ F) u (Complex.I • v) (Complex.I • v)) / 2 := by
  intro c F
  let H := ⇑φ ∘ c.symm
  have dh : fderiv ℝ F = fun y => fderiv ℝ H (y + c x) := by
    funext y
    exact fderiv_comp_add_right (f := H) (c x)
  rw [dh, fderiv_comp_add_right]
  have h := initial_plane_entry hg he x v hu (F := H) (EventuallyEq.rfl)
  change 2 * (initialChartMetric g x v (u + c x) - scalarChartDiagonal A x v (u + c x)) =
    fderiv ℝ (fderiv ℝ H) (u + c x) v v +
    fderiv ℝ (fderiv ℝ H) (u + c x) (Complex.I • v) (Complex.I • v) +
    t * (2 * scalarChartDiagonal χ x v (u + c x)) at h
  linarith

omit [SigmaCompactSpace G] in
/-- The translation radius is fixed after the pair and tolerance have
been chosen. Only the scalar values converge on compact subsets. -/
theorem open_local_upper {g : ℝ → SmoothRiemannianMetric II G}
    {h : SmoothRiemannianMetric II G} {A χ : DifferentialForm II G 2} {φ : ℝ → Sc}
    (tr : OpenScalarTrace g h A χ φ)
    {Y : Type} [MetricSpace Y] {Z : ℝ → Type} [∀ t, MetricSpace (Z t)]
    (b : G → Y) (a : ∀ t, G → Z t)
    (hb : ∀ x y, riemannianEDistOf (g 0) x y = edist (b x) (b y))
    (ha : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x y,
      dist (a t x) (a t y) ≤ (riemannianEDistOf (g t) x y).toReal)
    (C : ℝ) (hC : 1 < C) (x : G) :
    ∃ W : Set G, IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W, ∀ z ∈ W, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (a t y) (a t z) ≤ C ^ 2 * dist (b y) (b z) + ε := by
  let c := chartAt E x
  obtain ⟨U, ho, hx, hs, chord⟩ := terminal_chord (g 0) x b hb hC
  let shift := fun u : E => u + c x
  have hsh : Continuous shift := continuous_id.add continuous_const
  have hood : shift ⁻¹' (c '' U) ∈ 𝓝 (0 : E) :=
    ((c.isOpen_image_of_subset_source ho hs).preimage hsh).mem_nhds
      (show shift 0 ∈ c '' U by simpa only [shift, zero_add] using mem_image_of_mem c hx)
  obtain ⟨R, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hood
  let K := shift '' closedBall (0 : E) R
  have kt : K ⊆ c.target := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨p, hp, eq⟩ := sub hu
    exact eq ▸ c.map_source (hs hp)
  have hmap : MapsTo shift (ball 0 R) c.target :=
    fun _ hu => kt (mem_image_of_mem shift (ball_subset_closedBall hu))
  obtain ⟨L, hl, cap⟩ := open_speed_cap tr x ((isCompact_closedBall 0 R).image hsh) kt
  let coords := fun y => c y - c x
  have hcoords : ContinuousAt coords x :=
    (c.continuousAt (hs hx)).sub continuousAt_const
  obtain ⟨W, subW, hw, hxw⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx)
    (hcoords (isOpen_ball.mem_nhds (show coords x ∈ ball (0 : E) (R / 4) by
      simpa only [coords, sub_self] using
        mem_ball_self (x := (0 : E)) (by positivity : 0 < R / 4)))))
  refine ⟨W, hw, hxw, ?_⟩
  intro y hy z hz
  have hy' := (subW hy).1
  have hz' := (subW hz).1
  have py : coords y ∈ ball (0 : E) (R / 4) := (subW hy).2
  have pz : coords z ∈ ball (0 : E) (R / 4) := (subW hz).2
  let v := coords z - coords y
  let j := c.symm ∘ shift
  let speed := fun t u w => initialChartMetric (g t) x w (shift u)
  refine intrinsic_segment (E := E) modelHaar (fun w => Complex.I • w) hr
    (B := C ^ 2 * dist (b y) (b z)) (by positivity) hl py pz
    (d := fun t => dist (a t y) (a t z)) (g := fun t u => speed t u v)
    (F := fun t => ⇑(φ t) ∘ j)
    ((scalar_chart_diagonal_continuous A x v).comp hsh.continuousOn hmap)
    ((scalar_chart_diagonal_continuous χ x v).comp hsh.continuousOn hmap) ?_ ?_ ?_ ?_ ?_ ?_
  · apply Eventually.of_forall
    intro t
    have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x
    have hf : ContDiffOn ℝ ∞ (⇑(φ t) ∘ c.symm) c.target :=
      ((φ t).contMDiff.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc))).contDiffOn
    exact hf.comp (by unfold shift; fun_prop) hmap
  · intro P hp hsub
    have hj : ContinuousOn j P := (c.continuousOn_symm.comp hsh.continuousOn hmap).mono hsub
    exact ((tr.2.1 _ (hp.image_of_continuousOn hj)).comp j).mono
      (fun _ hu => mem_image_of_mem j hu)
  · filter_upwards [tr.1] with t ht
    refine ⟨(initial_metric_continuous (g t) x v).comp hsh.continuousOn hmap, ?_⟩
    intro u hu
    exact ⟨metric_inner_self_nonneg (g t) _ (mfderiv II II c.symm (shift u) v),
      shifted_plane ht.1 ht.2 x v u (hmap hu)⟩
  · intro u hu
    have ev : v = c z - c y := sub_sub_sub_cancel_right _ _ _
    change initialChartMetric (g 0) x v (shift u) ≤ _
    rw [ev]
    exact chord y hy' z hz' _ (sub (ball_subset_closedBall hu))
  · filter_upwards [cap] with t ht
    exact fun _ hu => ht _ (mem_image_of_mem shift (ball_subset_closedBall hu)) v
  · filter_upwards [cap, ha] with t ht hd
    intro w hw'
    have hline := open_segment_cost (g t) (a t) hd x hmap
    have joins := translated_joins hl.le (a t ∘ j) (speed t) hline
      (fun _ hu => ht _ (mem_image_of_mem shift (ball_subset_closedBall hu))) py pz hw'
    have ey : j (coords y) = y := by
      simp only [j, Function.comp_apply, shift, coords, sub_add_cancel, c.left_inv (hs hy')]
    have ez : j (coords z) = z := by
      simp only [j, Function.comp_apply, shift, coords, sub_add_cancel, c.left_inv (hs hz')]
    simpa only [Function.comp_apply, ey, ez] using joins

/-- Outgoing upper comparison for every pair, using the intrinsic
terminal comparison before passing to a finite subdivision. -/
theorem open_distance_upper (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (G : Type) [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ, E) ∞ G] [T2Space G] [ConnectedSpace G] [SigmaCompactSpace G] :
    OpenDistanceUpper E G := by
  intro g h A χ φ tr Y _ Z _ b a paths hb ha
  exact upper_partition paths (a := a) (open_local_upper tr b a hb ha)

omit [SigmaCompactSpace G] in
/-- The one-sided comparison for the actual intrinsic distances.
There is no input concerning paths, coordinates, or completed labels. -/
theorem open_intrinsic_upper {g : ℝ → SmoothRiemannianMetric II G}
    {h : SmoothRiemannianMetric II G} {A χ : DifferentialForm II G 2} {φ : ℝ → Sc}
    (tr : OpenScalarTrace g h A χ φ) :
    PairUpper (fun t x y => (riemannianEDistOf (g t) x y).toReal)
      (fun x y => (riemannianEDistOf (g 0) x y).toReal) := by
  let : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional II
  have objects (t : ℝ) : ∃ Z : Type, ∃ _ : MetricSpace Z, ∃ a : G → Z,
      ∀ x y, riemannianEDistOf (g t) x y = edist (a x) (a y) := by
    let : PseudoMetricSpace G := (g t).toPseudoMetricSpace
    refine ⟨UniformSpace.Completion G, inferInstance,
      fun x => (x : UniformSpace.Completion G), ?_⟩
    intro x y
    rw [UniformSpace.Completion.edist_eq, (g t).toPseudoMetricSpace_edist]
  choose Z m a ha using objects
  have eq (t : ℝ) (x y : G) : dist (a t x) (a t y) = (riemannianEDistOf (g t) x y).toReal := by
    rw [dist_edist, ha]
  have paths := intrinsic_curves (g 0) (a 0) (eq 0)
  have hupper := upper_partition paths (a := a)
    (open_local_upper tr (a 0) a (ha 0)
      (Eventually.of_forall fun t x y => (eq t x y).le))
  intro x y ε hε
  filter_upwards [hupper x y ε hε] with t ht
  simpa only [eq] using ht

end MMPCheck.Projective
end

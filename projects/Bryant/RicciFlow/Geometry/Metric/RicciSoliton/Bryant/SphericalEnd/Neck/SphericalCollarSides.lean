/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.CollarSeparation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.PointedLimits
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.DeckCovering
import DifferentialGeometry.Topology.Manifold.BicollarComponents

/-!
# Two sides of the spherical necks

Nearby concentration balls overlap. With the short central bands contained in
these balls and the sixfold balls contained in the long chart regions, continuity
of the radii gives the two collar inclusions used in the separation theorem.
A positive scalar function whose size tends uniformly to zero on some bands
forces them to miss each compact set. The two complement components then have
the same middle sphere as frontier.
-/

open Set Metric Filter Function Topology DifferentialGeometry
open scoped Topology ContinuousMap
noncomputable section

namespace BryantBlueprint.SphericalEnd

variable {T X A : Type*} [TopologicalSpace T] [MetricSpace X]

private theorem subset_ball_six_of_inter {x y : X} {r s : ℝ} (hrs : r < 2 * s)
    (h : (ball x r ∩ ball y s).Nonempty) : ball x r ⊆ ball y (6 * s) := by
  obtain ⟨p, hpx, hpy⟩ := h
  intro z hz
  have hxy := dist_triangle x p y
  rw [dist_comm x p] at hxy
  have hzy := dist_triangle z x y
  change dist p x < r at hpx
  change dist p y < s at hpy
  change dist z x < r at hz
  change dist z y < 6 * s
  linarith [show 0 ≤ dist p y from dist_nonneg]

/-- The moving concentration balls are contained in sixfold enlargements of one
another near every parameter, even if the center choices are discontinuous. -/
theorem eventually_ball_subset_six_of_overlap (z : T → X) (r : T → ℝ)
    (hr : Continuous r) (hp : ∀ i, 0 < r i)
    (ho : ∀ i, ∀ᶠ j in 𝓝 i, (ball (z i) (r i) ∩ ball (z j) (r j)).Nonempty) (i : T) :
    ∀ᶠ j in 𝓝 i, ball (z i) (r i) ⊆ ball (z j) (6 * r j) ∧
      ball (z j) (r j) ⊆ ball (z i) (6 * r i) := by
  have hlt : r i < 2 * r i := by linarith [hp i]
  filter_upwards [ho i, hr.continuousAt.eventually_lt_const hlt,
    ((continuous_const.mul hr).continuousAt (x := i)).eventually_const_lt hlt] with j hj h1 h2
  exact ⟨subset_ball_six_of_inter h2 hj, subset_ball_six_of_inter h1 (by rwa [inter_comm])⟩

/-- Central bands are mutually contained in the nearby long charts if their
concentration balls overlap and the sixfold balls are in the chart images. -/
theorem eventually_collarBand_subset_of_balls {e : T → A × ℝ → X}
    (z : T → X) (r : T → ℝ) (hr : Continuous r) (hp : ∀ i, 0 < r i)
    (hsmall : ∀ i, collarBand (e i) ⊆ ball (z i) (r i))
    (hbig : ∀ i, ball (z i) (6 * r i) ⊆ range (e i))
    (ho : ∀ i, ∀ᶠ j in 𝓝 i, (ball (z i) (r i) ∩ ball (z j) (r j)).Nonempty) (i : T) :
    ∀ᶠ j in 𝓝 i, collarBand (e i) ⊆ range (e j) ∧ collarBand (e j) ⊆ range (e i) := by
  filter_upwards [eventually_ball_subset_six_of_overlap z r hr hp ho i] with j hj
  exact ⟨((hsmall i).trans hj.1).trans (hbig j), ((hsmall j).trans hj.2).trans (hbig i)⟩

omit [TopologicalSpace T] in
/-- Positive continuous curvature on compact sets and arbitrarily small curvature
on the middle bands force each compact set to miss a whole band. -/
theorem exists_disjoint_collarBand_of_curvature {e : T → A × ℝ → X}
    {R : X → ℝ} (hc : Continuous R) (hp : ∀ x, 0 < R x)
    (hsmall : ∀ ε > 0, ∃ j, ∀ x ∈ collarBand (e j), R x < ε)
    (K : Set X) (hK : IsCompact K) : ∃ j, Disjoint K (collarBand (e j)) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨j, _⟩ := hsmall 1 one_pos
    exact ⟨j, by simp⟩
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  obtain ⟨j, hj⟩ := hsmall (R x) (hp x)
  exact ⟨j, disjoint_left.mpr fun y hy hy' => (hj y hy').not_ge (hmin hy)⟩

/-- A long spherical collar in this family has exactly two sides. These are
disjoint connected open sets whose union is the entire complement, and the common
frontier of both is the actual embedded middle three-sphere. -/
theorem exists_spherical_collar_sides [ConnectedSpace X] [LocallyPathConnectedSpace X]
    [PreconnectedSpace T] (e : T → RoundLink × ℝ → X) (he : ∀ i, IsOpenEmbedding (e i))
    (z : T → X) (r : T → ℝ) (hr : Continuous r) (hp : ∀ i, 0 < r i)
    (hsmall : ∀ i, collarBand (e i) ⊆ ball (z i) (r i))
    (hbig : ∀ i, ball (z i) (6 * r i) ⊆ range (e i))
    (ho : ∀ i, ∀ᶠ j in 𝓝 i, (ball (z i) (r i) ∩ ball (z j) (r j)).Nonempty)
    {R : X → ℝ} (hc : Continuous R) (hpos : ∀ x, 0 < R x)
    (hcurv : ∀ ε > 0, ∃ j, ∀ x ∈ collarBand (e j), R x < ε) (i : T) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧ Disjoint U V ∧
      U ∪ V = (range (fun a => e i (a, 0)))ᶜ ∧
      frontier U = range (fun a => e i (a, 0)) ∧ frontier V = range (fun a => e i (a, 0)) := by
  let : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
  let : SimplyConnectedSpace RoundLink :=
    Geometry.RoundSphereQuotient.simplyConnectedSpace_sphere_of_one_lt (n := 3) (by norm_num)
  let eqv : RoundLink × ℝ ≃ₕ RoundLink :=
    ((ContinuousMap.HomotopyEquiv.refl RoundLink).prodCongr
      (ContractibleSpace.hequiv_unit ℝ).some).trans
      (Homeomorph.prodUnique RoundLink Unit).toHomotopyEquiv
  let : SimplyConnectedSpace (RoundLink × ℝ) := eqv.simplyConnectedSpace
  let : LocallyPathConnectedSpace RoundLink :=
    ChartedSpace.locallyPathConnectedSpace (Euc 3) RoundLink
  have hsep := not_isPreconnected_compl_middle_of_escaping_collars e he
    (eventually_collarBand_subset_of_balls z r hr hp hsmall hbig ho)
    (exists_disjoint_collarBand_of_curvature hc hpos hcurv) i
  let c : DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar (fun a => e i (a, 0)) :=
    ⟨e i, he i, fun _ => rfl⟩
  have h : ¬IsConnected c.complement := fun hconn => hsep hconn.isPreconnected
  exact ⟨c.negativeSide, c.positiveSide, c.isOpen_negativeSide, c.isOpen_positiveSide,
    c.isConnected_negativeSide, c.isConnected_positiveSide,
    c.disjoint_negativeSide_positiveSide_of_disconnected h,
    c.complement_eq_negativeSide_union_positiveSide.symm,
    c.frontier_negativeSide_of_disconnected h, c.frontier_positiveSide_of_disconnected h⟩

end BryantBlueprint.SphericalEnd

/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.InnerProductSpace.RegraphBall
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Direct covered-disk bounds for the retained update image

The shared primary consumes direct bounds of the already retained graph on
the covered disk. The existing recurrence consumer derives those bounds and
calls it once. This also admits the full-coverage reset estimates without
introducing the old height and slope into their budgets. The same physical image
and first-order regraph are retained.

The chart is only an open partial homeomorphism because this consumer transports
exact physical images, while its differentiability assertions concern coordinate
graphs. A supplied smooth normal chart specializes through its existing coercion.
Qmap remains the same actual physical update throughout. No statement identifies
this fixed-chart affine change with a change of normal-chart center. Assigned
plane gap/origin estimates and numerical budgets remain inputs.

Source: Chow--Jiang--Naber, revision 2026-10-30-v205, Chapter6,
`c:reifenberg:intrinsic_fixed_chart_regraph` and
`c:reifenberg:intrinsic_full_graph_buffer`;
`e:reifenberg:intrinsic_regraph_reset_budgets`;
IntrinsicAverageGraphLocalization and the partial-coverage recurrence.
-/

open Set Metric
open scoped NNReal ContDiff
noncomputable section

namespace Submodule

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M]
  (P N : Submodule ℝ E) [CompleteSpace P] [CompleteSpace N]

local instance : NormedSpace ℝ P := P.normedSpace
local instance : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
local instance : NormedSpace ℝ N := N.normedSpace
local instance : NormedSpace ℝ Nᗮ := Nᗮ.normedSpace

/-- Regraph the same parametrized update image in one fixed chart, using
first-order bounds for its retained graph on the covered disk. The coordinate
parametrization need not itself be a graph. -/
theorem exists_regraph_update_image_on_smaller_disk
    (Fb : OpenPartialHomeomorph E M) (Qmap : M → M) (a b : E)
    (R : P → E) (gamma : P → Pᗮ) (U : Set P)
    {sigma : ℝ} {B H0 G delta : ℝ≥0}
    (hsigma : 0 < sigma)
    (hsmall : (H0 + 2 * G + 4 * B) * delta ≤ 1 / 100000)
    (horigin : ‖a - b‖ ≤ ((G * delta : ℝ≥0) : ℝ) * sigma)
    (hgap : ‖P.starProjection - N.starProjection‖ ≤ (G * delta : ℝ≥0)) :
    let Sb : E → E := fun w => Fb.symm (Qmap (Fb w))
    let H : P → P := fun x => P.orthogonalProjectionOnto (Sb (R x) - a)
    let W := ball (0 : P) (2 * sigma / 3)
    let V := ball (0 : N) (sigma / 2)
    let J : P → N := fun x =>
      N.orthogonalProjectionOnto (a - b + (x : E) + (gamma x : E))
    let A : ℝ≥0 := H0 + 2 * G + 4 * B
    ContDiffOn ℝ 1 gamma W →
    (∀ x ∈ U, gamma (H x) = Pᗮ.orthogonalProjectionOnto (Sb (R x) - a)) →
    (∀ x ∈ U, Qmap (Fb (R x)) ∈ Fb.target) →
    W ⊆ H '' U →
    (∀ y ∈ W, ‖gamma y‖ ≤ ((H0 * delta : ℝ≥0) : ℝ) * sigma ∧
      ‖fderiv ℝ gamma y‖ ≤ (2 * B * delta : ℝ≥0)) →
    W ⊆ H '' U ∧ LipschitzOnWith (2 * B * delta) gamma W ∧
      ∃ g : N → Nᗮ,
        ContDiffOn ℝ 1 g (J '' W) ∧ IsOpen (J '' W) ∧
        closedBall (0 : N) (sigma / 2) ⊆ J '' W ∧
        ContDiffOn ℝ 1 g V ∧ LipschitzOnWith (A * delta) g V ∧
        (fun x : P => a + (x : E) + (gamma x : E)) '' W =
          (fun y : N => b + (y : E) + (g y : E)) '' (J '' W) ∧
        (∀ x ∈ W, g (J x) =
          Nᗮ.orthogonalProjectionOnto (a - b + (x : E) + (gamma x : E))) ∧
        (∀ y ∈ V, ‖g y‖ ≤ ((A * delta : ℝ≥0) : ℝ) * sigma ∧
          ‖fderiv ℝ g y‖ ≤ (A * delta : ℝ≥0)) ∧
        MapsTo (fun y : N => b + (y : E) + (g y : E)) (J '' W) Fb.source ∧
        (fun x => Qmap (Fb (R x))) '' (U ∩ H ⁻¹' W) =
          (fun y : N => Fb (b + (y : E) + (g y : E))) '' (J '' W) ∧
        (fun y : N => Fb (b + (y : E) + (g y : E))) '' V ⊆
          (fun x => Qmap (Fb (R x))) '' U := by
  let Sb : E → E := fun w => Fb.symm (Qmap (Fb w))
  let H : P → P := fun x => P.orthogonalProjectionOnto (Sb (R x) - a)
  let W := ball (0 : P) (2 * sigma / 3)
  let V := ball (0 : N) (sigma / 2)
  let J : P → N := fun x =>
    N.orthogonalProjectionOnto (a - b + (x : E) + (gamma x : E))
  let A : ℝ≥0 := H0 + 2 * G + 4 * B
  dsimp only
  intro hgammaW hparam htarget hW hbounds
  have hgammaLip : LipschitzOnWith (2 * B * delta) gamma W :=
    (convex_ball (0 : P) (2 * sigma / 3)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => (hgammaW.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
        (by norm_num))
      (fun y hy => NNReal.coe_le_coe.mp (hbounds y hy).2)
  obtain ⟨g, hg, himage, hnewparam, hcovered, hgV, _hnew, hnewbounds, hopen, _hupgrade⟩ :=
    P.exists_regraph_on_smaller_ball_with_fderiv_bound N a b
      hsigma hsmall horigin hgap hgammaW (by norm_num)
      (fun y hy => (hbounds y hy).1) (fun y hy => (hbounds y hy).2)
  have hgLip : LipschitzOnWith (A * delta) g V :=
    (convex_ball (0 : N) (sigma / 2)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => (hgV.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
        (by norm_num))
      (fun y hy => NNReal.coe_le_coe.mp (hnewbounds y hy).2)
  have hgraph (x : P) (hx : x ∈ U) :
      a + (H x : E) + (gamma (H x) : E) = Sb (R x) := by
    rw [hparam x hx]
    change a + P.starProjection (Sb (R x) - a) +
      Pᗮ.starProjection (Sb (R x) - a) = _
    rw [add_assoc, P.starProjection_add_starProjection_orthogonal]
    abel
  have hreal (x : P) (hx : x ∈ U) : Fb (Sb (R x)) = Qmap (Fb (R x)) :=
    Fb.right_inv (htarget x hx)
  have holdsource : MapsTo (fun y : P => a + (y : E) + (gamma y : E))
      (H '' U) Fb.source := by
    rintro y ⟨x, hx, rfl⟩
    change a + (H x : E) + (gamma (H x) : E) ∈ Fb.source
    rw [hgraph x hx]
    exact Fb.map_target (htarget x hx)
  have hnewsource : MapsTo (fun y : N => b + (y : E) + (g y : E))
      (J '' W) Fb.source := by
    intro y hy
    have hz : b + (y : E) + (g y : E) ∈
        (fun x : P => a + (x : E) + (gamma x : E)) '' W := by
      rw [himage]
      exact ⟨y, hy, rfl⟩
    obtain ⟨x, hx, heq⟩ := hz
    change b + (y : E) + (g y : E) ∈ Fb.source
    rw [← heq]
    exact holdsource (hW hx)
  have hcut : (fun x => Qmap (Fb (R x))) '' (U ∩ H ⁻¹' W) =
      (fun y : P => Fb (a + (y : E) + (gamma y : E))) '' W := by
    ext q
    constructor
    · rintro ⟨x, ⟨hx, hxW⟩, rfl⟩
      refine ⟨H x, hxW, ?_⟩
      change Fb (a + (H x : E) + (gamma (H x) : E)) = Qmap (Fb (R x))
      rw [hgraph x hx, hreal x hx]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hW hy
      refine ⟨x, ⟨hx, hy⟩, ?_⟩
      change Qmap (Fb (R x)) = Fb (a + (H x : E) + (gamma (H x) : E))
      rw [hgraph x hx, hreal x hx]
  have hphysical : (fun x => Qmap (Fb (R x))) '' (U ∩ H ⁻¹' W) =
      (fun y : N => Fb (b + (y : E) + (g y : E))) '' (J '' W) := by
    rw [hcut]
    change (Fb ∘ (fun y : P => a + (y : E) + (gamma y : E))) '' W =
      (Fb ∘ (fun y : N => b + (y : E) + (g y : E))) '' (J '' W)
    rw [image_comp, image_comp, himage]
  refine ⟨hW, hgammaLip, g, hg, hopen, hcovered, hgV, hgLip, himage,
    hnewparam, hnewbounds, hnewsource, hphysical, ?_⟩
  have hV : V ⊆ J '' W := ball_subset_closedBall.trans hcovered
  calc
    (fun y : N => Fb (b + (y : E) + (g y : E))) '' V ⊆
        (fun y : N => Fb (b + (y : E) + (g y : E))) '' (J '' W) := image_mono hV
    _ = (fun x => Qmap (Fb (R x))) '' (U ∩ H ⁻¹' W) := hphysical.symm
    _ ⊆ (fun x => Qmap (Fb (R x))) '' U := image_mono inter_subset_left

/-- Consume the same retained graph and recurrence of an actual update in a
fixed chart. The new graph is constructed once on the actual projected disk;
its full physical image is exactly the corresponding restricted original
update image. Only first derivatives enter this construction. -/
theorem exists_regraph_retained_update_on_smaller_disk
    (Fb : OpenPartialHomeomorph E M) (Qmap : M → M) (a b : E)
    (u gamma : P → Pᗮ) (U : Set P)
    {s tau sigma h eps : ℝ} {d0 e0 M0 c B H0 G delta : ℝ≥0}
    (hsigma : 0 < sigma) (htau : 0 ≤ tau)
    (hclosed : closedBall (0 : P) tau ⊆ U)
    (hsmall : (H0 + 2 * G + 4 * B) * delta ≤ 1 / 100000)
    (horigin : ‖a - b‖ ≤ ((G * delta : ℝ≥0) : ℝ) * sigma)
    (hgap : ‖P.starProjection - N.starProjection‖ ≤ (G * delta : ℝ≥0))
    (hheightBudget : (h + (d0 : ℝ) + (e0 : ℝ)) * s ≤
      ((H0 * delta : ℝ≥0) : ℝ) * sigma)
    (hslopeBudget : (eps + 2 * (M0 : ℝ) * h + (c : ℝ)) / (1 - (c : ℝ)) ≤
      (2 * B * delta : ℝ≥0))
    (hradius : 2 * sigma / 3 ≤
      (1 - (c : ℝ)) * tau - ((d0 + e0 : ℝ≥0) : ℝ) * s) :
    let R : P → E := fun x => a + (x : E) + (u x : E)
    let Sb : E → E := fun w => Fb.symm (Qmap (Fb w))
    let H : P → P := fun x => P.orthogonalProjectionOnto (Sb (R x) - a)
    let W := ball (0 : P) (2 * sigma / 3)
    let V := ball (0 : N) (sigma / 2)
    let J : P → N := fun x =>
      N.orthogonalProjectionOnto (a - b + (x : E) + (gamma x : E))
    let A : ℝ≥0 := H0 + 2 * G + 4 * B
    ContDiffOn ℝ 1 gamma (H '' U) →
    (∀ x ∈ U, gamma (H x) = Pᗮ.orthogonalProjectionOnto (Sb (R x) - a)) →
    (∀ x ∈ U, Qmap (Fb (R x)) ∈ Fb.target) →
    (∀ x ∈ U, ‖u x‖ ≤ h * s) →
    (∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ eps) →
    (∀ x ∈ U, ∀ (h' eps' : ℝ), ‖u x‖ ≤ h' * s → ‖fderiv ℝ u x‖ ≤ eps' →
      ‖gamma (H x)‖ ≤ (h' + (d0 : ℝ) + (e0 : ℝ)) * s ∧
      ‖fderiv ℝ gamma (H x)‖ ≤
        (eps' + 2 * (M0 : ℝ) * h' + (c : ℝ)) / (1 - (c : ℝ))) →
    (∀ (v : P) (t : ℝ), 0 ≤ t → closedBall v t ⊆ U →
      closedBall v ((1 - (c : ℝ)) * t - ((d0 + e0 : ℝ≥0) : ℝ) * s) ⊆ H '' U) →
    W ⊆ H '' U ∧ LipschitzOnWith (2 * B * delta) gamma W ∧
      ∃ g : N → Nᗮ,
        ContDiffOn ℝ 1 g (J '' W) ∧ IsOpen (J '' W) ∧
        closedBall (0 : N) (sigma / 2) ⊆ J '' W ∧
        ContDiffOn ℝ 1 g V ∧ LipschitzOnWith (A * delta) g V ∧
        (fun x : P => a + (x : E) + (gamma x : E)) '' W =
          (fun y : N => b + (y : E) + (g y : E)) '' (J '' W) ∧
        (∀ x ∈ W, g (J x) =
          Nᗮ.orthogonalProjectionOnto (a - b + (x : E) + (gamma x : E))) ∧
        (∀ y ∈ V, ‖g y‖ ≤ ((A * delta : ℝ≥0) : ℝ) * sigma ∧
          ‖fderiv ℝ g y‖ ≤ (A * delta : ℝ≥0)) ∧
        MapsTo (fun y : N => b + (y : E) + (g y : E)) (J '' W) Fb.source ∧
        (fun x => Qmap (Fb (R x))) '' (U ∩ H ⁻¹' W) =
          (fun y : N => Fb (b + (y : E) + (g y : E))) '' (J '' W) ∧
        (fun y : N => Fb (b + (y : E) + (g y : E))) '' V ⊆
          (fun x => Qmap (Fb (R x))) '' U := by
  let R : P → E := fun x => a + (x : E) + (u x : E)
  let Sb : E → E := fun w => Fb.symm (Qmap (Fb w))
  let H : P → P := fun x => P.orthogonalProjectionOnto (Sb (R x) - a)
  let W := ball (0 : P) (2 * sigma / 3)
  dsimp only
  intro hgamma hparam htarget hu0 hu1 hrec hcover
  have hW : W ⊆ H '' U :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hradius)).trans
      (hcover 0 tau htau hclosed)
  have hbounds (y : P) (hy : y ∈ W) :
      ‖gamma y‖ ≤ ((H0 * delta : ℝ≥0) : ℝ) * sigma ∧
      ‖fderiv ℝ gamma y‖ ≤ (2 * B * delta : ℝ≥0) := by
    obtain ⟨x, hx, rfl⟩ := hW hy
    obtain ⟨hh, hd⟩ := hrec x hx h eps (hu0 x hx) (hu1 x hx)
    exact ⟨hh.trans hheightBudget, hd.trans hslopeBudget⟩
  exact P.exists_regraph_update_image_on_smaller_disk N Fb Qmap a b R gamma U
    hsigma hsmall horigin hgap (hgamma.mono hW) hparam htarget hW hbounds

/-- The actual full-coverage reset gives a new reference-plane graph without
charging old height or old slope again. The disk is covered by the actual
full-cutoff subset A_cov, rather than only by the larger old parameter set U. -/
theorem exists_regraph_update_from_full_coverage_reset
    (Fb : OpenPartialHomeomorph E M) (Qmap : M → M) (a b : E)
    (u gamma : P → Pᗮ) (U A_cov : Set P) (hAU : A_cov ⊆ U)
    {s sigma : ℝ} {d0 e0 c B H0 G delta : ℝ≥0}
    (hsigma : 0 < sigma)
    (hsmall : (H0 + 2 * G + 4 * B) * delta ≤ 1 / 100000)
    (horigin : ‖a - b‖ ≤ ((G * delta : ℝ≥0) : ℝ) * sigma)
    (hgap : ‖P.starProjection - N.starProjection‖ ≤ (G * delta : ℝ≥0))
    (hheightBudget : ((d0 : ℝ) + (e0 : ℝ)) * s ≤
      ((H0 * delta : ℝ≥0) : ℝ) * sigma)
    (hslopeBudget : (c : ℝ) / (1 - (c : ℝ)) ≤
      (2 * B * delta : ℝ≥0)) :
    let R : P → E := fun x => a + (x : E) + (u x : E)
    let Sb : E → E := fun w => Fb.symm (Qmap (Fb w))
    let H : P → P := fun x => P.orthogonalProjectionOnto (Sb (R x) - a)
    let W := ball (0 : P) (2 * sigma / 3)
    let V := ball (0 : N) (sigma / 2)
    let J : P → N := fun x =>
      N.orthogonalProjectionOnto (a - b + (x : E) + (gamma x : E))
    let A : ℝ≥0 := H0 + 2 * G + 4 * B
    ContDiffOn ℝ 1 gamma (H '' U) →
    (∀ x ∈ U, gamma (H x) = Pᗮ.orthogonalProjectionOnto (Sb (R x) - a)) →
    (∀ x ∈ U, Qmap (Fb (R x)) ∈ Fb.target) →
    W ⊆ H '' A_cov →
    (∀ x ∈ A_cov, ‖gamma (H x)‖ ≤ ((d0 : ℝ) + (e0 : ℝ)) * s ∧
      ‖fderiv ℝ gamma (H x)‖ ≤ (c : ℝ) / (1 - (c : ℝ))) →
    W ⊆ H '' U ∧ LipschitzOnWith (2 * B * delta) gamma W ∧
      ∃ g : N → Nᗮ,
        ContDiffOn ℝ 1 g (J '' W) ∧ IsOpen (J '' W) ∧
        closedBall (0 : N) (sigma / 2) ⊆ J '' W ∧
        ContDiffOn ℝ 1 g V ∧ LipschitzOnWith (A * delta) g V ∧
        (fun x : P => a + (x : E) + (gamma x : E)) '' W =
          (fun y : N => b + (y : E) + (g y : E)) '' (J '' W) ∧
        (∀ x ∈ W, g (J x) =
          Nᗮ.orthogonalProjectionOnto (a - b + (x : E) + (gamma x : E))) ∧
        (∀ y ∈ V, ‖g y‖ ≤ ((A * delta : ℝ≥0) : ℝ) * sigma ∧
          ‖fderiv ℝ g y‖ ≤ (A * delta : ℝ≥0)) ∧
        MapsTo (fun y : N => b + (y : E) + (g y : E)) (J '' W) Fb.source ∧
        (fun x => Qmap (Fb (R x))) '' (U ∩ H ⁻¹' W) =
          (fun y : N => Fb (b + (y : E) + (g y : E))) '' (J '' W) ∧
        (fun y : N => Fb (b + (y : E) + (g y : E))) '' V ⊆
          (fun x => Qmap (Fb (R x))) '' U := by
  let R : P → E := fun x => a + (x : E) + (u x : E)
  let Sb : E → E := fun w => Fb.symm (Qmap (Fb w))
  let H : P → P := fun x => P.orthogonalProjectionOnto (Sb (R x) - a)
  let W := ball (0 : P) (2 * sigma / 3)
  dsimp only
  intro hgamma hparam htarget hWcov hreset
  have hW : W ⊆ H '' U := hWcov.trans (image_mono hAU)
  have hbounds (y : P) (hy : y ∈ W) :
      ‖gamma y‖ ≤ ((H0 * delta : ℝ≥0) : ℝ) * sigma ∧
      ‖fderiv ℝ gamma y‖ ≤ (2 * B * delta : ℝ≥0) := by
    obtain ⟨x, hx, rfl⟩ := hWcov hy
    obtain ⟨hh, hd⟩ := hreset x hx
    exact ⟨hh.trans hheightBudget, hd.trans hslopeBudget⟩
  exact P.exists_regraph_update_image_on_smaller_disk N Fb Qmap a b R gamma U
    hsigma hsmall horigin hgap (hgamma.mono hW) hparam htarget hW hbounds

end Submodule

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.NormalChart
import DifferentialGeometry.Geometry.Metric.PolarCoordinates

/-! # Normal coordinates for a spherical potential end

Law, §2.1, uses the transported level-set parameterization on the product of the link
with a height interval.  The end estimates in this project use Euclidean exterior
coordinates.  We compose with the inverse of Qin's Euclidean polar diffeomorphism,
including its differential in the radial direction.
-/

noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)
local notation "S" => Metric.sphere (0 : Euc 4) 1
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩

set_option backward.isDefEq.respectTransparency false in
private theorem polarInverse_radial {x : Euc 4} (hx : x ≠ 0) :
    let e := euclideanPolarDiffeomorph (E := Euc 4) (n := 3)
    mfderiv I₄ P e.symm x (‖x‖⁻¹ • x) = (0, 1) := by
  let e := euclideanPolarDiffeomorph (E := Euc 4) (n := 3)
  let q := e.symm x
  have hx' : x ∈ e.target := hx
  have hq : q ∈ e.source := e.map_target hx'
  have heq : e q = x := e.right_inv hx'
  have haxis : mfderiv P I₄ e q (0, 1) = ‖x‖⁻¹ • x := by
    change mfderiv P I₄ euclideanPolarMap q (0, 1) = _
    rw [euclideanPolarMap_mfderiv (n := 3) q (0, 1)]
    simp only [one_smul, map_zero, smul_zero, add_zero]
    exact euclideanPolarDiffeomorph_symm_fst_val (E := Euc 4) (n := 3) hx
  have hloc : (e.symm ∘ e : S × ℝ → S × ℝ) =ᶠ[𝓝 q] id := by
    filter_upwards [e.open_source.mem_nhds hq] with y hy
    exact e.left_inv hy
  have h := (mfderiv_comp q (e.symm.mdifferentiableAt (by simp) (e.map_source hq))
    (e.mdifferentiableAt (by simp) hq)).symm.trans (hloc.mfderiv_eq (I := P) (I' := P))
  rw [mfderiv_id] at h
  have h' := congrArg (fun D => (D : TangentSpace P q →L[ℝ] TangentSpace P q) (0, 1)) h
  change mfderiv I₄ P e.symm (e q) (mfderiv P I₄ e q (0, 1)) = (0, 1) at h'
  rw [haxis] at h'
  rw [heq] at h'
  exact h'

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

set_option backward.isDefEq.respectTransparency false in
/-- The fixed product identification by the flow of `∇f / (1 - R)` gives the normal
Euclidean end chart at the same height, with the same parameterization of the link. -/
def ofPolarFlow (a : ℝ) (ha : 0 < a) (F : PartialDiffeomorph P I₄ (S × ℝ) M ∞)
    (hsource : F.source = {q | a < q.2}) (htarget : F.target = {p | a < f p})
    (hheight : ∀ q ∈ F.source, f (F q) = q.2)
    (hflow : ∀ q ∈ F.source, mfderiv P I₄ F q (0, 1) =
      (1 - metricScalarAt g (F q))⁻¹ • gradFun g f (F q)) :
    NormalEndChart g f := by
  let e := euclideanPolarDiffeomorph (E := Euc 4) (n := 3)
  let C := e.symm.trans F
  have hsrc : C.source = {x | a < ‖x‖} := by
    ext x
    change (x ∈ e.target ∧ e.symm x ∈ F.source) ↔ a < ‖x‖
    rw [hsource]
    constructor
    · rintro ⟨hx, hs⟩
      exact (euclideanPolarDiffeomorph_symm_snd (n := 3) (x := x) hx) ▸ hs
    · intro hs
      have hx : x ≠ 0 := norm_pos_iff.mp (ha.trans hs)
      refine ⟨hx, ?_⟩
      change a < (e.symm x).2
      rwa [euclideanPolarDiffeomorph_symm_snd (n := 3) hx]
  refine {
    start := a, start_pos := ha, chart := C, source_eq := hsrc, target_eq := ?_,
    potential_eq := ?_, normal := ?_ }
  · ext p
    change (p ∈ F.target ∧ F.symm p ∈ e.source) ↔ a < f p
    constructor
    · rintro ⟨hp, _⟩
      exact show p ∈ {z | a < f z} from htarget ▸ hp
    · intro hp
      have hmem : p ∈ F.target := by rwa [htarget]
      have hq := F.map_target hmem
      rw [hsource] at hq
      exact ⟨hmem, ha.trans hq⟩
  · intro x hx
    have hmem : x ∈ e.target ∧ e.symm x ∈ F.source := hx
    exact (hheight _ hmem.2).trans (euclideanPolarDiffeomorph_symm_snd (n := 3) hmem.1)
  · intro x hx
    have hmem : x ∈ e.target ∧ e.symm x ∈ F.source := hx
    change mfderiv I₄ I₄ (F ∘ e.symm) x (‖x‖⁻¹ • x) = _
    rw [mfderiv_comp x (F.mdifferentiableAt (by simp) hmem.2)
      (e.symm.mdifferentiableAt (by simp) hmem.1)]
    change mfderiv P I₄ F (e.symm x) (mfderiv I₄ P e.symm x (‖x‖⁻¹ • x)) = _
    rw [polarInverse_radial hmem.1]
    exact hflow _ hmem.2

end BryantBlueprint.NormalEndChart

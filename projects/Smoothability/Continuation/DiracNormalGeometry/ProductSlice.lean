import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Fixed-base slices of product partial homeomorphisms that preserve the first coordinate. -/
noncomputable section
open Set
open scoped Manifold ContDiff
namespace OpenPartialHomeomorph
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (e : OpenPartialHomeomorph (X × Y) (X × Z))
  (h : ∀ p ∈ e.source, (e p).1 = p.1)

include h in
private theorem inverse_fst {q : X × Z} (hq : q ∈ e.target) :
    (e.symm q).1 = q.1 := by
  have hf := h (e.symm q) (e.map_target hq)
  rw [e.right_inv hq] at hf
  exact hf.symm

/-- Restrict a base-preserving product partial homeomorphism to one fixed basepoint. -/
def slice (x : X) : OpenPartialHomeomorph Y Z where
  toFun y := (e (x, y)).2
  invFun z := (e.symm (x, z)).2
  source := {y | (x, y) ∈ e.source}
  target := {z | (x, z) ∈ e.target}
  map_source' y hy := by
    have he : e (x, y) = (x, (e (x, y)).2) := Prod.ext (h _ hy) rfl
    exact he ▸ e.map_source hy
  map_target' z hz := by
    have he : e.symm (x, z) = (x, (e.symm (x, z)).2) :=
      Prod.ext (inverse_fst e h hz) rfl
    exact he ▸ e.map_target hz
  left_inv' y hy := by
    have hl := congrArg Prod.snd (e.left_inv hy)
    have he : e (x, y) = (x, (e (x, y)).2) := Prod.ext (h _ hy) rfl
    rw [he] at hl
    exact hl
  right_inv' z hz := by
    have hr := congrArg Prod.snd (e.right_inv hz)
    have he : e.symm (x, z) = (x, (e.symm (x, z)).2) :=
      Prod.ext (inverse_fst e h hz) rfl
    rw [he] at hr
    exact hr
  open_source := e.open_source.preimage (continuous_const.prodMk continuous_id)
  open_target := e.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun := (e.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => hy)).snd
  continuousOn_invFun := (e.continuousOn_symm.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => hz)).snd

@[simp] theorem slice_source (x : X) : (e.slice h x).source = {y | (x, y) ∈ e.source} := rfl
@[simp] theorem slice_target (x : X) : (e.slice h x).target = {z | (x, z) ∈ e.target} := rfl
@[simp] theorem slice_apply (x : X) (y : Y) : e.slice h x y = (e (x, y)).2 := rfl
@[simp] theorem slice_symm_apply (x : X) (z : Z) :
    (e.slice h x).symm z = (e.symm (x, z)).2 := rfl

section Smooth
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EX EY EZ : Type*} [NormedAddCommGroup EX] [NormedSpace 𝕜 EX]
  [NormedAddCommGroup EY] [NormedSpace 𝕜 EY] [NormedAddCommGroup EZ] [NormedSpace 𝕜 EZ]
  {HX HY HZ : Type*} [TopologicalSpace HX] [TopologicalSpace HY] [TopologicalSpace HZ]
  {IX : ModelWithCorners 𝕜 EX HX} {IY : ModelWithCorners 𝕜 EY HY}
  {IZ : ModelWithCorners 𝕜 EZ HZ} [ChartedSpace HX X] [ChartedSpace HY Y] [ChartedSpace HZ Z]
  {n : WithTop ℕ∞}

/-- Joint smoothness restricts to smoothness of each fixed-base slice. -/
theorem contMDiffOn_slice
    (he : ContMDiffOn (IX.prod IY) (IX.prod IZ) n e e.source) (x : X) :
    ContMDiffOn IY IZ n (e.slice h x) (e.slice h x).source :=
  contMDiff_snd.comp_contMDiffOn (he.comp
    ((contMDiff_const (c := x)).prodMk contMDiff_id).contMDiffOn (fun _ hy => hy))

/-- The same fixed-base inverse is smooth on its actual target. -/
theorem contMDiffOn_slice_symm
    (he : ContMDiffOn (IX.prod IZ) (IX.prod IY) n e.symm e.target) (x : X) :
    ContMDiffOn IZ IY n (e.slice h x).symm (e.slice h x).target :=
  contMDiff_snd.comp_contMDiffOn (he.comp
    ((contMDiff_const (c := x)).prodMk contMDiff_id).contMDiffOn (fun _ hz => hz))

end Smooth
end OpenPartialHomeomorph

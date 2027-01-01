import DifferentialGeometry.Geometry.Connection.ChartFrame.ChartLieBracket
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Lie brackets and related fields

Foundations of Riemannian Geometry. Lean 4.35.0-rc3.
DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.

The order is X(Yf) - Y(Xf). Relatedness is tested near a point,
and the target test functions only need to be smooth on a neighborhood.
-/

noncomputable section
open Bundle Manifold Set Filter VectorField
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Geometry.Connection

namespace FieldBrackets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {p : M} {X Y Z : ∀ x : M, TangentSpace I x} {f : M → ℝ}

/-- Apply a field to a scalar test. -/
def act (X : ∀ x : M, TangentSpace I x) (f : M → ℝ) (p : M) : ℝ :=
  mvfderiv (I := I) f p (X p)

theorem skew :
    mlieBracket I X Y p = - mlieBracket I Y X p :=
  mlieBracket_swap_apply

theorem both_zero (hX : X p = 0) (hY : Y p = 0) :
    mlieBracket I X Y p = 0 :=
  mlieBracket_eq_zero_of_eq_zero hX hY

variable [IsManifold I ∞ M]

section Algebra
variable [CompleteSpace E]

theorem smooth (hX : CMDiffAt ∞ (T% X) p) (hY : CMDiffAt ∞ (T% Y) p) :
    CMDiffAt ∞ (T% (mlieBracket I X Y)) p := by
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by simpa
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  exact hX.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY (by
    rw [minSmoothness_of_isRCLikeNormedField]
    simp)

theorem add_left (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) :
    mlieBracket I (X + Y) Z p = mlieBracket I X Z p + mlieBracket I Y Z p :=
  mlieBracket_add_left hX hY

theorem scale_left (hf : MDiffAt f p) (hX : MDiffAt (T% X) p) :
    mlieBracket I (f • X) Y p =
      - act Y f p • X p + f p • mlieBracket I X Y p :=
  mlieBracket_smul_left hf hX

theorem scale_right (hf : MDiffAt f p) (hY : MDiffAt (T% Y) p) :
    mlieBracket I X (f • Y) p =
      act X f p • Y p + f p • mlieBracket I X Y p :=
  mlieBracket_smul_right hf hY

theorem jacobi (hX : CMDiffAt ∞ (T% X) p) (hY : CMDiffAt ∞ (T% Y) p)
    (hZ : CMDiffAt ∞ (T% Z) p) :
    mlieBracket I X (mlieBracket I Y Z) p =
      mlieBracket I (mlieBracket I X Y) Z p + mlieBracket I Y (mlieBracket I X Z) p := by
  have : IsManifold I (minSmoothness ℝ 3) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have h : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  exact leibniz_identity_mlieBracket_apply (hX.of_le h) (hY.of_le h) (hZ.of_le h)

end Algebra

theorem commutator [I.Boundaryless] (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f p) :
    act (mlieBracket I X Y) f p = act X (act Y f) p - act Y (act X f) p :=
  mvfderiv_apply_mlieBracket hX hY hf
    (mem_interior_iff_mem_nhds.mpr (extChartAt_target_mem_nhds p))

theorem smooth_act {u : Set M} (hu : IsOpen u) (hp : p ∈ u)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f u) (hX : CMDiffAt ∞ (T% X) p) :
    ContMDiffAt I 𝓘(ℝ) ∞ (act X f) p := by
  have hT : ContMDiffOn I.tangent 𝓘(ℝ).tangent ∞ (tangentMapWithin I 𝓘(ℝ) f u)
      {z : TangentBundle I M | z.proj ∈ u} :=
    hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hu.uniqueMDiffOn
  have ho : IsOpen {z : TangentBundle I M | z.proj ∈ u} :=
    hu.preimage (contMDiff_proj (TangentSpace I) (n := ∞) (IB := I) (B := M) (F := E)).continuous
  have hL := (hT.contMDiffAt (ho.mem_nhds (show (T% X) p ∈ _ from hp))).comp p hX
  have hs : ContMDiff 𝓘(ℝ).tangent 𝓘(ℝ) ∞ (fun z : TangentBundle 𝓘(ℝ) ℝ => z.2) :=
    contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)
  apply ((hs _).comp p hL).congr_of_eventuallyEq
  filter_upwards [hu.mem_nhds hp] with q hq
  change act X f q = mfderivWithin I 𝓘(ℝ) f u q (X q)
  rw [mfderivWithin_of_mem_nhds (hu.mem_nhds hq)]
  rfl

theorem separated {v w : TangentSpace I p}
    (h : ∀ (u : Set M), IsOpen u → p ∈ u → ∀ g : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ g u →
      mvfderiv (I := I) g p v = mvfderiv (I := I) g p w) :
    v = w := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (V := E) (R := ℝ) (x := v) (y := w)).2 fun L => ?_
  let e := extChartAt I p
  have he : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source := by
    rw [show e.source = (chartAt H p).source from extChartAt_source I p]
    exact contMDiffOn_extChartAt (I := I) (x := p)
  have hp : p ∈ e.source := mem_extChartAt_source p
  have ho : IsOpen e.source := isOpen_extChartAt_source p
  have hv := h _ ho hp (L ∘ e) (L.contMDiff.comp_contMDiffOn he)
  unfold mvfderiv at hv
  rw [mfderiv_comp p L.hasMFDerivAt.mdifferentiableAt
        ((he.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)),
      L.hasMFDerivAt.mfderiv, mfderiv_extChartAt_self] at hv
  exact hv

omit [IsManifold I ∞ M] in
theorem local_action {k : M → ℝ} (he : f =ᶠ[𝓝 p] k) : act X f p = act X k p := by
  unfold act mvfderiv
  rw [he.mfderiv_eq]
  rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
variable {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
variable {F : M → N} {A B : ∀ y : N, TangentSpace J y} {g : N → ℝ}

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
theorem chain (hF : MDifferentiableAt I J F p)
    (h : mfderiv I J F p (X p) = A (F p)) (hg : MDifferentiableAt J 𝓘(ℝ) g (F p)) :
    act X (g ∘ F) p = act A g (F p) := by
  unfold act mvfderiv
  rw [mfderiv_comp p hg hF]
  simp only [ContinuousLinearMap.comp_apply, h]
  rfl

omit [IsManifold I ∞ M] in
theorem iterated {u : Set N} (hu : IsOpen u) (hp : F p ∈ u)
    (hg : ContMDiffOn J 𝓘(ℝ) ∞ g u) (hF : ∀ᶠ x in 𝓝 p, MDifferentiableAt I J F x)
    (hX : mfderiv I J F p (X p) = A (F p))
    (hY : ∀ᶠ x in 𝓝 p, mfderiv I J F x (Y x) = B (F x))
    (hB : CMDiffAt ∞ (T% B) (F p)) :
    act X (act Y (g ∘ F)) p = act A (act B g) (F p) := by
  have hd := hF.self_of_nhds
  have he : act Y (g ∘ F) =ᶠ[𝓝 p] act B g ∘ F := by
    filter_upwards [hF, hY, hd.continuousAt (hu.mem_nhds hp)] with x hFx hYx hx
    exact chain hFx hYx ((hg.contMDiffAt (hu.mem_nhds hx)).mdifferentiableAt (by simp))
  rw [← chain hd hX ((smooth_act hu hp hg hB).mdifferentiableAt (by simp))]
  exact local_action he

theorem related [I.Boundaryless] [J.Boundaryless]
    (hF : ContMDiff I J ∞ F)
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p)
    (hA : CMDiffAt ∞ (T% A) (F p)) (hB : CMDiffAt ∞ (T% B) (F p))
    (hXA : ∀ᶠ x in 𝓝 p, mfderiv I J F x (X x) = A (F x))
    (hYB : ∀ᶠ x in 𝓝 p, mfderiv I J F x (Y x) = B (F x)) :
    mfderiv I J F p (mlieBracket I X Y p) = mlieBracket J A B (F p) := by
  apply separated
  intro u hu hp g hg
  have hd : ∀ᶠ x in 𝓝 p, MDifferentiableAt I J F x :=
    Eventually.of_forall (hF.mdifferentiable (by simp))
  have hg' := hg.contMDiffAt (hu.mem_nhds hp)
  have ht : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have he := commutator hX hY ((hg'.comp p (hF p)).of_le ht)
  have h' := commutator (hA.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp))
    (hg'.of_le ht)
  rw [iterated hu hp hg hd hXA.self_of_nhds hYB hB,
      iterated hu hp hg hd hYB.self_of_nhds hXA hA, ← h'] at he
  unfold act mvfderiv at he
  rw [mfderiv_comp p (hg'.mdifferentiableAt (by simp)) hd.self_of_nhds] at he
  exact he

/-- The constant unit horizontal field. -/
def east (_ : ℝ × ℝ) : ℝ × ℝ := (1, 0)

/-- A vertical velocity equal to the abscissa. -/
def shear : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem shear_bracket (z : ℝ × ℝ) :
    mlieBracket 𝓘(ℝ, ℝ × ℝ) east shear z = (0, 1) := by
  have h := congrFun (mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := ℝ × ℝ)
    (V := east) (W := shear) (s := univ)) z
  refine h.trans ?_
  rw [lieBracketWithin_univ]
  change fderiv ℝ shear z (east z) - fderiv ℝ east z (shear z) = (0, 1)
  rw [shear.hasFDerivAt.fderiv, show fderiv ℝ east z = 0 from fderiv_const_apply (𝕜 := ℝ) (1, 0)]
  rw [zero_apply, sub_zero]
  rfl

/-- Follow the horizontal field for signed time s. -/
def shift (s : ℝ) (z : ℝ × ℝ) := (z.1 + s, z.2)

/-- Follow the vertical field for signed time t. -/
def slide (t : ℝ) (z : ℝ × ℝ) := (z.1, z.2 + t * z.1)

theorem two_orders (s t : ℝ) (z : ℝ × ℝ) :
    slide t (shift s z) - shift s (slide t z) = (0, s * t) := by
  ext <;> simp [shift, slide]
  ring

theorem four_moves (s t : ℝ) (z : ℝ × ℝ) :
    slide (-t) (shift (-s) (slide t (shift s z))) = (z.1, z.2 + s * t) := by
  ext <;> simp [shift, slide]
  ring

theorem missing_angle {r s : ℝ} (hr : 0 < r) (hs : 0 < r + s) (t : ℝ) :
    t / (r + s) - t / r = -(s * t) / (r * (r + s)) := by
  field_simp
  ring

end FieldBrackets

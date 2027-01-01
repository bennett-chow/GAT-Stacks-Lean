import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tangent bundles and the local smooth-function test for fields

Foundations of Riemannian Geometry. Lean 4.35.0-rc3.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.

All local assertions use total representatives. Values outside the open
neighborhood on which a hypothesis holds do not enter a derivative there.
-/

noncomputable section
open Bundle Set Filter ChartedSpace
open scoped Manifold ContDiff Topology

namespace SmoothFields

/-- The finite-dimensional real model for the base charts. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "I" => 𝓘(ℝ, E n)
variable [IsManifold 𝓘(ℝ, E n) ∞ M]
variable {p : M} {X Y : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x} {f g : M → ℝ}

/-- A section written as a map to the total space. -/
def lift (X : ∀ x : M, TangentSpace I x) (q : M) : TangentBundle I M := ⟨q, X q⟩

/-- The scalar rate in direction X. We interpret it for differentiable f. -/
def act (X : ∀ x : M, TangentSpace I x) (f : M → ℝ) (q : M) : ℝ :=
  NormedSpace.fromTangentSpace (𝕜 := ℝ) (f q) (mfderiv I 𝓘(ℝ) f q (X q))

/-- The finite family of scalar readings made with a single fixed local chart. -/
def components (p : M) (X : ∀ x : M, TangentSpace I x) (q : M) : Fin n → ℝ :=
  fun i => act X (fun z => chartAt (E n) p z i) q

omit [IsManifold I ∞ M] in
theorem projection (q : M) : (lift X q).proj = q := rfl

theorem smooth_projection :
    ContMDiff (I).tangent I ∞ (fun z : TangentBundle I M => z.proj) :=
  contMDiff_proj (TangentSpace I)

theorem smooth_zero :
    ContMDiff I (I).tangent ∞ (lift (M := M) (n := n) 0) :=
  contMDiff_zeroSection ℝ (TangentSpace I)

theorem smooth_tangent_map (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff (I).tangent 𝓘(ℝ).tangent ∞ (tangentMap I 𝓘(ℝ) f) :=
  hf.contMDiff_tangentMap (m := ∞) (by simp)

theorem smooth_act {u : Set M} (hu : IsOpen u) (hp : p ∈ u)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f u) (hX : ContMDiffAt I (I).tangent ∞ (lift X) p) :
    ContMDiffAt I 𝓘(ℝ) ∞ (act X f) p := by
  have hT : ContMDiffOn (I).tangent 𝓘(ℝ).tangent ∞ (tangentMapWithin I 𝓘(ℝ) f u)
      {z : TangentBundle I M | z.proj ∈ u} :=
    hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) (hu.uniqueMDiffOn)
  have ho : IsOpen {z : TangentBundle I M | z.proj ∈ u} :=
    hu.preimage (smooth_projection (M := M) (n := n)).continuous
  have hL := (hT.contMDiffAt (ho.mem_nhds (show lift X p ∈ _ from hp))).comp p hX
  have hs : ContMDiff 𝓘(ℝ).tangent 𝓘(ℝ) ∞ (fun z : TangentBundle 𝓘(ℝ) ℝ => z.2) :=
    contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)
  apply ((hs _).comp p hL).congr_of_eventuallyEq
  filter_upwards [hu.mem_nhds hp] with q hq
  change act X f q = mfderivWithin I 𝓘(ℝ) f u q (X q)
  rw [mfderivWithin_of_mem_nhds (hu.mem_nhds hq)]
  rfl

theorem reading_in_chart {q : M} (hq : q ∈ (chartAt (E n) p).source) (i : Fin n) :
    components p X q i =
      (trivializationAt (E n) (TangentSpace I) p (lift X q)).2 i := by
  let e := trivializationAt (E n) (TangentSpace I) p
  have hh : q ∈ e.baseSet := hq
  let L := EuclideanSpace.proj (𝕜 := ℝ) i
  have hc : MDifferentiableAt I I (chartAt (E n) p) q :=
    mdifferentiableAt_atlas (chart_mem_atlas _ _) hq
  change act X (L ∘ chartAt (E n) p) q = (e ⟨q, X q⟩).2 i
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hh, act,
    mfderiv_comp q L.hasMFDerivAt.mdifferentiableAt hc, L.hasMFDerivAt.mfderiv]
  unfold e
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hq]
  rfl

theorem smooth_of_components
    (h : ∀ i, ContMDiffAt I 𝓘(ℝ) ∞ (fun q => components p X q i) p) :
    ContMDiffAt I (I).tangent ∞ (lift X) p := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have hv : ContMDiffAt I 𝓘(ℝ, Fin n → ℝ) ∞ (components p X) p :=
    contMDiffAt_pi_space.mpr h
  unfold lift
  rw [contMDiffAt_section]
  apply ((e.symm.toContinuousLinearMap.contMDiff _).comp p hv).congr_of_eventuallyEq
  filter_upwards [(chartAt (E n) p).open_source.mem_nhds (mem_chart_source _ _)] with q hq
  ext i
  exact (reading_in_chart hq i).symm

theorem smooth_iff_tests :
    ContMDiffAt I (I).tangent ∞ (lift X) p ↔
      ∀ (u : Set M), IsOpen u → p ∈ u → ∀ f : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ f u →
        ContMDiffAt I 𝓘(ℝ) ∞ (act X f) p := by
  constructor
  · exact fun h u hu hp f hf => smooth_act hu hp hf h
  · intro h
    apply smooth_of_components
    intro i
    have he : ContMDiffOn I I ∞ (chartAt (E n) p) (chartAt (E n) p).source :=
      contMDiffOn_chart
    let L := EuclideanSpace.proj (𝕜 := ℝ) i
    exact h _ (chartAt (E n) p).open_source (mem_chart_source _ _)
      (L ∘ chartAt (E n) p) (L.contMDiff.comp_contMDiffOn he)

theorem linear_combination (hX : ContMDiffAt I (I).tangent ∞ (lift X) p)
    (hY : ContMDiffAt I (I).tangent ∞ (lift Y) p)
    (hf : ContMDiffAt I 𝓘(ℝ) ∞ f p) (hg : ContMDiffAt I 𝓘(ℝ) ∞ g p) :
    ContMDiffAt I (I).tangent ∞ (lift (f • X + g • Y)) p := by
  unfold lift at *
  exact (hf.smul_section hX).add_section (hg.smul_section hY)

omit [IsManifold I ∞ M] in
theorem linear_combination_act (a b : M → ℝ) (q : M) :
    act (a • X + b • Y) f q = a q * act X f q + b q * act Y f q := by
  unfold act
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f q))
    (mfderiv I 𝓘(ℝ) f q (a q • X q + b q • Y q)) = _
  simp only [map_add, map_smul, smul_eq_mul]

theorem smooth_iff_on {u : Set M} (hu : IsOpen u) :
    ContMDiffOn I (I).tangent ∞ (lift X) u ↔
      ∀ v : Set M, IsOpen v → ∀ f : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ f v →
        ContMDiffOn I 𝓘(ℝ) ∞ (act X f) (u ∩ v) := by
  constructor
  · intro h v hv f hf q hq
    have hX := h.contMDiffAt (hu.mem_nhds hq.1)
    exact (smooth_act hv hq.2 hf hX).contMDiffWithinAt
  · intro h q hq
    apply ContMDiffAt.contMDiffWithinAt
    apply smooth_iff_tests.mpr
    intro v hv hqv f hf
    exact (h v hv f hf).contMDiffAt ((hu.inter hv).mem_nhds ⟨hq, hqv⟩)

omit [IsManifold I ∞ M] in
theorem act_add (hf : MDifferentiableAt I 𝓘(ℝ) f p)
    (hg : MDifferentiableAt I 𝓘(ℝ) g p) :
    act X (f + g) p = act X f p + act X g p := by
  unfold act
  rw [mfderiv_add hf hg]
  rfl

omit [IsManifold I ∞ M] in
theorem act_product (hf : MDifferentiableAt I 𝓘(ℝ) f p)
    (hg : MDifferentiableAt I 𝓘(ℝ) g p) :
    act X (f * g) p = f p * act X g p + g p * act X f p := by
  have h := hf.hasMFDerivAt.mul hg.hasMFDerivAt
  unfold act
  rw [h.mfderiv]
  rfl

omit [IsManifold I ∞ M] in
theorem local_action
    (h : X p = Y p) (he : f =ᶠ[𝓝 p] g) : act X f p = act Y g p := by
  unfold act
  rw [h, he.mfderiv_eq]
  rfl

theorem smooth_iff_components :
    ContMDiffAt I (I).tangent ∞ (lift X) p ↔
      ∀ i, ContMDiffAt I 𝓘(ℝ) ∞ (fun q => components p X q i) p := by
  refine ⟨fun h i => ?_, smooth_of_components⟩
  have he : ContMDiffOn I I ∞ (chartAt (E n) p) (chartAt (E n) p).source :=
    contMDiffOn_chart
  let L := EuclideanSpace.proj (𝕜 := ℝ) i
  exact smooth_act (chartAt (E n) p).open_source (mem_chart_source _ _)
    (L.contMDiff.comp_contMDiffOn he) h

theorem values_agree (h : ∀ i, components p X p i = components p Y p i) : X p = Y p := by
  let e := trivializationAt (E n) (TangentSpace I) p
  have hp := mem_chart_source (E n) p
  have he : p ∈ e.baseSet := hp
  apply (e.linearEquivAt ℝ p he).injective
  ext i
  exact (reading_in_chart (X := X) hp i).symm.trans
    ((h i).trans (reading_in_chart (X := Y) hp i))

section Examples

/-- The positive unit tangent is (-y, x) at the point (x, y). -/
theorem unit_turn (x y : ℝ) (h : x^2 + y^2 = 1) :
    x * (-y) + y * x = 0 ∧ (-y)^2 + x^2 = 1 := by
  constructor
  · ring
  · rw [neg_sq, add_comm, h]

/-- Recover every tangent vector from one scalar reading. -/
theorem circle_components (x y a b : ℝ) (h : x^2 + y^2 = 1) (ht : x*a + y*b = 0) :
    a = (-y*a + x*b) * (-y) ∧ b = (-y*a + x*b) * x := by
  constructor
  · linear_combination x * ht - a * h
  · linear_combination y * ht - b * h

theorem square_rate (x v : ℝ) :
    HasDerivAt (fun t : ℝ => (x + t*v)^2) (2*x*v) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t*v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add x)
  simpa using h.fun_pow 2

theorem no_square_field : ¬ ∃ A : ℝ → ℝ, ∀ t : ℝ, A (t^2) = 2*t := by
  rintro ⟨A, h⟩
  have a := h 1
  have b := h (-1)
  norm_num at a b
  exact absurd (a.symm.trans b) (by norm_num)

end Examples

end SmoothFields

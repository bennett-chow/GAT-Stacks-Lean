/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import GridLimitInputs

/-! # Preservation of a directional Levi lower bound under compact convergence -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
open FCapacityCanonicalApproximation
local notation "JJ" => canonicalRealTangentJ (E := E) (M := G)

omit [FiniteDimensional ℂ E] in
private theorem continuous_diagonal (R : DifferentialForm I G 2) :
    Continuous (fun v : TangentBundle I G => R v.1 ![v.2, JJ v.1 v.2]) := by
  have cc := (R.contMDiff_twistedBilinear JJ).continuous.comp
    (FiberBundle.continuous_proj E (TangentSpace I : G → Type _))
  have both := Continuous.clm_bundle_apply₂
    (F₁ := E) (F₂ := E) (F₃ := ℝ) (E₁ := TangentSpace I (M := G))
    (E₂ := TangentSpace I (M := G)) (E₃ := Bundle.Trivial G ℝ)
    (b := fun p : TangentBundle I G => p.1) (ψ := fun p => R.twistedBilinear JJ p.1)
    (v := fun p => p.2) (w := fun p => p.2) cc continuous_id continuous_id
  have c : Continuous (fun v : TangentBundle I G => R.twistedBilinear JJ v.1 v.2 v.2) :=
    (continuous_snd.comp (Bundle.Trivial.homeomorphProd G ℝ).continuous).comp both
  simpa only [DifferentialForm.twistedBilinear_apply] using c

private theorem strict_gap {X : Type*} [TopologicalSpace X] {K : Set X} {x : X}
    (hc : IsCompact K) (hx : x ∈ interior K) {b : X → ℝ} (hb : Continuous b)
    (pos : ∀ y, y ≠ x → 0 < b y) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, y ∉ interior K → c ≤ b y := by
  by_cases h : (K \ interior K).Nonempty
  · obtain ⟨y, hy, le⟩ := (hc.diff isOpen_interior).exists_isMinOn h hb.continuousOn
    exact ⟨b y, pos y (fun e => hy.2 (e.symm ▸ hx)), fun z hz hn => le ⟨hz, hn⟩⟩
  exact ⟨1, one_pos, fun y hy hn => (h ⟨y, hy, hn⟩).elim⟩

/-- Contact occurs on a compact subset of the regular open fixed before
the index is chosen. The failed direction can vary with the contact point. -/
theorem contact_limit [T2Space G] [SigmaCompactSpace G] : ContactLimit E G := by
  intro L hL u p hp conv bounds x v
  by_contra! fail
  obtain ⟨b, sb, hb, nb⟩ := (isClosed_singleton (x := x)).isOpen_compl.exists_contMDiff_support_eq
    (n := ⊤) I
  have bx : b x = 0 := by
    by_contra h
    have : x ∈ Function.support b := h
    rw [sb] at this
    exact this rfl
  have pos (y) (h : y ≠ x) : 0 < b y := by
    refine lt_of_le_of_ne (nb y) (Ne.symm ?_)
    change y ∈ Function.support b
    rwa [sb]
  let P := manifoldDdc JJ p hp
  let H := manifoldDdc JJ b hb
  let D := fun r (w : TangentBundle I G) =>
    P w.1 ![w.2, JJ w.1 w.2] + r * H w.1 ![w.2, JJ w.1 w.2]
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, D r ⟨x, v⟩ < L ⟨x, v⟩ := by
    have c : Continuous (fun r : ℝ => D r ⟨x, v⟩) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact (c.continuousWithinAt (s := Ioi 0)).eventually
      (gt_mem_nhds (by simpa only [D, zero_mul, add_zero] using fail))
  have pr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr', less⟩ := (pr.and small).exists
  have cd : Continuous (D r) :=
    (continuous_diagonal P).add ((continuous_diagonal H).const_mul r)
  let U := {w : TangentBundle I G | D r w < L w}
  have ho := FiberBundle.isOpenMap_proj E (TangentSpace I (M := G)) U (isOpen_lt cd hL)
  let : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K, hc, hx, sub⟩ := exists_compact_subset ho ⟨⟨x, v⟩, less, rfl⟩
  obtain ⟨c, cp, gap⟩ := strict_gap hc hx hb.continuous pos
  have er : 0 < r * c / 3 := by positivity
  obtain ⟨i, ⟨hi, lo⟩, close⟩ := (bounds.and
    (Metric.tendstoUniformlyOn_iff.mp (conv K hc) _ er)).exists
  have h₁ := contMDiff_affine hi hp (-1) 0
  have h₂ := contMDiff_affine h₁ hb (-r) 0
  obtain ⟨y, hy, max⟩ := hc.exists_isMaxOn ⟨x, interior_subset hx⟩ h₂.continuous.continuousOn
  have inside : y ∈ interior K := by
    by_contra outside
    have le := max (interior_subset hx)
    have lm := close x (interior_subset hx)
    have rm := close y hy
    rw [Real.dist_eq, abs_lt] at lm rm
    change u i x + -1 * p x + 0 + -r * b x + 0 ≤ u i y + -1 * p y + 0 + -r * b y + 0 at le
    rw [bx] at le
    linarith only [lm, rm, le, mul_le_mul_of_nonneg_left (gap y hy outside) hr'.le, er]
  obtain ⟨⟨z, w⟩, hw, eq⟩ := sub hy
  change z = y at eq
  subst z
  change P y ![w, JJ y w] + r * H y ![w, JJ y w] < L ⟨y, w⟩ at hw
  have top := manifoldDdc_nonpos_of_isLocalMax E G _ h₂ y
    (max.isLocalMax (mem_interior_iff_mem_nhds.mp inside)) w
  rw [manifoldDdc_affine_apply h₁ hb (-r) 0 h₂, manifoldDdc_affine_apply hi hp (-1) 0 h₁] at top
  unfold P H at hw
  linarith only [top, hw, lo y w]

end MMPCheck.Projective
end

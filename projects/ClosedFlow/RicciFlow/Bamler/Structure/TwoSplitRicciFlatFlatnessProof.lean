/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatLimitAdapterChildren
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingFlat
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge

/-! # Ricci flat with `d - 2` parallel orthonormal gradients is flat

Proof of `TwoSplitRicciFlatFlatnessStatement` (child 6 of
`CentredPastFlatLimitAdapterChildren.lean`; Bamler III, arXiv:2009.03243v2, line 7136,
"`Ric ≡ 0`, which implies `Rm ≡ 0`").

Pointwise at `z`, write `R(u, v)` for the curvature endomorphism and `b_a = ∇y_a`.

* As in `splitFlatness`, the vanishing Hessians give `R(u, v) b_a = 0`, and by pair symmetry
  `R(b_a, w) = 0`.
* Complete `b` to a `g`-orthonormal frame `(b, e₁, e₂)` (`exists_adapted_orthonormal_frame`).
* The Ricci trace in this frame gives `0 = Ric(e₁, e₁) = g(R(e₂, e₁)e₁, e₂)`; the other
  components of `R(e₂, e₁)e₁` vanish by skew symmetry, so `R(e₂, e₁)e₁ = 0`. A `g`-skew map
  killing the codimension-one family `(b, e₁)` is zero, so `R(e₂, e₁) = 0`.
* By pair symmetry `g(R(X, Y)e₁, w) = g(R(e₁, w)X, Y) = 0` for `w` in the frame, so
  `R(X, Y)e₁ = 0`, hence `R(X, Y) = 0` for all `X, Y`, and `Rm = 0`.
-/

set_option autoImplicit false

noncomputable section

open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

universe u

namespace RicciFlow.Bamler.Structure

/-- **Adapted orthonormal frame.** A `g`-orthonormal family `b` of `k` tangent vectors in
dimension `k + 2` extends to a `g`-orthonormal frame `c` of `k + 2` vectors, with `b` in the
first `k` slots; a vector `g`-orthogonal to the whole frame is zero. -/
theorem exists_adapted_orthonormal_frame {d k : ℕ} {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (z : N) (hk : k + 2 = d)
    (b : Fin k → TangentSpace (𝓡 d) z)
    (hb : ∀ a c, g.inner z (b a) (b c) = if a = c then 1 else 0) :
    ∃ c : Fin (k + 2) → TangentSpace (𝓡 d) z,
      (∀ i j, g.inner z (c i) (c j) = if i = j then 1 else 0) ∧
      (∀ a, c (Fin.castSucc (Fin.castSucc a)) = b a) ∧
      (∀ x, (∀ i, g.inner z (c i) x = 0) → x = 0) := by
  classical
  let D := (Tensor0SBundle.tangentMetricData (I := 𝓡 d) g z).metric
  let _ : InnerProductSpace.Core ℝ (TangentSpace (𝓡 d) z) := D.toCore
  let _ : NormedAddCommGroup (TangentSpace (𝓡 d) z) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace (𝓡 d) z) _ _ _ D.toCore
  let _ : InnerProductSpace ℝ (TangentSpace (𝓡 d) z) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace (𝓡 d) z) _ _ _ D.toCore.toCore
  let v : Fin (k + 2) → TangentSpace (𝓡 d) z :=
    fun i => if h : (i : ℕ) < k then b ⟨i, h⟩ else 0
  let s : Set (Fin (k + 2)) := {i | (i : ℕ) < k}
  have ho : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : (i : ℕ) < k := hi
    have hj' : (j : ℕ) < k := hj
    simp only [Set.domRestrict_apply, v, hi', hj', ↓reduceDIte]
    rw [D.toCore_inner]
    change g.inner z (b ⟨i, hi'⟩) (b ⟨j, hj'⟩) = _
    rw [hb]
    simp only [Subtype.mk.injEq, Fin.ext_iff]
  have hcard : Module.finrank ℝ (TangentSpace (𝓡 d) z) = Fintype.card (Fin (k + 2)) := by
    rw [Fintype.card_fin]
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = k + 2
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨ob, hob⟩ := ho.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨fun i => ob i, ?_, ?_, ?_⟩
  · intro i j
    change D.inner (ob i) (ob j) = _
    rw [← D.toCore_inner, ob.inner_eq_ite]
  · intro a
    have ha : (Fin.castSucc (Fin.castSucc a)) ∈ s := by
      change ((Fin.castSucc (Fin.castSucc a) : Fin (k + 2)) : ℕ) < k
      simp
    change ob _ = b a
    rw [hob _ ha]
    simp [v]
  · intro x hx
    rw [← ob.sum_repr' x]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : inner ℝ (ob i) x = 0 := by
      rw [D.toCore_inner]
      exact hx i
    rw [h0, zero_smul]

/-- **`TwoSplitRicciFlatFlatnessStatement`.** On a Riemannian `d`-manifold, `d - 2` smooth
functions with orthonormal gradients and vanishing Hessians, together with `Ric = 0`, force
`Rm = 0`. -/
theorem twoSplitRicciFlatFlatness : TwoSplitRicciFlatFlatnessStatement.{u} := by
  intro d _ N _ _ _ _ _ g k hk yinf hsm hON hH hRic z
  classical
  -- the gradients and their basic curvature identities
  set b : Fin k → TangentSpace (𝓡 d) z := fun a => gradientFun g (yinf a) z with hbdef
  have hb : ∀ a c, g.inner z (b a) (b c) = if a = c then 1 else 0 := fun a c => hON a c z
  have hzero : ∀ x : TangentSpace (𝓡 d) z, (∀ q, g.inner z x q = 0) → x = 0 := by
    intro x hx
    by_contra hne
    exact (ne_of_gt (g.pos z x hne)) (hx x)
  have hdiag : ∀ (u : TangentSpace (𝓡 d) z) (p : TangentSpace (𝓡 d) z),
      riemannOp (LeviCivita (I := 𝓡 d) g) z u u p = 0 := by
    intro u p
    have hs := riemannOp_swap (LeviCivita (I := 𝓡 d) g) z u u p
    have htwo : (2 : ℝ) • riemannOp (LeviCivita (I := 𝓡 d) g) z u u p = 0 := by
      rw [two_smul]
      nth_rewrite 1 [hs]
      abel
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  have hF1 : ∀ (u v : TangentSpace (𝓡 d) z) a,
      riemannOp (LeviCivita (I := 𝓡 d) g) z u v (b a) = 0 := fun u v a =>
    riemannOp_gradientFun_eq_zero_of_hessTensorAt_eq_zero g (hsm a) (hH a) z u v
  have hF3 : ∀ a (w p : TangentSpace (𝓡 d) z),
      riemannOp (LeviCivita (I := 𝓡 d) g) z (b a) w p = 0 := by
    intro a w p
    refine hzero _ fun q => ?_
    rw [riemannOp_inner_pair_symm (I := 𝓡 d) g z (b a) w p q, hF1, map_zero,
      zero_apply]
  -- the adapted frame
  obtain ⟨c, hc, hcb, hspan⟩ := exists_adapted_orthonormal_frame g z hk b hb
  obtain ⟨e₁, he₁⟩ : ∃ e, e = c (Fin.castSucc (Fin.last k)) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e, e = c (Fin.last (k + 1)) := ⟨_, rfl⟩
  have hcases : ∀ P : TangentSpace (𝓡 d) z → Prop, P e₂ → P e₁ → (∀ a, P (b a)) →
      ∀ i, P (c i) := by
    intro P h₂ h₁ hba i
    induction i using Fin.lastCases with
    | last => rw [← he₂]; exact h₂
    | cast j =>
      induction j using Fin.lastCases with
      | last => rw [← he₁]; exact h₁
      | cast a => rw [hcb a]; exact hba a
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 d) z) = (k + 1) + 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = (k + 1) + 1
    rw [finrank_euclideanSpace_fin]
    omega
  -- a curvature endomorphism killing `e₁` is zero
  have hkill : ∀ u v : TangentSpace (𝓡 d) z,
      riemannOp (LeviCivita (I := 𝓡 d) g) z u v e₁ = 0 →
      riemannOp (LeviCivita (I := 𝓡 d) g) z u v = 0 := by
    intro u v he
    refine eq_zero_of_skew_of_orthonormal (V := TangentSpace (𝓡 d) z) (k := k + 1) hdim
      (g.inner z) (g.symm z) (g.pos z) (fun i => c (Fin.castSucc i)) ?_ _
      (inner_riemannOp_skew g z u v) ?_
    · intro i j
      rw [hc]
      simp only [Fin.castSucc_inj]
    · intro i
      induction i using Fin.lastCases with
      | last => rw [← he₁]; exact he
      | cast a => rw [hcb a]; exact hF1 u v a
  -- the Ricci trace in the adapted frame
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = k + 2 := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hRic11 : ricciTensor g z e₁ e₁ = 0 := by
    rw [← metricRicciAt_apply_eq_ricciTensor, hRic z]
    rfl
  have hterm : ∀ j : Fin (k + 2), j ≠ Fin.last (k + 1) →
      g.inner z (riemannOp (LeviCivita (I := 𝓡 d) g) z (c j) e₁ e₁) (c j) = 0 := by
    intro j hj
    induction j using Fin.lastCases with
    | last => exact absurd rfl hj
    | cast j =>
      induction j using Fin.lastCases with
      | last => rw [← he₁, hdiag, map_zero, zero_apply]
      | cast a => rw [hcb a, hF3, map_zero, zero_apply]
  have hK : g.inner z (riemannOp (LeviCivita (I := 𝓡 d) g) z e₂ e₁ e₁) e₂ = 0 := by
    have htr := ricciTensor_eq_orthonormal_trace (I := 𝓡 d) g z e₁ e₁
      (fun i => c (Fin.cast hn i)) (fun i j => by
        rw [hc]
        simp only [Fin.cast_inj])
    rw [hRic11, Fintype.sum_equiv (finCongr hn)
      (fun i => g.inner z (riemannOp (LeviCivita (I := 𝓡 d) g) z (c (Fin.cast hn i)) e₁ e₁)
        (c (Fin.cast hn i)))
      (fun j => g.inner z (riemannOp (LeviCivita (I := 𝓡 d) g) z (c j) e₁ e₁) (c j))
      (fun _ => rfl), Finset.sum_eq_single (Fin.last (k + 1))
      (fun j _ hj => hterm j hj) (fun h => absurd (Finset.mem_univ _) h), ← he₂] at htr
    exact htr.symm
  -- `R(e₂, e₁) = 0`
  have hA : riemannOp (LeviCivita (I := 𝓡 d) g) z e₂ e₁ = 0 := by
    refine hkill e₂ e₁ (hspan _ ?_)
    refine hcases (fun w => g.inner z w (riemannOp (LeviCivita (I := 𝓡 d) g) z e₂ e₁ e₁) = 0)
      ?_ ?_ ?_
    · rw [g.symm]
      exact hK
    · have h := inner_riemannOp_skew g z e₂ e₁ e₁ e₁
      rw [g.symm z (riemannOp (LeviCivita (I := 𝓡 d) g) z e₂ e₁ e₁)] at h
      linarith
    · intro a
      have h := inner_riemannOp_skew g z e₂ e₁ e₁ (b a)
      rw [hF1, map_zero, neg_zero, g.symm] at h
      exact h
  -- `R(X, Y) e₁ = 0`, hence `R = 0`
  have hR : ∀ X Y : TangentSpace (𝓡 d) z, riemannOp (LeviCivita (I := 𝓡 d) g) z X Y = 0 := by
    intro X Y
    refine hkill X Y (hspan _ ?_)
    refine hcases (fun w => g.inner z w (riemannOp (LeviCivita (I := 𝓡 d) g) z X Y e₁) = 0)
      ?_ ?_ ?_
    · rw [g.symm, riemannOp_inner_pair_symm (I := 𝓡 d) g z X Y e₁ e₂,
        riemannOp_swap (LeviCivita (I := 𝓡 d) g) z e₁ e₂, hA]
      simp
    · rw [g.symm, riemannOp_inner_pair_symm (I := 𝓡 d) g z X Y e₁ e₁, hdiag, map_zero,
        zero_apply]
    · intro a
      rw [g.symm, riemannOp_inner_pair_symm (I := 𝓡 d) g z X Y e₁ (b a),
        riemannOp_swap (LeviCivita (I := 𝓡 d) g) z e₁ (b a), hF3]
      simp
  ext v
  have hv : v = vec4 (I := 𝓡 d) (v 0) (v 1) (v 2) (v 3) := by
    ext i
    fin_cases i <;> rfl
  rw [hv]
  change metricRm04StandardAt (I := 𝓡 d) g z (v 0) (v 1) (v 2) (v 3) = 0
  rw [DifferentialGeometry.rm04_eq_inner_riem, hR, zero_apply, map_zero]

end RicciFlow.Bamler.Structure

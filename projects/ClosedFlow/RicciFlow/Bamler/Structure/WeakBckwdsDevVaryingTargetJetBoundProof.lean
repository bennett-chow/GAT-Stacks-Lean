/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevVaryingTargetTransferProofD0

/-! # Child (J) of the varying-target transfer, over three named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7292. The statement is `WeakBckwdsDevVaryingTargetJetBoundStatement`
(`WeakBckwdsDevVaryingTargetTransferProof.lean`).

**Refute note.** No counterexample: at `z₀ ∈ K` the jets of `Aⱼ` are determined by germs,
`Aⱼ` is near `z₀` an isometry from `Bⱼ = Aⱼ^* Hⱼ` to `Hⱼ`, and the Christoffel equation bounds
the jets of `Aⱼ` at `z₀` by the jets of `Bⱼ` at `z₀`, of `Hⱼ` at `Aⱼ z₀` and `|DAⱼ(z₀)^{±1}|`.
Each of these is eventually bounded uniformly in `z₀ ∈ K` by the hypotheses.

**Route.** Fix `j`, `z₀ ∈ K`, `T = DAⱼ(z₀)` (eventually invertible), `L = T⁻¹`, and normalise
`Φ(x) = Aⱼ(z₀ + L x)`. With the symmetrisation `Hˢ` of `Hⱼ`, the pullback
`B'(x) = Hˢ(Φ x)(DΦ x ·, DΦ x ·)` equals `(Aⱼ^* Hⱼ)ˢ(z₀ + L x)(L ·, L ·)` near `0`, and
`B'(0) = Hⱼ(Aⱼ z₀)` is close to `δ`. The local isometry jet bound (child (L)) bounds the jets of
`Φ` at `0`, and `Aⱼ = Φ ∘ (z ↦ T (z - z₀))` gives the jets of `Aⱼ` at `z₀`.

Children (all true, see their docstrings):
* (L) `VtjLocalIsometryJetStatement`: a pointwise form of
  `exists_isometry_jet_bound_of_finite_metric_bounds`, conditions only at one point;
* (DA) `VtjFirstDerivStatement`: `|DAⱼ| ≤ c₁` and `|DAⱼ u| ≥ c₂ |u|` eventually on `K`;
* (BJ) `VtjPullbackJetStatement`: every operator jet of `Aⱼ^* Hⱼ` is eventually bounded on `K`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology

namespace RicciFlow.Bamler.Structure

namespace VtjJet

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The pulled back field of bilinear forms `z ↦ H(A z)(DA(z) ·, DA(z) ·)`. -/
def pull (A : X → X) (H : X → X →L[ℝ] X →L[ℝ] ℝ) (z : X) : X →L[ℝ] X →L[ℝ] ℝ :=
  (H (A z)).bilinearComp (fderiv ℝ A z) (fderiv ℝ A z)

theorem pull_apply (A : X → X) (H : X → X →L[ℝ] X →L[ℝ] ℝ) (z u v : X) :
    pull A H z u v = H (A z) (fderiv ℝ A z u) (fderiv ℝ A z v) := rfl

/-- Flip as a continuous linear map. -/
def flipL : (X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ) :=
  (ContinuousLinearMap.flipₗᵢ ℝ X X ℝ).toLinearIsometry.toContinuousLinearMap

theorem flipL_apply (T : X →L[ℝ] X →L[ℝ] ℝ) (a b : X) : flipL T a b = T b a := rfl

theorem norm_flipL_le : ‖(flipL : (X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ))‖ ≤ 1 :=
  LinearIsometry.norm_toContinuousLinearMap_le _

/-- The symmetrisation `T ↦ (T + Tᵗ) / 2`. -/
def sym : (X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + flipL)

theorem sym_apply (T : X →L[ℝ] X →L[ℝ] ℝ) (a b : X) :
    sym T a b = (1 / 2) * (T a b + T b a) := rfl

theorem norm_sym_le : ‖sym (X := X)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _) fun a b => ?_
  rw [sym_apply, Real.norm_eq_abs]
  have h1 := T.le_opNorm₂ a b
  have h2 := T.le_opNorm₂ b a
  rw [Real.norm_eq_abs] at h1 h2
  have h3 := abs_add_le (T a b) (T b a)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h4 : ‖T‖ * ‖b‖ * ‖a‖ = ‖T‖ * ‖a‖ * ‖b‖ := by ring
  linarith

/-- Precomposition of both slots with `L`. -/
def psi (L : X →L[ℝ] X) : (X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun T => T.bilinearComp L L
      map_add' := fun S T => by ext; simp
      map_smul' := fun c T => by ext; simp }
    (‖L‖ ^ 2) fun T => by
      refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.bilinearComp_apply]
      calc ‖T (L u) (L v)‖ ≤ ‖T‖ * ‖L u‖ * ‖L v‖ := T.le_opNorm₂ _ _
        _ ≤ ‖T‖ * (‖L‖ * ‖u‖) * (‖L‖ * ‖v‖) := by
            gcongr
            · exact L.le_opNorm _
            · exact L.le_opNorm _
        _ = ‖L‖ ^ 2 * ‖T‖ * ‖u‖ * ‖v‖ := by ring

theorem psi_apply (L : X →L[ℝ] X) (T : X →L[ℝ] X →L[ℝ] ℝ) (u v : X) :
    psi L T u v = T (L u) (L v) := rfl

theorem norm_psi_le (L : X →L[ℝ] X) : ‖psi L‖ ≤ ‖L‖ ^ 2 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The pullback is smooth where the map and the target are. -/
theorem pull_contDiffAt {A : X → X} {H : X → X →L[ℝ] X →L[ℝ] ℝ} {z : X}
    (hA : ContDiffAt ℝ ∞ A z) (hH : ContDiffAt ℝ ∞ H (A z)) :
    ContDiffAt ℝ ∞ (pull A H) z := by
  refine contDiffAt_infty.2 fun k => ?_
  have hdA : ContDiffAt ℝ k (fderiv ℝ A) z :=
    hA.fderiv_right (by exact_mod_cast WbdHigherDeriv.nat_le_infty (k + 1))
  have hHA : ContDiffAt ℝ k (fun y => H (A y)) z :=
    (hH.of_le (WbdHigherDeriv.nat_le_infty k)).comp z (hA.of_le (WbdHigherDeriv.nat_le_infty k))
  have h1 := hHA.clm_comp hdA
  have h2 := ((flipL (X := X)).contDiff.contDiffAt.comp z h1).clm_comp hdA
  have h3 := (flipL (X := X)).contDiff.contDiffAt.comp z h2
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  ext u v
  rfl

/-- The jets of an affine map. -/
theorem aff_bound (c : Y) (L : X →L[ℝ] Y) (x : X) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun y => c + L y) x‖ ≤ ‖L‖ := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have hd : (fderiv ℝ fun y => c + L y) = fun _ => L := funext fun y => by
    rw [fderiv_const_add]
    exact L.fderiv
  rw [hd]
  cases k with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ k =>
    rw [iteratedFDeriv_const_of_ne (by omega)]
    simp

end VtjJet

/-- The body of the local isometry jet bound with constant `M`. -/
def VtjIsoJetBound (n N : ℕ) (D M : ℝ) : Prop :=
  ∀ (B C : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)),
    ContDiffAt ℝ ∞ B x → ContDiffAt ℝ ∞ C (Φ x) → ContDiffAt ℝ ∞ Φ x →
    (∀ᶠ y in 𝓝 x, ∀ u v : EuclideanSpace ℝ (Fin n),
      B y u v = C (Φ y) (fderiv ℝ Φ y u) (fderiv ℝ Φ y v)) →
    (∀ y a b : EuclideanSpace ℝ (Fin n), C y a b = C y b a) →
    (∀ q : EuclideanSpace ℝ (Fin n), (3 / 4 : ℝ) * ‖q‖ ^ 2 ≤ B x q q ∧
      B x q q ≤ (3 / 2 : ℝ) * ‖q‖ ^ 2) →
    (∀ q : EuclideanSpace ℝ (Fin n), (3 / 4 : ℝ) * ‖q‖ ^ 2 ≤ C (Φ x) q q) →
    (∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDeriv ℝ i B x‖ ≤ D ^ i) →
    (∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDeriv ℝ i C (Φ x)‖ ≤ D ^ i) →
    ∀ r, 1 ≤ r → r ≤ N + 1 → ‖iteratedFDeriv ℝ r Φ x‖ ≤ M

/-- **Child (L): pointwise isometry jet bound** (Euclidean). For `N` and `D ≥ 1` there is `M`
such that: if `Φ` is near `x` an isometry from `B` to a symmetric `C`, all smooth at the relevant
points, `B(x)` is between `3/4` and `3/2` times `δ`, `C(Φ x) ≥ 3/4 δ`, and the jets of orders
`1, …, N` of `B` at `x` and of `C` at `Φ x` are at most `Dⁱ`, then the jets of `Φ` at `x` of
orders `1, …, N + 1` are at most `M`.

*Why true.* By continuity of `B`, `C`, their jets and `Φ`, the hypotheses hold with `1/2`, `2`
and `(2D)ⁱ` on open `U ∋ x`, `V ∋ Φ x` with `Φ(U) ⊆ V`; then
`exists_isometry_jet_bound_of_finite_metric_bounds N (2D)`, whose constant does not depend on
`U`, `V`. -/
def VtjLocalIsometryJetStatement : Prop :=
  ∀ (n N : ℕ) (D : ℝ), 1 ≤ D → ∃ M : ℝ, VtjIsoJetBound n N D M

/-- **Child (DA): two-sided first derivative bounds.** Under the hypotheses of (J), eventually
`|DAⱼ(z)| ≤ c₁` and `|DAⱼ(z) u| ≥ c₂ |u|` for `z ∈ K`, with `c₂ > 0`.

*Why true.* `Hⱼ(y)(w, w) ∈ [½|w|², 2|w|²]` eventually on `B̄(0, ρ)` (coefficient convergence),
`Hⱼ(Aⱼ z)(DAⱼ u, DAⱼ u) → h(z, u, u)` uniformly for `z ∈ K`, `|u| ≤ 1`, and
`λ|u|² ≤ h(z, u, u) ≤ sup_{K × B̄ × B̄} |h| < ∞` (`h` continuous on a compact set). -/
def VtjFirstDerivStatement : Prop :=
  ∀ (n : ℕ) (A : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : ℕ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (h : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (K W : Set (EuclideanSpace ℝ (Fin n))) (ρ : ℝ), IsCompact K → IsOpen W → K ⊆ W →
    (∀ᶠ j in atTop, ContDiffOn ℝ ∞ (A j) W) →
    (∀ᶠ j in atTop, MapsTo (A j) W (Metric.closedBall 0 ρ)) →
    (∀ᶠ j in atTop, ContDiffOn ℝ ∞ (H j) (Metric.ball 0 (ρ + 1))) →
    (∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ Metric.closedBall 0 (ρ + 1),
      ∀ a b : Fin n, ‖iteratedFDeriv ℝ m (fun z => H j z (EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1) - if a = b then 1 else 0) y‖ ≤ ε) →
    (∀ q ∈ K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1), ContDiffAt ℝ ∞ h q) →
    (∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ K, ∀ v : EuclideanSpace ℝ (Fin n),
      lam * ‖v‖ ^ 2 ≤ h (z, v, v)) →
    (∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) p
      (fun j q => H j (A j q.1) (fderiv ℝ (A j) q.1 q.2.1) (fderiv ℝ (A j) q.1 q.2.2)) h) →
    ∃ c₁ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ j in atTop, ∀ z ∈ K, ‖fderiv ℝ (A j) z‖ ≤ c₁ ∧
      ∀ u : EuclideanSpace ℝ (Fin n), c₂ * ‖u‖ ≤ ‖fderiv ℝ (A j) z u‖

/-- **Child (BJ): operator jets of the pullback.** Under the hypotheses of (J), every jet of
the operator-valued pullback `z ↦ Hⱼ(Aⱼ z)(DAⱼ ·, DAⱼ ·)` is eventually bounded on `K`.

*Why true.* By `vttBilin_expand` the pullback is `Σₐ_b fⱼ(z, eₐ, e_b) eₐ* ⊗ e_b*` with
`fⱼ(q) = Hⱼ(Aⱼ q₁)(DAⱼ q₂, DAⱼ q₃)`. The `i`-jet of `z ↦ fⱼ(z, eₐ, e_b)` at `z ∈ K` is at most
the `i`-jet of `fⱼ` at `(z, eₐ, e_b) ∈ K × B̄ × B̄`, which is within `1` of that of `h`
eventually (convergence), and `|Dⁱ h|` is bounded on the compact `K × B̄ × B̄`. -/
def VtjPullbackJetStatement : Prop :=
  ∀ (n : ℕ) (A : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : ℕ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (h : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (K W : Set (EuclideanSpace ℝ (Fin n))) (ρ : ℝ), IsCompact K → IsOpen W → K ⊆ W →
    (∀ᶠ j in atTop, ContDiffOn ℝ ∞ (A j) W) →
    (∀ᶠ j in atTop, MapsTo (A j) W (Metric.closedBall 0 ρ)) →
    (∀ᶠ j in atTop, ContDiffOn ℝ ∞ (H j) (Metric.ball 0 (ρ + 1))) →
    (∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ Metric.closedBall 0 (ρ + 1),
      ∀ a b : Fin n, ‖iteratedFDeriv ℝ m (fun z => H j z (EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1) - if a = b then 1 else 0) y‖ ≤ ε) →
    (∀ q ∈ K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1), ContDiffAt ℝ ∞ h q) →
    (∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ K, ∀ v : EuclideanSpace ℝ (Fin n),
      lam * ‖v‖ ^ 2 ≤ h (z, v, v)) →
    (∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) p
      (fun j q => H j (A j q.1) (fderiv ℝ (A j) q.1 q.2.1) (fderiv ℝ (A j) q.1 q.2.2)) h) →
    ∀ i : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ i (VtjJet.pull (A j) (H j)) z‖ ≤ C

namespace VtjJet

/-- A form within `1/4` of `δ` is between `3/4` and `3/2` times `δ` on the diagonal. -/
theorem quad_near {n : ℕ} (G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hG : ‖G - vttDelta n‖ ≤ 1 / 4) (q : EuclideanSpace ℝ (Fin n)) :
    (3 / 4 : ℝ) * ‖q‖ ^ 2 ≤ G q q ∧ G q q ≤ (3 / 2 : ℝ) * ‖q‖ ^ 2 := by
  have h1 := (G - vttDelta n).le_opNorm₂ q q
  have heq : (G - vttDelta n) q q = G q q - ‖q‖ ^ 2 := by
    simp [vttDelta_apply]
  rw [heq, Real.norm_eq_abs] at h1
  have h2 : |G q q - ‖q‖ ^ 2| ≤ 1 / 4 * ‖q‖ ^ 2 := by
    refine h1.trans ?_
    have h0 : 0 ≤ ‖q‖ * ‖q‖ := by positivity
    calc ‖G - vttDelta n‖ * ‖q‖ * ‖q‖ = ‖G - vttDelta n‖ * (‖q‖ * ‖q‖) := by ring
      _ ≤ 1 / 4 * (‖q‖ * ‖q‖) := by gcongr
      _ = 1 / 4 * ‖q‖ ^ 2 := by ring
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  have h5 : 0 ≤ ‖q‖ ^ 2 := by positivity
  constructor <;> linarith

/-- The higher jets of `H - δ` are those of `H`. -/
theorem jet_sub_const {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i H y‖ = ‖iteratedFDeriv ℝ i (fun z => H z - vttDelta n) y‖ := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
  have hd : (fderiv ℝ fun z => H z - vttDelta n) = fderiv ℝ H :=
    funext fun z => fderiv_sub_const _
  rw [hd]

end VtjJet

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ChartCurvDerivJetBoundProof

/-! # The Euclidean tower bound

`TowerJetBoundStatement` (Hamilton, Amer. J. Math. 117 (1995), §2), proved.

The coordinate `n`-jet of `G` at `y` is the finite family of numbers
`∂^k G(y)(e_{w_1}, …, e_{w_k})(e_a, e_b)`, `k ≤ n` (`coordJet G n y ∈ JSp d n`). By induction on
`l`, there are functions `psi F l s` on `JSp d (l + 2)`, independent of `G` and `T`, smooth on
the open set `Dom d l` of jets with nondegenerate `0`-th order part, such that
`T_l(y)(e_{s_0}, …) = psi F l s (coordJet G (l + 2) y)` wherever `G(y)` is nondegenerate
(`psi_rep`): for `l = 0` this is `T_0 = F(j² G)`, and the step reads the tower identity as
`T_{l+1}(e_i, e_t) = ∂_i T_l(e_t) - ∑_r ∑_a Γ^a_{i t_r} T_l(…, e_a, …)`, where `∂_i` of
`psi ∘ coordJet` is computed by the chain rule (`fderiv_coordJet`) and `Γ^a_{ib}` is a smooth
function of the `1`-jet (`christoffelVec_eq_sum_chr`).

The bound: `coordJet G (m + 2) z` lies in the compact set
`K = {q | ‖q‖ ≤ B, (jetOf q)(v, v) ≥ λ |v|²} ⊆ Dom d m`, on which each `psi F m s` is bounded;
`T_m(z)` is a combination of its values on basis tuples (`cmm_eq_sum_basisProd`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace RicciFlow.Analysis.Heat.HamiltonChart.TowerJet

open DifferentialGeometry.Analysis (jet2)
open RicciFlow.Analysis.Heat.ChartRicciGrowth RicciFlow.Analysis.Heat.ChartCurvature
open RicciFlow.Analysis.Heat.ParabolicInterior (MetricJet2)

/-! ## Coordinate jets -/

/-- Indices of the coordinate `n`-jet: an order `k ≤ n`, `k` directions, and two slots. -/
abbrev JIdx (d n : ℕ) : Type := (Σ k : Fin (n + 1), (Fin k → Fin d)) × Fin d × Fin d

/-- The space of coordinate `n`-jets of bilinear-form valued maps on `ℝ^d`. -/
abbrev JSp (d n : ℕ) : Type := JIdx d n → ℝ

variable {d : ℕ}

/-- Forgetting the orders above `m`. -/
def jproj {m n : ℕ} (h : m ≤ n) (q : JSp d n) : JSp d m :=
  fun x => q (⟨Fin.castLE (Nat.succ_le_succ h) x.1.1, x.1.2⟩, x.2)

/-- Forgetting the top order. -/
def down {n : ℕ} (q : JSp d (n + 1)) : JSp d n := jproj (Nat.le_succ n) q

/-- The `2`-jet part. -/
def low {n : ℕ} (q : JSp d (n + 2)) : JSp d 2 := jproj (Nat.le_add_left 2 n) q

/-- The jet of `∂_i`: one more derivative, in the direction `e_i`, in front. -/
def jshift {n : ℕ} (i : Fin d) (q : JSp d (n + 1)) : JSp d n :=
  fun x => q (⟨x.1.1.succ, @Fin.cons (x.1.1 : ℕ) (fun _ => Fin d) i x.1.2⟩, x.2)

/-- The coordinate `n`-jet of `G` at `y`. -/
def coordJet (G : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
    (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) : JSp d n :=
  fun x => iteratedFDeriv ℝ (x.1.1 : ℕ) G y (fun r => eb d (x.1.2 r)) (eb d x.2.1) (eb d x.2.2)

/-- The index of `G(e_a, e_b)`. -/
def idx0 (a b : Fin d) : JIdx d 2 := (⟨⟨0, by omega⟩, ![]⟩, a, b)

/-- The index of `∂_i G(e_a, e_b)`. -/
def idx1 (i a b : Fin d) : JIdx d 2 := (⟨⟨1, by omega⟩, ![i]⟩, a, b)

/-- The index of `∂_i ∂_j G(e_a, e_b)`. -/
def idx2 (i j a b : Fin d) : JIdx d 2 := (⟨⟨2, by omega⟩, ![i, j]⟩, a, b)

theorem contDiff_jproj {m n : ℕ} (h : m ≤ n) : ContDiff ℝ ∞ (jproj (d := d) h) :=
  contDiff_pi.2 fun _ => contDiff_apply ℝ ℝ _

theorem contDiff_down {n : ℕ} : ContDiff ℝ ∞ (down : JSp d (n + 1) → JSp d n) :=
  contDiff_jproj (Nat.le_succ n)

theorem contDiff_low {n : ℕ} : ContDiff ℝ ∞ (low : JSp d (n + 2) → JSp d 2) :=
  contDiff_jproj (Nat.le_add_left 2 n)

theorem contDiff_low_apply {n : ℕ} (x : JIdx d 2) :
    ContDiff ℝ ∞ (fun q : JSp d (n + 2) => low q x) :=
  contDiff_apply ℝ ℝ _

theorem contDiff_jshift {n : ℕ} (i : Fin d) : ContDiff ℝ ∞ (jshift (n := n) i) :=
  contDiff_pi.2 fun _ => contDiff_apply ℝ ℝ _

/-! ## The `2`-jet as a `MetricJet2` -/

/-- `∑_a e^a ⊗ f_a` evaluated on `e_i` is `f_i`. -/
theorem sum_smulRight_eb {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : Fin d → X) (i : Fin d) :
    (∑ a, (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight (f a))
      (eb d i) = f i := by
  rw [_root_.sum_apply, Finset.sum_eq_single i]
  · rw [ContinuousLinearMap.smulRight_apply]
    simp
  · intro b _ hb
    rw [ContinuousLinearMap.smulRight_apply]
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- `y ↦ e^a ⊗ g(y)` is smooth if `g` is. -/
theorem contDiff_smulRight_proj {Y X : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {g : Y → X} (hg : ContDiff ℝ ∞ g) (a : Fin d) :
    ContDiff ℝ ∞ (fun y =>
      (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight (g y)) := by
  have h := (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) X
    (EuclideanSpace.proj a)).contDiff.comp hg
  convert h using 1
  funext y
  ext v
  simp

/-- The `2`-jet `(G, ∂G, ∂²G)` with the given coordinates. -/
def jetOf (q : JSp d 2) : MetricJet2 d :=
  (∑ a, (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
      (∑ b, (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
        (q (idx0 a b))),
    ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
      (∑ a, (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
        (∑ b, (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
          (q (idx1 i a b)))),
    ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
      (∑ j, (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
        (∑ a, (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
          (∑ b, (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
            (q (idx2 i j a b))))))

theorem contDiff_jetOf : ContDiff ℝ ∞ (jetOf (d := d)) := by
  unfold jetOf
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · exact ContDiff.sum fun a _ => contDiff_smulRight_proj (ContDiff.sum fun b _ =>
      contDiff_smulRight_proj (contDiff_apply ℝ ℝ _) b) a
  · exact ContDiff.sum fun i _ => contDiff_smulRight_proj (ContDiff.sum fun a _ =>
      contDiff_smulRight_proj (ContDiff.sum fun b _ =>
        contDiff_smulRight_proj (contDiff_apply ℝ ℝ _) b) a) i
  · exact ContDiff.sum fun i _ => contDiff_smulRight_proj (ContDiff.sum fun j _ =>
      contDiff_smulRight_proj (ContDiff.sum fun a _ =>
        contDiff_smulRight_proj (ContDiff.sum fun b _ =>
          contDiff_smulRight_proj (contDiff_apply ℝ ℝ _) b) a) j) i

theorem jetOf_fst_apply (q : JSp d 2) (a b : Fin d) :
    (jetOf q).1 (eb d a) (eb d b) = q (idx0 a b) := by
  simp only [jetOf]
  rw [sum_smulRight_eb, sum_smulRight_eb]

theorem jetOf_snd_fst_apply (q : JSp d 2) (i a b : Fin d) :
    (jetOf q).2.1 (eb d i) (eb d a) (eb d b) = q (idx1 i a b) := by
  simp only [jetOf]
  rw [sum_smulRight_eb, sum_smulRight_eb, sum_smulRight_eb]

theorem jetOf_snd_snd_apply (q : JSp d 2) (i j a b : Fin d) :
    (jetOf q).2.2 (eb d i) (eb d j) (eb d a) (eb d b) = q (idx2 i j a b) := by
  simp only [jetOf]
  rw [sum_smulRight_eb, sum_smulRight_eb, sum_smulRight_eb, sum_smulRight_eb]

/-- Continuous linear maps on `ℝ^d` agreeing on the standard basis are equal. -/
theorem clm_ext_eb {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : EuclideanSpace ℝ (Fin d) →L[ℝ] X} (h : ∀ i, f (eb d i) = g (eb d i)) : f = g :=
  ContinuousLinearMap.coe_injective ((eb d).toBasis.ext fun i => by simpa using h i)

section Jet

variable (G : EuclideanSpace ℝ (Fin d) →
  (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))

theorem coordJet_idx0 (y : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    coordJet G 2 y (idx0 a b) = G y (eb d a) (eb d b) :=
  congrArg (fun B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ =>
    B (eb d a) (eb d b)) (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := G) (x := y)
      (fun r : Fin 0 => eb d (![] r)))

theorem coordJet_idx1 (y : EuclideanSpace ℝ (Fin d)) (i a b : Fin d) :
    coordJet G 2 y (idx1 i a b) = fderiv ℝ G y (eb d i) (eb d a) (eb d b) :=
  congrArg (fun B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ =>
    B (eb d a) (eb d b)) (iteratedFDeriv_one_apply (𝕜 := ℝ) (f := G) (x := y)
      (fun r : Fin 1 => eb d (![i] r)))

theorem coordJet_idx2 (y : EuclideanSpace ℝ (Fin d)) (i j a b : Fin d) :
    coordJet G 2 y (idx2 i j a b) =
      fderiv ℝ (fderiv ℝ G) y (eb d i) (eb d j) (eb d a) (eb d b) :=
  congrArg (fun B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ =>
    B (eb d a) (eb d b)) (iteratedFDeriv_two_apply (𝕜 := ℝ) G y
      (fun r : Fin 2 => eb d (![i, j] r)))

theorem jetOf_coordJet (y : EuclideanSpace ℝ (Fin d)) : jetOf (coordJet G 2 y) = jet2 G y := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine clm_ext_eb fun a => clm_ext_eb fun b => ?_
    rw [jetOf_fst_apply, coordJet_idx0]
    rfl
  · refine clm_ext_eb fun i => clm_ext_eb fun a => clm_ext_eb fun b => ?_
    rw [jetOf_snd_fst_apply, coordJet_idx1]
    rfl
  · refine clm_ext_eb fun i => clm_ext_eb fun j => clm_ext_eb fun a => clm_ext_eb fun b => ?_
    rw [jetOf_snd_snd_apply, coordJet_idx2]
    rfl

theorem low_coordJet (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    low (coordJet G (n + 2) y) = coordJet G 2 y := rfl

theorem down_coordJet (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    down (coordJet G (n + 1) y) = coordJet G n y := rfl

/-- The derivative of an entry of an iterated derivative. -/
theorem fderiv_iter_apply {k : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k G) y)
    (w : Fin k → EuclideanSpace ℝ (Fin d)) (a b u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y' => iteratedFDeriv ℝ k G y' w a b) y u =
      fderiv ℝ (iteratedFDeriv ℝ k G) y u w a b := by
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ b).comp ((ContinuousLinearMap.apply ℝ
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) a).comp
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) w))
  have h1 : (fun y' => iteratedFDeriv ℝ k G y' w a b) = L ∘ iteratedFDeriv ℝ k G := rfl
  rw [h1, (L.hasFDerivAt.comp y hd.hasFDerivAt).fderiv]
  rfl

theorem differentiableAt_coordJet {y : EuclideanSpace ℝ (Fin d)} (hG : ContDiffAt ℝ ∞ G y)
    (n : ℕ) : DifferentiableAt ℝ (coordJet G n) y := by
  refine differentiableAt_pi.2 fun x => ?_
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (x.1.1 : ℕ) G) y :=
    hG.differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top _)
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin (x.1.1 : ℕ) => EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (eb d x.2.2)).comp ((ContinuousLinearMap.apply ℝ
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (eb d x.2.1)).comp
        (ContinuousMultilinearMap.apply ℝ
          (fun _ : Fin (x.1.1 : ℕ) => EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
          (fun r => eb d (x.1.2 r))))
  exact (L.hasFDerivAt.comp y hd.hasFDerivAt).differentiableAt

/-- **The derivative of the coordinate jet** in the direction `e_i` is the shifted jet of one
order more. -/
theorem fderiv_coordJet {y : EuclideanSpace ℝ (Fin d)} (hG : ContDiffAt ℝ ∞ G y) (n : ℕ)
    (i : Fin d) : fderiv ℝ (coordJet G n) y (eb d i) = jshift i (coordJet G (n + 1) y) := by
  funext x
  have hJ := differentiableAt_coordJet G hG n
  have h1 : fderiv ℝ (coordJet G n) y (eb d i) x =
      fderiv ℝ (fun y' => coordJet G n y' x) y (eb d i) := by
    rw [fderiv_apply hJ x]
    rfl
  rw [h1]
  obtain ⟨⟨k, w⟩, a, b⟩ := x
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (k : ℕ) G) y :=
    hG.differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top _)
  change fderiv ℝ (fun y' => iteratedFDeriv ℝ (k : ℕ) G y' (fun r => eb d (w r)) (eb d a)
      (eb d b)) y (eb d i) =
    iteratedFDeriv ℝ ((k : ℕ) + 1) G y
      (fun r => eb d (@Fin.cons (k : ℕ) (fun _ => Fin d) i w r)) (eb d a) (eb d b)
  rw [fderiv_iter_apply G hd, iteratedFDeriv_succ_apply_left]
  simp only [Fin.cons_zero]
  rfl

end Jet

/-! ## The domain and the Christoffel coefficients -/

/-- The Gram matrix `G(e_a, e_c)` of a jet. -/
def gramQ {n : ℕ} (q : JSp d (n + 2)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a c => low q (idx0 a c)

theorem contDiff_gramQ {n : ℕ} (a c : Fin d) :
    ContDiff ℝ ∞ (fun q : JSp d (n + 2) => gramQ q a c) := by
  simp only [gramQ, Matrix.of_apply]
  exact contDiff_low_apply _

/-- The jets with nondegenerate `0`-th order part (in two equivalent forms). -/
def Dom (d n : ℕ) : Set (JSp d (n + 2)) :=
  {q | jetOf (low q) ∈ jetDomain d ∧ (gramQ q).det ≠ 0}

theorem isOpen_Dom (n : ℕ) : IsOpen (Dom d n) := by
  have h1 : Continuous fun q : JSp d (n + 2) => jetOf (low q) :=
    ((contDiff_jetOf (d := d)).comp (contDiff_low (n := n))).continuous
  have h2 : Continuous fun q : JSp d (n + 2) => (gramQ q).det :=
    (DifferentialGeometry.Analysis.contDiff_det_of_entries (fun q : JSp d (n + 2) => gramQ q)
      fun a c => contDiff_gramQ a c).continuous
  exact ((isOpen_jetDomain d).preimage h1).inter (isOpen_ne_fun h2 continuous_const)

/-- Coercive jets lie in the domain. -/
theorem mem_Dom_of_coercive {n : ℕ} {lam : ℝ} (hlam : 0 < lam) {q : JSp d (n + 2)}
    (hq : ∀ v, lam * ‖v‖ ^ 2 ≤ (jetOf (low q)).1 v v) : q ∈ Dom d n := by
  have hpos : ∀ v, v ≠ 0 → 0 < (jetOf (low q)).1 v v := fun v hv =>
    lt_of_lt_of_le (mul_pos hlam (pow_pos (norm_pos_iff.2 hv) 2)) (hq v)
  refine ⟨mem_jetDomain_of_pos hpos, ?_⟩
  have h := det_gram_ne_zero (eb d).toBasis (jetOf (low q)).1 hpos
  have he : gramQ q = Matrix.of fun a c =>
      (jetOf (low q)).1 ((eb d).toBasis a) ((eb d).toBasis c) := by
    ext a c
    simp only [gramQ, Matrix.of_apply, OrthonormalBasis.coe_toBasis, jetOf_fst_apply]
  rw [he]
  exact h

/-- The Christoffel coefficient `Γ^a_{ib}` of a jet. -/
def chr {n : ℕ} (q : JSp d (n + 2)) (i b a : Fin d) : ℝ :=
  ∑ c, (gramQ q)⁻¹ a c *
    ((1 / 2 : ℝ) * (low q (idx1 i b c) + low q (idx1 b i c) - low q (idx1 c i b)))

theorem contDiffOn_chr (n : ℕ) (i b a : Fin d) :
    ContDiffOn ℝ ∞ (fun q : JSp d (n + 2) => chr q i b a) (Dom d n) := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  unfold chr
  refine ContDiffAt.sum fun c _ => ContDiffAt.mul ?_ ?_
  · exact DifferentialGeometry.Analysis.contDiffAt_inv_of_entries
      (fun q : JSp d (n + 2) => gramQ q) (fun a c => contDiff_gramQ a c) hq.2 a c
  · exact (contDiff_const.mul (((contDiff_low_apply _).add (contDiff_low_apply _)).sub
      (contDiff_low_apply _))).contDiffAt

theorem christoffelVec_eq_sum_chr (G : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
    (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) (i b : Fin d) :
    christoffelVec (G y) (fderiv ℝ G y) (eb d i) (eb d b) =
      ∑ a, chr (coordJet G (n + 2) y) i b a • eb d a := by
  have hg : gramInv (G y) = (gramQ (coordJet G (n + 2) y))⁻¹ := by
    unfold gramInv
    congr 1
  have h1 : ∀ i b c, fderiv ℝ G y (eb d i) (eb d b) (eb d c) =
      low (coordJet G (n + 2) y) (idx1 i b c) := fun i b c => by
    rw [low_coordJet, coordJet_idx1]
  unfold christoffelVec chr
  rw [hg]
  simp only [h1, Finset.sum_smul]

/-! ## The universal functions -/

/-- **The universal functions.** `psi F l s q` is `T_l(e_{s_0}, …, e_{s_{l+3}})` in terms of
the `(l + 2)`-jet `q` of `G`. -/
def psi (F : MetricJet2 d →
      ContinuousMultilinearMap ℝ (fun _ : Fin (0 + 4) => EuclideanSpace ℝ (Fin d)) ℝ) :
    (l : ℕ) → (Fin (l + 4) → Fin d) → JSp d (l + 2) → ℝ
  | 0, s, q => F (jetOf (low q)) (fun r => eb d (s r))
  | l + 1, s, q =>
      fderiv ℝ (psi F l (Fin.tail s)) (down q) (jshift (s 0) q) -
        ∑ r, ∑ a, chr q (s 0) (Fin.tail s r) a *
          psi F l (Function.update (Fin.tail s) r a) (down q)

variable {F : MetricJet2 d →
  ContinuousMultilinearMap ℝ (fun _ : Fin (0 + 4) => EuclideanSpace ℝ (Fin d)) ℝ}

theorem contDiffOn_psi (hF : ContDiffOn ℝ ∞ F (jetDomain d)) :
    ∀ (l : ℕ) (s : Fin (l + 4) → Fin d), ContDiffOn ℝ ∞ (psi F l s) (Dom d l)
  | 0, s => by
    change ContDiffOn ℝ ∞ (fun q : JSp d (0 + 2) => F (jetOf (low q)) (fun r => eb d (s r)))
      (Dom d 0)
    have h1 : ContDiffOn ℝ ∞ (F ∘ fun q : JSp d (0 + 2) => jetOf (low q)) (Dom d 0) :=
      hF.comp ((contDiff_jetOf (d := d)).comp (contDiff_low (n := 0))).contDiffOn fun _ hq => hq.1
    exact (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin (0 + 4) => EuclideanSpace ℝ (Fin d)) ℝ
        (fun r => eb d (s r))).contDiff.comp_contDiffOn h1
  | l + 1, s => by
    change ContDiffOn ℝ ∞ (fun q : JSp d (l + 1 + 2) =>
      fderiv ℝ (psi F l (Fin.tail s)) (down q) (jshift (s 0) q) -
        ∑ r, ∑ a, chr q (s 0) (Fin.tail s r) a *
          psi F l (Function.update (Fin.tail s) r a) (down q)) (Dom d (l + 1))
    have hd := (contDiffOn_psi hF l (Fin.tail s)).fderiv_of_isOpen (isOpen_Dom l) (m := ∞)
      (by simp)
    have h1 : ContDiffOn ℝ ∞ (fun q : JSp d (l + 1 + 2) =>
        fderiv ℝ (psi F l (Fin.tail s)) (down q)) (Dom d (l + 1)) :=
      hd.comp contDiff_down.contDiffOn fun _ hq => hq
    refine (h1.clm_apply (contDiff_jshift (s 0)).contDiffOn).sub ?_
    refine ContDiffOn.sum fun r _ => ContDiffOn.sum fun a _ => ContDiffOn.mul ?_ ?_
    · exact contDiffOn_chr (l + 1) _ _ _
    · exact (contDiffOn_psi hF l _).comp contDiff_down.contDiffOn fun _ hq => hq

/-- Replacing one entry of a basis tuple. -/
theorem update_eb {n : ℕ} (t : Fin n → Fin d) (r : Fin n) (a : Fin d) :
    Function.update (fun r' => eb d (t r')) r (eb d a) =
      fun r' => eb d (Function.update t r a r') := by
  funext r'
  exact (Function.apply_update (fun _ => eb d) t r a r').symm

/-- **Representation by the universal functions.** Where `G(y)` is nondegenerate,
`T_l(y)(e_s) = psi F l s (coordJet G (l + 2) y)`. -/
theorem psi_rep (G : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
    (T : (l : ℕ) → EuclideanSpace ℝ (Fin d) →
      ContinuousMultilinearMap ℝ (fun _ : Fin (l + 4) => EuclideanSpace ℝ (Fin d)) ℝ)
    (V : Set (EuclideanSpace ℝ (Fin d))) (hV : IsOpen V) (hF : ContDiffOn ℝ ∞ F (jetDomain d))
    (hG : ContDiffOn ℝ ∞ G V) (hT : ∀ l, ContDiffOn ℝ ∞ (T l) V)
    (htow : ∀ l, ∀ y ∈ V, ∀ (u : EuclideanSpace ℝ (Fin d))
        (v : Fin (l + 4) → EuclideanSpace ℝ (Fin d)),
      fderiv ℝ (T l) y u v = T (l + 1) y (Fin.cons u v) +
        ∑ r, T l y (Function.update v r (christoffelVec (G y) (fderiv ℝ G y) u (v r))))
    (hT0 : ∀ y ∈ V, T 0 y = F (jet2 G y)) :
    ∀ (l : ℕ), ∀ y ∈ V ∩ coordJet G 2 ⁻¹' Dom d 0, ∀ s : Fin (l + 4) → Fin d,
      T l y (fun r => eb d (s r)) = psi F l s (coordJet G (l + 2) y) := by
  have hcont : ContinuousOn (coordJet G 2) V := fun y hy =>
    (differentiableAt_coordJet G (hG.contDiffAt (hV.mem_nhds hy)) 2).continuousAt
      |>.continuousWithinAt
  have hV' : IsOpen (V ∩ coordJet G 2 ⁻¹' Dom d 0) :=
    hcont.isOpen_inter_preimage hV (isOpen_Dom 0)
  intro l
  induction l with
  | zero =>
    intro y hy s
    rw [hT0 y hy.1, ← jetOf_coordJet G y]
    rfl
  | succ l ih =>
    intro y hy s
    have hGy : ContDiffAt ℝ ∞ G y := hG.contDiffAt (hV.mem_nhds hy.1)
    have hs : (fun r => eb d (s r)) =
        (Fin.cons (eb d (s 0)) (fun r => eb d (Fin.tail s r)) : Fin (l + 1 + 4) → _) := by
      conv_lhs => rw [← Fin.cons_self_tail s]
      exact Fin.comp_cons _ _ _
    have htw : fderiv ℝ (T l) y (eb d (s 0)) (fun r => eb d (Fin.tail s r)) =
        T (l + 1) y (Fin.cons (eb d (s 0)) (fun r => eb d (Fin.tail s r))) +
          ∑ r, T l y (Function.update (fun r => eb d (Fin.tail s r)) r
            (christoffelVec (G y) (fderiv ℝ G y) (eb d (s 0)) (eb d (Fin.tail s r)))) :=
      htow l y hy.1 (eb d (s 0)) (fun r => eb d (Fin.tail s r))
    -- the derivative term
    have hTd : DifferentiableAt ℝ (T l) y :=
      ((hT l).contDiffAt (hV.mem_nhds hy.1)).differentiableAt (by simp)
    have hdom : coordJet G (l + 2) y ∈ Dom d l := hy.2
    have hψ : DifferentiableAt ℝ (psi F l (Fin.tail s)) (coordJet G (l + 2) y) :=
      ((contDiffOn_psi hF l (Fin.tail s)).contDiffAt
        ((isOpen_Dom l).mem_nhds hdom)).differentiableAt (by simp)
    have hA : fderiv ℝ (T l) y (eb d (s 0)) (fun r => eb d (Fin.tail s r)) =
        fderiv ℝ (psi F l (Fin.tail s)) (coordJet G (l + 2) y)
          (jshift (s 0) (coordJet G (l + 2 + 1) y)) := by
      have hL : fderiv ℝ (T l) y (eb d (s 0)) (fun r => eb d (Fin.tail s r)) =
          fderiv ℝ (fun y' => T l y' (fun r => eb d (Fin.tail s r))) y (eb d (s 0)) := by
        rw [fderiv_continuousMultilinear_apply_const hTd]
        rfl
      have hev : (fun y' => T l y' (fun r => eb d (Fin.tail s r))) =ᶠ[𝓝 y]
          psi F l (Fin.tail s) ∘ coordJet G (l + 2) := by
        filter_upwards [hV'.mem_nhds hy] with y' hy'
        exact ih y' hy' (Fin.tail s)
      rw [hL, hev.fderiv_eq, (hψ.hasFDerivAt.comp y
        (differentiableAt_coordJet G hGy (l + 2)).hasFDerivAt).fderiv]
      change fderiv ℝ (psi F l (Fin.tail s)) (coordJet G (l + 2) y)
        (fderiv ℝ (coordJet G (l + 2)) y (eb d (s 0))) = _
      rw [fderiv_coordJet G hGy (l + 2) (s 0)]
    -- the Christoffel terms
    have hB : ∑ r, T l y (Function.update (fun r => eb d (Fin.tail s r)) r
          (christoffelVec (G y) (fderiv ℝ G y) (eb d (s 0)) (eb d (Fin.tail s r)))) =
        ∑ r, ∑ a, chr (coordJet G (l + 1 + 2) y) (s 0) (Fin.tail s r) a *
          psi F l (Function.update (Fin.tail s) r a) (coordJet G (l + 2) y) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [christoffelVec_eq_sum_chr G (l + 1) y,
        ← ContinuousMultilinearMap.toContinuousLinearMap_apply, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, ContinuousMultilinearMap.toContinuousLinearMap_apply, smul_eq_mul, update_eb,
        ih y hy]
    rw [hA, hB] at htw
    rw [hs]
    change _ = fderiv ℝ (psi F l (Fin.tail s)) (coordJet G (l + 2) y)
          (jshift (s 0) (coordJet G (l + 1 + 2) y)) -
        ∑ r, ∑ a, chr (coordJet G (l + 1 + 2) y) (s 0) (Fin.tail s r) a *
          psi F l (Function.update (Fin.tail s) r a) (coordJet G (l + 2) y)
    exact eq_sub_of_add_eq htw.symm

end RicciFlow.Analysis.Heat.HamiltonChart.TowerJet

namespace RicciFlow.Analysis.Heat.HamiltonChart

open RicciFlow.Analysis.Heat.ChartRicciGrowth RicciFlow.Analysis.Heat.ChartCurvature
open RicciFlow.Analysis.Heat.HamiltonChart.TowerJet
open RicciFlow.Analysis.Heat.ParabolicInterior (MetricJet2)

/-- **The Euclidean tower bound** (`TowerJetBoundStatement`), proved. -/
theorem towerJetBound : TowerJetBoundStatement := by
  intro d m lam B F hlam hF
  classical
  let K : Set (JSp d (m + 2)) := Metric.closedBall 0 B ∩
    ⋂ v : EuclideanSpace ℝ (Fin d), {q | lam * ‖v‖ ^ 2 ≤ (jetOf (low q)).1 v v}
  have hJc : Continuous fun q : JSp d (m + 2) => jetOf (low q) :=
    ((contDiff_jetOf (d := d)).comp (contDiff_low (n := m))).continuous
  have hKc : IsCompact K := by
    refine (isCompact_closedBall 0 B).inter_right (isClosed_iInter fun v => ?_)
    exact isClosed_le continuous_const
      ((hJc.fst.clm_apply continuous_const).clm_apply continuous_const)
  have hKD : K ⊆ Dom d m := fun q hq => mem_Dom_of_coercive hlam (Set.mem_iInter.1 hq.2)
  have hb : ∀ s : Fin (m + 4) → Fin d, ∃ C, ∀ q ∈ K, ‖psi F m s q‖ ≤ C := fun s =>
    hKc.exists_bound_of_continuousOn ((contDiffOn_psi hF m s).continuousOn.mono hKD)
  choose Cs hCs using hb
  refine ⟨∑ s, Cs s * ‖basisProd (eb d).toBasis s‖, ?_⟩
  intro G T V z hV hz hG hT htow hT0 hlow hjet
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hjet 0 (by omega))
  have hcoer : ∀ n v, lam * ‖v‖ ^ 2 ≤ (jetOf (low (coordJet G (n + 2) z))).1 v v :=
    fun _ v => (hlow v).trans_eq
      (congrArg (fun p : MetricJet2 d => p.1 v v) (jetOf_coordJet G z)).symm
  have hzD : z ∈ V ∩ coordJet G 2 ⁻¹' Dom d 0 := ⟨hz, mem_Dom_of_coercive hlam (hcoer 0)⟩
  have hzK : coordJet G (m + 2) z ∈ K := by
    refine ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hB0).2 fun x => ?_),
      Set.mem_iInter.2 fun v => ?_⟩
    · obtain ⟨⟨k, w⟩, a, b⟩ := x
      change ‖iteratedFDeriv ℝ (k : ℕ) G z (fun r => eb d (w r)) (eb d a) (eb d b)‖ ≤ B
      set A := iteratedFDeriv ℝ (k : ℕ) G z
      calc ‖A (fun r => eb d (w r)) (eb d a) (eb d b)‖
          ≤ ‖A (fun r => eb d (w r)) (eb d a)‖ * ‖eb d b‖ := (A _ _).le_opNorm _
        _ ≤ ‖A (fun r => eb d (w r))‖ * ‖eb d a‖ * ‖eb d b‖ := by
            gcongr
            exact (A _).le_opNorm _
        _ ≤ ‖A‖ * (∏ r, ‖eb d (w r)‖) * ‖eb d a‖ * ‖eb d b‖ := by
            gcongr
            exact A.le_opNorm _
        _ = ‖A‖ := by simp
        _ ≤ B := hjet k (Nat.lt_succ_iff.1 k.2)
    · exact hcoer m v
  have hrep := psi_rep G T V hV hF hG hT htow hT0 m z hzD
  rw [cmm_eq_sum_basisProd (eb d).toBasis (T m z)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_smul]
  gcongr
  simp only [OrthonormalBasis.coe_toBasis]
  rw [hrep s]
  exact hCs s _ hzK

end RicciFlow.Analysis.Heat.HamiltonChart

import IndexTheory.Index.SpinorFirstJetH2Image4
import IndexTheory.Index.OrderedWordNorm
import Mathlib.Tactic.Linter

/-!
# P2: the third-order commutator of a first-order operator with ordered partials

For a first-order operator `P = firstOrder a b std` on `ℝⁿ` with smooth compactly supported
coefficients, in the standard coordinate directions, and every word `α` of length three:

`‖P(∂^α u)‖_{L²} ≤ B (‖∂^α (P u)‖_{L²} + orderedJetNorm 3 u)`

for every smooth compactly supported `u`, with one constant `B` chosen before `u`.

The proof composes Codex's generic commutator bounds at orders 0, 1 and 2
(`FirstOrderJetEstimate.exists_firstJet_image_bound`,
`FirstJetH1Estimate.exists_firstJet_image_derivative_bound`,
`FirstJetH2Estimate.exists_firstJet_image_secondDerivative_bound`); every remaining term is an
ordered partial of `u` of order at most three.
-/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace IndexTheory.Index.ThirdOrderCommutator
open MeasureTheory Filter Set FirstOrderGraphMollification OrderedWordNorm
open scoped ContDiff Topology ENNReal
variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The standard coordinate directions. -/
abbrev std : Fin n → E := fun k => EuclideanSpace.single k 1

/-- The ordered jet norm through order three of a smooth compactly supported function is finite. -/
theorem orderedJetNorm_three_ne_top {u : E → V} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    orderedJetNorm 3 u ≠ ⊤ := by
  unfold orderedJetNorm
  refine (ENNReal.sum_lt_top.mpr fun j _ => ENNReal.sum_lt_top.mpr fun β _ => ?_).ne
  exact (memLp_orderedPartial j β hu huc).eLpNorm_lt_top

/-- Each ordered partial of order at most three is bounded by the ordered jet norm. -/
theorem eLpNorm_orderedPartial_le_jet (u : E → V) (j : ℕ) (hj : j ≤ 3) (β : Fin j → Fin n) :
    eLpNorm (orderedPartial j β u) 2 volume ≤ orderedJetNorm 3 u := by
  unfold orderedJetNorm
  calc eLpNorm (orderedPartial j β u) 2 volume
      ≤ ∑ γ : Fin j → Fin n, eLpNorm (orderedPartial j γ u) 2 volume :=
        Finset.single_le_sum (f := fun γ => eLpNorm (orderedPartial j γ u) 2 volume)
          (fun _ _ => bot_le) (Finset.mem_univ β)
    _ ≤ _ := Finset.single_le_sum (f := fun k => ∑ γ : Fin k → Fin n,
          eLpNorm (orderedPartial k γ u) 2 volume) (fun _ _ => bot_le)
          (Finset.mem_range.mpr (by omega))

/-- The real form of `eLpNorm_orderedPartial_le_jet`. -/
theorem toReal_orderedPartial_le_jet {u : E → V} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) (j : ℕ) (hj : j ≤ 3) (β : Fin j → Fin n) :
    (eLpNorm (orderedPartial j β u) 2 volume).toReal ≤ (orderedJetNorm 3 u).toReal :=
  ENNReal.toReal_mono (orderedJetNorm_three_ne_top hu huc) (eLpNorm_orderedPartial_le_jet u j hj β)

private theorem sum_le_card_mul {m : ℕ} (f : Fin m → ℝ) (J : ℝ) (h : ∀ j, f j ≤ J) :
    ∑ j, f j ≤ m * J := by
  calc ∑ j, f j ≤ ∑ _j : Fin m, J := Finset.sum_le_sum fun j _ => h j
    _ = m * J := by simp

/-- **P2.** The third-order commutator bound. -/
theorem exists_thirdOrder_commutator_bound (a : Fin n → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (α : Fin 3 → Fin n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : E → V, ContDiff ℝ ∞ u → HasCompactSupport u →
      (eLpNorm (firstOrder a b std (orderedPartial 3 α u)) 2 volume).toReal ≤
        B * ((eLpNorm (orderedPartial 3 α (firstOrder a b std u)) 2 volume).toReal +
          (orderedJetNorm 3 u).toReal) := by
  classical
  let w : E := std (α 0)
  let z : E := std (α 1)
  let t : E := std (α 2)
  obtain ⟨B0, hB0, h0⟩ := FirstOrderJetEstimate.exists_firstJet_image_bound a b std t ha hac hb hbc
  obtain ⟨B1, hB1, h1⟩ :=
    FirstJetH1Estimate.exists_firstJet_image_derivative_bound a b std z t ha hac hb hbc
  obtain ⟨B2, hB2, h2⟩ :=
    FirstJetH2Estimate.exists_firstJet_image_secondDerivative_bound a b std w z t ha hac hb hbc
  let K : ℝ := 4 + 4 * n
  have hK : 1 ≤ K := by
    dsimp only [K]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  refine ⟨B0 * (1 + B1 + B1 * B2) * K,
    mul_nonneg (mul_nonneg hB0 (by nlinarith [mul_nonneg hB1 hB2])) (by linarith), ?_⟩
  intro u hu huc
  let J := (orderedJetNorm 3 u).toReal
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  have hJ := toReal_orderedPartial_le_jet hu huc
  -- the intermediate functions
  let V1 : E → V := fun y => fderiv ℝ u y w
  let U : E → V := fun y => fderiv ℝ V1 y z
  have hV1 : ContDiff ℝ ∞ V1 := hu.fderiv_right (m := ∞) le_rfl |>.clm_apply contDiff_const
  have hV1c : HasCompactSupport V1 := huc.fderiv_apply ℝ w
  have hU : ContDiff ℝ ∞ U := hV1.fderiv_right (m := ∞) le_rfl |>.clm_apply contDiff_const
  have hUc : HasCompactSupport U := hV1c.fderiv_apply ℝ z
  have e0 := h0 U hU hUc
  have e1 := h1 V1 hV1 hV1c
  have e2 := h2 u hu huc
  -- name the three linked quantities
  set X := (eLpNorm (firstOrder a b std (orderedPartial 3 α u)) 2 volume).toReal with hX
  set G := (eLpNorm (orderedPartial 3 α (firstOrder a b std u)) 2 volume).toReal with hG
  set Y := (eLpNorm (fun x => fderiv ℝ (firstOrder a b std U) x t) 2 volume).toReal with hY
  set Z := (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (firstOrder a b std V1) y z) x t) 2
    volume).toReal with hZ
  -- e0 : X ≤ B0 * (‖U‖ + Y + Σ ‖∂_j U‖)
  have f0 : X ≤ B0 * ((1 + n) * J + Y) := by
    have hU' : (eLpNorm U 2 volume).toReal ≤ J := hJ 2 (by norm_num) ![α 0, α 1]
    have hs : ∑ j, (eLpNorm (fun y => fderiv ℝ U y (std j)) 2 volume).toReal ≤ n * J :=
      sum_le_card_mul _ J fun j => hJ 3 (by norm_num) ![α 0, α 1, j]
    have := e0
    calc X ≤ B0 * ((eLpNorm U 2 volume).toReal + Y +
          ∑ j, (eLpNorm (fun y => fderiv ℝ U y (std j)) 2 volume).toReal) := this
      _ ≤ B0 * ((1 + n) * J + Y) := by
        apply mul_le_mul_of_nonneg_left _ hB0; nlinarith
  -- e1 : Y ≤ B1 * (‖V1‖ + ‖∂_t V1‖ + Z + Σ (‖∂_j V1‖ + ‖∂_t ∂_j V1‖))
  have f1 : Y ≤ B1 * ((2 + 2 * n) * J + Z) := by
    have a1 : (eLpNorm V1 2 volume).toReal ≤ J := hJ 1 (by norm_num) ![α 0]
    have a2 : (eLpNorm (fun x => fderiv ℝ V1 x t) 2 volume).toReal ≤ J :=
      hJ 2 (by norm_num) ![α 0, α 2]
    have hs : ∑ j, ((eLpNorm (fun x => fderiv ℝ V1 x (std j)) 2 volume).toReal +
        (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ V1 y (std j)) x t) 2 volume).toReal) ≤
        n * (2 * J) :=
      sum_le_card_mul _ (2 * J) fun j => by
        have b1 : (eLpNorm (fun x => fderiv ℝ V1 x (std j)) 2 volume).toReal ≤ J :=
          hJ 2 (by norm_num) ![α 0, j]
        have b2 : (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ V1 y (std j)) x t) 2
            volume).toReal ≤ J := hJ 3 (by norm_num) ![α 0, j, α 2]
        linarith
    calc Y ≤ B1 * ((eLpNorm V1 2 volume).toReal +
          (eLpNorm (fun x => fderiv ℝ V1 x t) 2 volume).toReal + Z +
          ∑ j, ((eLpNorm (fun x => fderiv ℝ V1 x (std j)) 2 volume).toReal +
            (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ V1 y (std j)) x t) 2
              volume).toReal)) := e1
      _ ≤ B1 * ((2 + 2 * n) * J + Z) := by
        apply mul_le_mul_of_nonneg_left _ hB1; nlinarith
  -- e2 : Z ≤ B2 * (‖u‖ + ‖∂_z u‖ + ‖∂_t u‖ + ‖∂_t∂_z u‖ + G + Σ (four jets))
  have f2 : Z ≤ B2 * ((4 + 4 * n) * J + G) := by
    have c1 : (eLpNorm u 2 volume).toReal ≤ J := hJ 0 (by norm_num) Fin.elim0
    have c2 : (eLpNorm (fun x => fderiv ℝ u x z) 2 volume).toReal ≤ J := hJ 1 (by norm_num) ![α 1]
    have c3 : (eLpNorm (fun x => fderiv ℝ u x t) 2 volume).toReal ≤ J := hJ 1 (by norm_num) ![α 2]
    have c4 : (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ u y z) x t) 2 volume).toReal ≤ J :=
      hJ 2 (by norm_num) ![α 1, α 2]
    have hs : ∑ j, ((eLpNorm (fun x => fderiv ℝ u x (std j)) 2 volume).toReal +
        (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ u y (std j)) x z) 2 volume).toReal +
        (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ u y (std j)) x t) 2 volume).toReal +
        (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ
          (fun z' => fderiv ℝ u z' (std j)) y z) x t) 2 volume).toReal) ≤ n * (4 * J) :=
      sum_le_card_mul _ (4 * J) fun j => by
        have d1 : (eLpNorm (fun x => fderiv ℝ u x (std j)) 2 volume).toReal ≤ J :=
          hJ 1 (by norm_num) ![j]
        have d2 : (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ u y (std j)) x z) 2
            volume).toReal ≤ J := hJ 2 (by norm_num) ![j, α 1]
        have d3 : (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ u y (std j)) x t) 2
            volume).toReal ≤ J := hJ 2 (by norm_num) ![j, α 2]
        have d4 : (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ
            (fun z' => fderiv ℝ u z' (std j)) y z) x t) 2 volume).toReal ≤ J :=
          hJ 3 (by norm_num) ![j, α 1, α 2]
        linarith
    calc Z ≤ B2 * ((eLpNorm u 2 volume).toReal +
          (eLpNorm (fun x => fderiv ℝ u x z) 2 volume).toReal +
          (eLpNorm (fun x => fderiv ℝ u x t) 2 volume).toReal +
          (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ u y z) x t) 2 volume).toReal + G +
          ∑ j, ((eLpNorm (fun x => fderiv ℝ u x (std j)) 2 volume).toReal +
            (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ u y (std j)) x z) 2 volume).toReal +
            (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ u y (std j)) x t) 2 volume).toReal +
            (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ
              (fun z' => fderiv ℝ u z' (std j)) y z) x t) 2 volume).toReal)) := e2
      _ ≤ B2 * ((4 + 4 * n) * J + G) := by
        apply mul_le_mul_of_nonneg_left _ hB2; nlinarith
  -- combine
  have hG0 : 0 ≤ G := ENNReal.toReal_nonneg
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have k1 : (1 + n) * J ≤ K * J := by dsimp only [K]; nlinarith
  have k2 : (2 + 2 * n) * J ≤ K * J := by dsimp only [K]; nlinarith
  have hZ' : Z ≤ B2 * (K * J + G) := f2
  have hY' : Y ≤ B1 * (K * J + B2 * (K * J + G)) :=
    f1.trans (mul_le_mul_of_nonneg_left (by linarith) hB1)
  have hX' : X ≤ B0 * (K * J + B1 * (K * J + B2 * (K * J + G))) :=
    f0.trans (mul_le_mul_of_nonneg_left (by linarith) hB0)
  have hKJ : K * J + G ≤ K * (J + G) := by nlinarith
  calc X ≤ B0 * (K * J + B1 * (K * J + B2 * (K * J + G))) := hX'
    _ ≤ B0 * ((1 + B1 + B1 * B2) * (K * J + G)) := by
        apply mul_le_mul_of_nonneg_left _ hB0
        have : K * J ≤ K * J + G := by linarith
        nlinarith [mul_nonneg hB1 hB2, mul_nonneg hB1 (show 0 ≤ K * J + G by positivity)]
    _ ≤ B0 * ((1 + B1 + B1 * B2) * (K * (J + G))) := by
        apply mul_le_mul_of_nonneg_left _ hB0
        exact mul_le_mul_of_nonneg_left hKJ (by positivity)
    _ = B0 * (1 + B1 + B1 * B2) * K * (G + J) := by ring

end IndexTheory.Index.ThirdOrderCommutator
#lint- only unusedArguments simpNF checkType synTaut

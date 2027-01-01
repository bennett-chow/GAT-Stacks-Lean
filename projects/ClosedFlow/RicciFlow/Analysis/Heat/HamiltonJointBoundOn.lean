/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.HamiltonChartChildren

/-! # Time derivatives from the coordinate flow equation on a fixed set

Hamilton, *A compactness property for solutions of the Ricci flow*, Amer. J. Math. 117 (1995),
proof of Lemma 2.4 (reduction of time derivatives to spatial ones). The project's
`coordinateFlowJointBound` bounds the joint derivatives on compact subsets of the *open* set
`W` on which the equation holds and the spatial bounds are known. Here the spatial bounds and
the ellipticity are only asked on a fixed subset `Z ⊆ W` (for instance a closed time window
`[a, b] × K`, with `W` an open neighbourhood on which each family is smooth), and the
conclusion is on `Z`. The argument is pointwise, so it is the same: the classes
`TimeGoodOn W Z j` (all spatial derivatives of `∂_σ^l F`, `l ≤ j`, eventually bounded on `Z`)
are closed under spatial differentiation, pairing and composition with a function smooth on
an open set containing the values.

## Main results

* `coordinateFlowJointBoundOn`: if `∂_σ G = R(j²_z G)` on an open `W`, `G i` is pointwise
  positive definite on `W`, uniformly elliptic on `Z ⊆ W`, and every spatial derivative is
  eventually bounded on `Z`, then so is every joint derivative.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology Manifold

namespace RicciFlow.Analysis.Heat.HamiltonChart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section DefsOn

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every spatial derivative is eventually bounded on `Z`. -/
def SpatialBoundOn (Z : Set (ℝ × E)) (F : ℕ → ℝ × E → X) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ q ∈ Z,
    ‖iteratedFDeriv ℝ k (fun z => F i (q.1, z)) q.2‖ ≤ C

/-- Eventually smooth on `W`, with spatial bounds on `Z`. -/
def SpatialBaseOn (W Z : Set (ℝ × E)) (F : ℕ → ℝ × E → X) : Prop :=
  (∀ᶠ i in atTop, ContDiffOn ℝ ∞ (F i) W) ∧ SpatialBoundOn Z F

/-- `SpatialBaseOn` for `∂_σ^l F`, `l ≤ j`. -/
def TimeGoodOn (W Z : Set (ℝ × E)) : ℕ → (ℕ → ℝ × E → X) → Prop
  | 0, F => SpatialBaseOn W Z F
  | j + 1, F => SpatialBaseOn W Z F ∧ TimeGoodOn W Z j (dTime F)

end DefsOn

section ClosureOn

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {W Z : Set (ℝ × E)}

theorem goodOn_base : ∀ {j : ℕ} {F : ℕ → ℝ × E → X}, TimeGoodOn W Z j F →
    SpatialBaseOn W Z F
  | 0, _, h => h
  | _ + 1, _, h => h.1

theorem goodOn_of_succ : ∀ {j : ℕ} {F : ℕ → ℝ × E → X}, TimeGoodOn W Z (j + 1) F →
    TimeGoodOn W Z j F
  | 0, _, h => h.1
  | _ + 1, _, h => ⟨h.1, goodOn_of_succ h.2⟩

theorem goodOn_congr (hW : IsOpen W) (hZ : Z ⊆ W) : ∀ {j : ℕ} {F F' : ℕ → ℝ × E → X},
    TimeGoodOn W Z j F → (∀ᶠ i in atTop, EqOn (F i) (F' i) W) → TimeGoodOn W Z j F' := by
  have hbase : ∀ {F F' : ℕ → ℝ × E → X}, SpatialBaseOn W Z F →
      (∀ᶠ i in atTop, EqOn (F i) (F' i) W) → SpatialBaseOn W Z F' := by
    intro F F' h he
    refine ⟨(h.1.and he).mono fun i hi => hi.1.congr fun q hq => (hi.2 hq).symm, ?_⟩
    intro k
    obtain ⟨C, hC⟩ := h.2 k
    refine ⟨C, (hC.and he).mono fun i hi q hq => ?_⟩
    have hev : (fun z => F i (q.1, z)) =ᶠ[𝓝 q.2] fun z => F' i (q.1, z) :=
      Filter.eventually_of_mem (space_mem_nhds hW (hZ hq)) fun z hz => hi.2 hz
    rw [← (hev.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hi.1 q hq
  intro j
  induction j with
  | zero => exact fun h he => hbase h he
  | succ j ih =>
    intro F F' h he
    refine ⟨hbase h.1 he, ih h.2 (he.mono fun i hi q hq => ?_)⟩
    have hev : (fun τ => F i (τ, q.2)) =ᶠ[𝓝 q.1] fun τ => F' i (τ, q.2) :=
      Filter.eventually_of_mem (time_mem_nhds hW hq) fun τ hτ => hi hτ
    exact hev.deriv_eq

theorem baseOn_dSpace (hW : IsOpen W) {F : ℕ → ℝ × E → X} (h : SpatialBaseOn W Z F) :
    SpatialBaseOn W Z (dSpace F) := by
  refine ⟨h.1.mono fun i hi => contDiffOn_dSpace hW hi, fun k => ?_⟩
  obtain ⟨C, hC⟩ := h.2 (k + 1)
  refine ⟨C, hC.mono fun i hi q hq => ?_⟩
  have : (fun z => dSpace F i (q.1, z)) = fderiv ℝ (fun z => F i (q.1, z)) := rfl
  rw [this, norm_iteratedFDeriv_fderiv]
  exact hi q hq

theorem goodOn_dSpace (hW : IsOpen W) (hZ : Z ⊆ W) : ∀ {j : ℕ} {F : ℕ → ℝ × E → X},
    TimeGoodOn W Z j F → TimeGoodOn W Z j (dSpace F)
  | 0, _, h => baseOn_dSpace hW h
  | j + 1, _, h => ⟨baseOn_dSpace hW h.1, goodOn_congr hW hZ
      (goodOn_dSpace hW hZ (j := j) h.2)
      (h.1.1.mono fun _ hi _ hq => (dTime_dSpace hW hi hq).symm)⟩

theorem baseOn_pair (hW : IsOpen W) (hZ : Z ⊆ W) {F : ℕ → ℝ × E → X} {H : ℕ → ℝ × E → Y}
    (hF : SpatialBaseOn W Z F) (hH : SpatialBaseOn W Z H) :
    SpatialBaseOn W Z (pairF F H) := by
  refine ⟨(hF.1.and hH.1).mono fun i hi => hi.1.prodMk hi.2, fun k => ?_⟩
  obtain ⟨C1, h1⟩ := hF.2 k
  obtain ⟨C2, h2⟩ := hH.2 k
  refine ⟨max C1 C2, ((h1.and h2).and (hF.1.and hH.1)).mono fun i hi q hq => ?_⟩
  have hq' := hW.mem_nhds (hZ hq)
  change ‖iteratedFDeriv ℝ k (fun z => (F i (q.1, z), H i (q.1, z))) q.2‖ ≤ _
  rw [iteratedFDeriv_prodMk (contDiffAt_space (hi.2.1.contDiffAt hq'))
    (contDiffAt_space (hi.2.2.contDiffAt hq')) (natCast_le_infty k),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hi.1.1 q hq) (hi.1.2 q hq)

theorem goodOn_pair (hW : IsOpen W) (hZ : Z ⊆ W) : ∀ {j : ℕ} {F : ℕ → ℝ × E → X}
    {H : ℕ → ℝ × E → Y}, TimeGoodOn W Z j F → TimeGoodOn W Z j H →
    TimeGoodOn W Z j (pairF F H)
  | 0, _, _, hF, hH => baseOn_pair hW hZ hF hH
  | j + 1, _, _, hF, hH => by
    refine ⟨baseOn_pair hW hZ hF.1 hH.1, goodOn_congr hW hZ
      (goodOn_pair hW hZ (j := j) hF.2 hH.2) ((hF.1.1.and hH.1.1).mono fun i hi q hq => ?_)⟩
    exact (((diffAt_time hW hi.1 hq).hasDerivAt.prodMk
      (diffAt_time hW hi.2 hq).hasDerivAt).deriv).symm

/-- Eventual values in a compact subset of `S` over `Z`. -/
def EvCompactRangeOn (Z : Set (ℝ × E)) (S : Set X) (F : ℕ → ℝ × E → X) : Prop :=
  ∃ K, IsCompact K ∧ K ⊆ S ∧ ∀ᶠ i in atTop, ∀ q ∈ Z, F i q ∈ K

theorem compactRangeOn_univ [FiniteDimensional ℝ X] {F : ℕ → ℝ × E → X}
    (h : SpatialBaseOn W Z F) : EvCompactRangeOn Z univ F := by
  obtain ⟨C, hC⟩ := h.2 0
  refine ⟨Metric.closedBall 0 C, isCompact_closedBall 0 C, subset_univ _,
    hC.mono fun i hi q hq => ?_⟩
  have := hi q hq
  rw [norm_iteratedFDeriv_zero] at this
  simpa using this

theorem baseOn_comp (hW : IsOpen W) (hZ : Z ⊆ W) {Ψ : X → Y} {S : Set X} (hS : IsOpen S)
    (hΨ : ContDiffOn ℝ ∞ Ψ S) {F : ℕ → ℝ × E → X} (h : SpatialBaseOn W Z F)
    (hmaps : ∀ᶠ i in atTop, MapsTo (F i) W S) (hr : EvCompactRangeOn Z S F) :
    SpatialBaseOn W Z (fun i q => Ψ (F i q)) := by
  refine ⟨(h.1.and hmaps).mono fun i hi => hΨ.comp hi.1 hi.2, fun k => ?_⟩
  obtain ⟨K, hK, hKS, hFK⟩ := hr
  have hcΨ : ∀ m : ℕ, ∃ C, ∀ y ∈ K, ‖iteratedFDerivWithin ℝ m Ψ S y‖ ≤ C := fun m =>
    hK.exists_bound_of_continuousOn
      ((hΨ.continuousOn_iteratedFDerivWithin (natCast_le_infty m) hS.uniqueDiffOn).mono hKS)
  choose cΨ hcΨ using hcΨ
  choose cF hcF using h.2
  set A := ∑ m ∈ Finset.range (k + 1), max (cΨ m) 0
  set D := 1 + ∑ m ∈ Finset.range (k + 1), max (cF m) 0
  have hA : ∀ m ≤ k, cΨ m ≤ A := fun m hm =>
    (le_max_left _ _).trans (Finset.single_le_sum (f := fun m => max (cΨ m) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))
  have hD : ∀ m ≤ k, cF m ≤ D := fun m hm => by
    have := (le_max_left _ _).trans (Finset.single_le_sum (f := fun m => max (cF m) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))
    linarith
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ∑ m ∈ Finset.range (k + 1), max (cF m) 0 :=
      Finset.sum_nonneg fun _ _ => le_max_right _ _
    linarith
  have hall : ∀ᶠ i in atTop, ∀ m ∈ Finset.range (k + 1), ∀ q ∈ Z,
      ‖iteratedFDeriv ℝ m (fun z => F i (q.1, z)) q.2‖ ≤ cF m :=
    (Filter.eventually_all_finset _).2 fun m _ => hcF m
  refine ⟨k.factorial * A * D ^ k, (((hall.and hFK).and h.1).and hmaps).mono fun i hi q hq => ?_⟩
  obtain ⟨⟨⟨hb, hK'⟩, hsm⟩, hmp⟩ := hi
  set f : E → X := fun z => F i (q.1, z)
  have hO : IsOpen {z : E | (q.1, z) ∈ W} := hW.preimage (continuous_const.prodMk continuous_id)
  have hfO : ContDiffOn ℝ ∞ f {z : E | (q.1, z) ∈ W} :=
    hsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => hz
  have hs : IsOpen ({z : E | (q.1, z) ∈ W} ∩ f ⁻¹' S) :=
    hfO.continuousOn.isOpen_inter_preimage hO hS
  have hx : q.2 ∈ {z : E | (q.1, z) ∈ W} ∩ f ⁻¹' S := ⟨hZ hq, hmp (hZ hq)⟩
  have key := norm_iteratedFDerivWithin_comp_le (g := Ψ) (f := f) (n := k) hΨ
    (hfO.mono inter_subset_left) (natCast_le_infty k) hS.uniqueDiffOn hs.uniqueDiffOn
    (fun z hz => hz.2) hx (C := A) (D := D)
    (fun m hm => (hcΨ m (F i q) (hK' q hq)).trans (hA m hm))
    (fun m hm1 hm => by
      rw [iteratedFDerivWithin_of_isOpen m hs hx]
      exact (hb m (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) q hq).trans
        ((hD m hm).trans (le_self_pow₀ hD1 (by omega))))
  rw [iteratedFDerivWithin_of_isOpen k hs hx] at key
  exact key

end ClosureOn

section CompOn

variable {W Z : Set (ℝ × E)}

theorem goodOn_comp (hW : IsOpen W) (hZ : Z ⊆ W) : ∀ (j : ℕ) {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (Ψ : X → Y) (S : Set X), IsOpen S →
    ContDiffOn ℝ ∞ Ψ S → ∀ F : ℕ → ℝ × E → X, TimeGoodOn W Z j F →
    (∀ᶠ i in atTop, MapsTo (F i) W S) → EvCompactRangeOn Z S F →
    TimeGoodOn W Z j (fun i q => Ψ (F i q)) := by
  intro j
  induction j with
  | zero => exact fun Ψ S hS hΨ F hF hm hr => baseOn_comp hW hZ hS hΨ hF hm hr
  | succ j ih =>
    intro X Y _ _ _ _ _ _ Ψ S hS hΨ F hF hm hr
    refine ⟨baseOn_comp hW hZ hS hΨ hF.1 hm hr, ?_⟩
    have hA : TimeGoodOn W Z j (fun i q => fderiv ℝ Ψ (F i q)) :=
      ih (fderiv ℝ Ψ) S hS (hΨ.fderiv_of_isOpen hS (m := ∞) (by exact_mod_cast le_top)) F
        (goodOn_of_succ hF) hm hr
    have hP := goodOn_pair hW hZ hA hF.2
    have hEv := ih (Y := Y) (fun p : (X →L[ℝ] Y) × X => p.1 p.2) univ isOpen_univ
      (contDiff_fst.clm_apply contDiff_snd).contDiffOn _ hP
      (Eventually.of_forall fun _ => mapsTo_univ _ _) (compactRangeOn_univ (goodOn_base hP))
    refine goodOn_congr hW hZ hEv ((hF.1.1.and hm).mono fun i hi q hq => ?_)
    have hΨd : DifferentiableAt ℝ Ψ (F i q) :=
      (hΨ.contDiffAt (hS.mem_nhds (hi.2 hq))).differentiableAt (by simp)
    exact ((hΨd.hasFDerivAt.comp_hasDerivAt q.1 (diffAt_time hW hi.1 hq).hasDerivAt).deriv).symm

end CompOn

section JointOn

variable [FiniteDimensional ℝ E] {W Z : Set (ℝ × E)}

theorem jointOn_bound (hW : IsOpen W) (hZ : Z ⊆ W) : ∀ (n : ℕ) {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (F : ℕ → ℝ × E → X),
    (∀ j, TimeGoodOn W Z j F) →
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ q ∈ Z, ‖iteratedFDeriv ℝ n (F i) q‖ ≤ C := by
  intro n
  induction n with
  | zero =>
    intro X _ _ _ F hF
    obtain ⟨C, hC⟩ := (goodOn_base (hF 0)).2 0
    refine ⟨C, hC.mono fun i hi q hq => ?_⟩
    have := hi q hq
    rw [norm_iteratedFDeriv_zero] at this ⊢
    exact this
  | succ n ih =>
    intro X _ _ _ F hF
    have hH : ∀ j, TimeGoodOn W Z j
        (fun i q => jointLin (pairF (dTime F) (dSpace F) i q)) := fun j =>
      goodOn_comp hW hZ j (jointLin (E := E) (X := X)) univ isOpen_univ
        (contDiff_jointLin (E := E) (X := X)).contDiffOn _
        (goodOn_pair hW hZ (hF (j + 1)).2 (goodOn_dSpace hW hZ (hF j)))
        (Eventually.of_forall fun _ => mapsTo_univ _ _)
        (compactRangeOn_univ (goodOn_base (goodOn_pair hW hZ (hF 1).2
          (goodOn_dSpace hW hZ (hF 0)))))
    obtain ⟨C, hC⟩ := ih (X := ℝ × E →L[ℝ] X) _ hH
    refine ⟨C, (hC.and (goodOn_base (hF 0)).1).mono fun i hi q hq => ?_⟩
    have hev : fderiv ℝ (F i) =ᶠ[𝓝 q] fun q' => jointLin (pairF (dTime F) (dSpace F) i q') :=
      Filter.eventually_of_mem (hW.mem_nhds (hZ hq)) fun q' hq' => by
        rw [jointLin_eq (fderiv ℝ (F i) q')]
        simp only [pairF, dTime, dSpace]
        rw [dTime_eq hW hi.2 hq', dSpace_eq hW hi.2 hq']
    rw [← norm_iteratedFDeriv_fderiv, (hev.iteratedFDeriv ℝ n).eq_of_nhds]
    exact hi.1 q hq

end JointOn

/-! ## The joint bound on a fixed set -/

section MainOn

open RicciFlow.Analysis.Heat.ParabolicInterior RicciFlow.Analysis.Heat.ChartCurvature
open DifferentialGeometry.Analysis

/-- **Time derivatives from the coordinate flow equation, on a fixed set `Z`.** Let `G i` be
smooth on an open `W`, pointwise positive definite there, with `∂_σ G i = R(j²_z G i)` on `W`
for `R` smooth on an open `S` containing the positive definite `2`-jets. If the `G i` are
uniformly elliptic on `Z ⊆ W` and every spatial derivative is eventually bounded on `Z`, then
every joint derivative is eventually bounded on `Z`. Source: Hamilton, Amer. J. Math. 117
(1995), proof of Lemma 2.4. -/
theorem coordinateFlowJointBoundOn (d : ℕ)
    (R : MetricJet2 d → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
    (S : Set (MetricJet2 d)) (hS : IsOpen S) (hR : ContDiffOn ℝ ∞ R S)
    (hpos : ∀ p : MetricJet2 d, (∀ v, v ≠ 0 → 0 < p.1 v v) → p ∈ S)
    (G : ℕ → ℝ × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
    (W Z : Set (ℝ × EuclideanSpace ℝ (Fin d))) (hW : IsOpen W) (hZ : Z ⊆ W)
    (hsm : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (G i) W)
    (hder : ∀ᶠ i in atTop, ∀ q ∈ W, HasDerivAt (fun τ => G i (τ, q.2))
      (R (jet2 (fun z => G i (q.1, z)) q.2)) q.1)
    (hposW : ∀ᶠ i in atTop, ∀ q ∈ W, ∀ v, v ≠ 0 → 0 < G i q v v)
    (hell : ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop, ∀ q ∈ Z, ∀ v, lam * ‖v‖ ^ 2 ≤ G i q v v)
    (hsp : SpatialBoundOn Z G) (n : ℕ) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ q ∈ Z, ‖iteratedFDeriv ℝ n (G i) q‖ ≤ C := by
  obtain ⟨lam, hlam, hlow⟩ := hell
  have hbase : SpatialBaseOn W Z G := ⟨hsm, hsp⟩
  let J : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → MetricJet2 d :=
    pairF G (pairF (dSpace G) (dSpace (dSpace G)))
  have hposJ : ∀ p : MetricJet2 d, (∀ v, lam * ‖v‖ ^ 2 ≤ p.1 v v) → p ∈ S := fun p hp =>
    hpos p fun v hv => lt_of_lt_of_le (mul_pos hlam (pow_pos (norm_pos_iff.2 hv) 2)) (hp v)
  have hgood : ∀ j, TimeGoodOn W Z j G := by
    intro j
    induction j with
    | zero => exact hbase
    | succ j ih =>
      refine ⟨hbase, ?_⟩
      have hJg : TimeGoodOn W Z j J := goodOn_pair hW hZ ih
        (goodOn_pair hW hZ (goodOn_dSpace hW hZ ih)
          (goodOn_dSpace hW hZ (goodOn_dSpace hW hZ ih)))
      have hmaps : ∀ᶠ i in atTop, MapsTo (J i) W S :=
        hposW.mono fun i hi q hq => hpos _ fun v hv => hi q hq v hv
      have hrange : EvCompactRangeOn Z S J := by
        obtain ⟨C, hC⟩ := (goodOn_base hJg).2 0
        have hcl : IsClosed {p : MetricJet2 d | ∀ v, lam * ‖v‖ ^ 2 ≤ p.1 v v} := by
          simp only [Set.ofPred_forall]
          exact isClosed_iInter fun v => isClosed_le continuous_const
            ((continuous_fst.clm_apply continuous_const).clm_apply continuous_const)
        refine ⟨Metric.closedBall 0 C ∩ {p | ∀ v, lam * ‖v‖ ^ 2 ≤ p.1 v v},
          (isCompact_closedBall 0 C).inter_right hcl, fun p hp => hposJ p hp.2,
          (hC.and hlow).mono fun i hi q hq => ⟨?_, fun v => hi.2 q hq v⟩⟩
        have h0 := hi.1 q hq
        rw [norm_iteratedFDeriv_zero] at h0
        exact mem_closedBall_zero_iff.2 h0
      have hRJ := goodOn_comp hW hZ j R S hS hR J hJg hmaps hrange
      exact goodOn_congr hW hZ hRJ (hder.mono fun i hi q hq => (hi q hq).deriv.symm)
  exact jointOn_bound hW hZ n G hgood

end MainOn

end RicciFlow.Analysis.Heat.HamiltonChart

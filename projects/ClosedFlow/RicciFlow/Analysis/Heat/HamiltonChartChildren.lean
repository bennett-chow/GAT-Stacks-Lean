/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ChartCurvatureFormulas

/-! # The two children of Hamilton's coordinate lemma

## Main results

* `coordinateFlowJointBound`: `CoordinateFlowJointBoundStatement`, proved. If `∂_σ G = R(j²_z G)`
  with `R` smooth on an open set containing the positive definite jets, the families are
  uniformly elliptic and every spatial derivative is eventually bounded on compacta, then so is
  every joint derivative. The proof runs through the classes `TimeGood W j`: all spatial
  derivatives of `∂_σ^l F` (`l ≤ j`) are eventually bounded on compacta. These are closed under
  spatial differentiation (`good_dSpace`, by `∂_σ ∂_z = ∂_z ∂_σ`), pairing (`good_pair`) and
  composition with a function smooth on an open set containing the values
  (`good_comp`, Faà di Bruno `norm_iteratedFDerivWithin_comp_le` and the chain rule
  `∂_σ (Ψ ∘ F) = DΨ(F) ∂_σ F`). For `G`, `∂_σ G = R ∘ j²_z G` gives `TimeGood W j G` for
  all `j` by induction, and `joint_bound` converts this into bounds of the joint derivatives
  (`D F = (∂_σ F, ∂_z F)` reassembled by a fixed linear map).
* `hamiltonChartSpatial_of_growth`: `HamiltonChartSpatialStatement E` over the pointwise
  coordinate Ricci child `ChartRicciDerivativeGrowthStatement E`
  (`‖∂^k Rc‖ ≤ C (1 + ‖∂^k g‖)` from ellipticity, lower order bounds and `|∇^{≤ k} Rm|`).
  Proved here: the `σ = 0` bounds from the `C^k` convergence, `∂_σ ∂_z^k = ∂_z^k ∂_σ`, the
  coordinate flow equation, and Grönwall in both time directions, by strong induction on `k`.
* `hamiltonChartMetricTensor_of_growth`: `HamiltonChartMetricTensorStatement E` over that
  child only.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology Manifold

namespace RicciFlow.Analysis.Heat.HamiltonChart

/-! ## Spatial and time derivatives of families on `ℝ × E` -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem natCast_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

section Defs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def dTime (F : ℕ → ℝ × E → X) : ℕ → ℝ × E → X :=
  fun i q => deriv (fun τ => F i (τ, q.2)) q.1

def dSpace (F : ℕ → ℝ × E → X) : ℕ → ℝ × E → (E →L[ℝ] X) :=
  fun i q => fderiv ℝ (fun z => F i (q.1, z)) q.2

def SpatialBound (W : Set (ℝ × E)) (F : ℕ → ℝ × E → X) : Prop :=
  ∀ Q, IsCompact Q → Q ⊆ W → ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ q ∈ Q,
    ‖iteratedFDeriv ℝ k (fun z => F i (q.1, z)) q.2‖ ≤ C

def SpatialBase (W : Set (ℝ × E)) (F : ℕ → ℝ × E → X) : Prop :=
  (∀ᶠ i in atTop, ContDiffOn ℝ ∞ (F i) W) ∧ SpatialBound W F

def TimeGood (W : Set (ℝ × E)) : ℕ → (ℕ → ℝ × E → X) → Prop
  | 0, F => SpatialBase W F
  | j + 1, F => SpatialBase W F ∧ TimeGood W j (dTime F)

end Defs

section Slices

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem hasDerivAt_time {f : ℝ × E → Y} {q : ℝ × E} (hf : DifferentiableAt ℝ f q) :
    HasDerivAt (fun τ => f (τ, q.2)) (fderiv ℝ f q (1, 0)) q.1 := by
  have h : HasDerivAt (fun τ : ℝ => (τ, q.2)) ((1 : ℝ), (0 : E)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact hf.hasFDerivAt.comp_hasDerivAt q.1 h

theorem hasFDerivAt_space {f : ℝ × E → Y} {q : ℝ × E} (hf : DifferentiableAt ℝ f q) :
    HasFDerivAt (fun z => f (q.1, z)) ((fderiv ℝ f q).comp (ContinuousLinearMap.inr ℝ ℝ E))
      q.2 :=
  hf.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)

omit [NormedSpace ℝ E] in
theorem space_mem_nhds {W : Set (ℝ × E)} (hW : IsOpen W) {q : ℝ × E} (hq : q ∈ W) :
    {z | (q.1, z) ∈ W} ∈ 𝓝 q.2 :=
  (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hW.mem_nhds hq)

omit [NormedSpace ℝ E] in
theorem time_mem_nhds {W : Set (ℝ × E)} (hW : IsOpen W) {q : ℝ × E} (hq : q ∈ W) :
    {τ | (τ, q.2) ∈ W} ∈ 𝓝 q.1 :=
  (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hW.mem_nhds hq)

theorem contDiffAt_space {f : ℝ × E → Y} {q : ℝ × E} (hf : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (fun z => f (q.1, z)) q.2 :=
  hf.comp q.2 (contDiffAt_const.prodMk contDiffAt_id)

theorem symm_mixed {f : ℝ × E → Y} {q : ℝ × E} (hf : ContDiffAt ℝ ∞ f q) (v : E) :
    fderiv ℝ (fderiv ℝ f) q (1, 0) (0, v) = fderiv ℝ (fderiv ℝ f) q (0, v) (1, 0) :=
  (hf.isSymmSndFDerivAt (by simp)) _ _

end Slices

section Closure

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {W : Set (ℝ × E)}

theorem dTime_eq (hW : IsOpen W) {f : ℝ × E → X} (hf : ContDiffOn ℝ ∞ f W) {q : ℝ × E}
    (hq : q ∈ W) : deriv (fun τ => f (τ, q.2)) q.1 = fderiv ℝ f q (1, 0) :=
  (hasDerivAt_time ((hf.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp))).deriv

theorem dSpace_eq (hW : IsOpen W) {f : ℝ × E → X} (hf : ContDiffOn ℝ ∞ f W) {q : ℝ × E}
    (hq : q ∈ W) : fderiv ℝ (fun z => f (q.1, z)) q.2 =
      (fderiv ℝ f q).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
  (hasFDerivAt_space ((hf.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp))).fderiv

theorem contDiffOn_dTime (hW : IsOpen W) {f : ℝ × E → X} (hf : ContDiffOn ℝ ∞ f W) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => deriv (fun τ => f (τ, q.2)) q.1) W :=
  ((hf.fderiv_of_isOpen hW (m := ∞) (by exact_mod_cast le_top)).clm_apply
    contDiffOn_const).congr fun q hq => dTime_eq hW hf hq

theorem contDiffOn_dSpace (hW : IsOpen W) {f : ℝ × E → X} (hf : ContDiffOn ℝ ∞ f W) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => fderiv ℝ (fun z => f (q.1, z)) q.2) W :=
  ((hf.fderiv_of_isOpen hW (m := ∞) (by exact_mod_cast le_top)).clm_comp
    contDiffOn_const).congr fun q hq => dSpace_eq hW hf hq

theorem good_base : ∀ {j : ℕ} {F : ℕ → ℝ × E → X}, TimeGood W j F → SpatialBase W F
  | 0, _, h => h
  | _ + 1, _, h => h.1

theorem good_of_succ : ∀ {j : ℕ} {F : ℕ → ℝ × E → X}, TimeGood W (j + 1) F → TimeGood W j F
  | 0, _, h => h.1
  | _ + 1, _, h => ⟨h.1, good_of_succ h.2⟩

theorem good_congr (hW : IsOpen W) : ∀ {j : ℕ} {F F' : ℕ → ℝ × E → X}, TimeGood W j F →
    (∀ᶠ i in atTop, EqOn (F i) (F' i) W) → TimeGood W j F' := by
  have hbase : ∀ {F F' : ℕ → ℝ × E → X}, SpatialBase W F →
      (∀ᶠ i in atTop, EqOn (F i) (F' i) W) → SpatialBase W F' := by
    intro F F' h he
    refine ⟨(h.1.and he).mono fun i hi => hi.1.congr fun q hq => (hi.2 hq).symm, ?_⟩
    intro Q hQ hQW k
    obtain ⟨C, hC⟩ := h.2 Q hQ hQW k
    refine ⟨C, (hC.and he).mono fun i hi q hq => ?_⟩
    have hev : (fun z => F i (q.1, z)) =ᶠ[𝓝 q.2] fun z => F' i (q.1, z) :=
      Filter.eventually_of_mem (space_mem_nhds hW (hQW hq)) fun z hz => hi.2 hz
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

theorem dTime_dSpace (hW : IsOpen W) {f : ℝ × E → X} (hf : ContDiffOn ℝ ∞ f W) {q : ℝ × E}
    (hq : q ∈ W) :
    deriv (fun τ => fderiv ℝ (fun z => f (τ, z)) q.2) q.1 =
      fderiv ℝ (fun z => deriv (fun τ => f (τ, z)) q.1) q.2 := by
  have hfq : ContDiffAt ℝ ∞ f q := hf.contDiffAt (hW.mem_nhds hq)
  have hT : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hfq.fderiv_right (m := 1) (natCast_le_infty (1 + 1))).differentiableAt (by simp)
  have h1 : (fun τ => fderiv ℝ (fun z => f (τ, z)) q.2) =ᶠ[𝓝 q.1]
      fun τ => (fderiv ℝ f (τ, q.2)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    Filter.eventually_of_mem (time_mem_nhds hW hq) fun τ hτ => dSpace_eq hW hf (q := (τ, q.2)) hτ
  have h2 : (fun z => deriv (fun τ => f (τ, z)) q.1) =ᶠ[𝓝 q.2]
      fun z => fderiv ℝ f (q.1, z) (1, 0) :=
    Filter.eventually_of_mem (space_mem_nhds hW hq) fun z hz => dTime_eq hW hf (q := (q.1, z)) hz
  have hL : HasDerivAt (fun τ => (fderiv ℝ f (τ, q.2)).comp (ContinuousLinearMap.inr ℝ ℝ E))
      ((fderiv ℝ (fderiv ℝ f) q (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E)) q.1 := by
    have := (hasDerivAt_time hT).clm_comp
      (hasDerivAt_const q.1 (ContinuousLinearMap.inr ℝ ℝ E))
    simpa using this
  have hR : HasFDerivAt (fun z => fderiv ℝ f (q.1, z) (1, 0))
      (((fderiv ℝ (fderiv ℝ f) q).comp (ContinuousLinearMap.inr ℝ ℝ E)).flip (1, 0)) q.2 := by
    have := (hasFDerivAt_space hT).clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) q.2)
    simpa using this
  rw [h1.deriv_eq, h2.fderiv_eq, hL.deriv, hR.fderiv]
  ext v : 1
  simpa using symm_mixed hfq v

theorem base_dSpace (hW : IsOpen W) {F : ℕ → ℝ × E → X} (h : SpatialBase W F) :
    SpatialBase W (dSpace F) := by
  refine ⟨h.1.mono fun i hi => contDiffOn_dSpace hW hi, fun Q hQ hQW k => ?_⟩
  obtain ⟨C, hC⟩ := h.2 Q hQ hQW (k + 1)
  refine ⟨C, hC.mono fun i hi q hq => ?_⟩
  have : (fun z => dSpace F i (q.1, z)) = fderiv ℝ (fun z => F i (q.1, z)) := rfl
  rw [this, norm_iteratedFDeriv_fderiv]
  exact hi q hq

theorem good_dSpace (hW : IsOpen W) : ∀ {j : ℕ} {F : ℕ → ℝ × E → X}, TimeGood W j F →
    TimeGood W j (dSpace F)
  | 0, _, h => base_dSpace hW h
  | j + 1, _, h => ⟨base_dSpace hW h.1, good_congr hW (good_dSpace hW (j := j) h.2)
      (h.1.1.mono fun _ hi _ hq => (dTime_dSpace hW hi hq).symm)⟩

/-- The pair of two families. -/
def pairF (F : ℕ → ℝ × E → X) (H : ℕ → ℝ × E → Y) : ℕ → ℝ × E → X × Y :=
  fun i q => (F i q, H i q)

theorem base_pair (hW : IsOpen W) {F : ℕ → ℝ × E → X} {H : ℕ → ℝ × E → Y} (hF : SpatialBase W F)
    (hH : SpatialBase W H) : SpatialBase W (pairF F H) := by
  refine ⟨(hF.1.and hH.1).mono fun i hi => hi.1.prodMk hi.2, fun Q hQ hQW k => ?_⟩
  obtain ⟨C1, h1⟩ := hF.2 Q hQ hQW k
  obtain ⟨C2, h2⟩ := hH.2 Q hQ hQW k
  refine ⟨max C1 C2, ((h1.and h2).and (hF.1.and hH.1)).mono fun i hi q hq => ?_⟩
  have hq' := hW.mem_nhds (hQW hq)
  change ‖iteratedFDeriv ℝ k (fun z => (F i (q.1, z), H i (q.1, z))) q.2‖ ≤ _
  rw [iteratedFDeriv_prodMk (contDiffAt_space (hi.2.1.contDiffAt hq'))
    (contDiffAt_space (hi.2.2.contDiffAt hq')) (natCast_le_infty k),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hi.1.1 q hq) (hi.1.2 q hq)

theorem diffAt_time (hW : IsOpen W) {f : ℝ × E → X} (hf : ContDiffOn ℝ ∞ f W) {q : ℝ × E}
    (hq : q ∈ W) : DifferentiableAt ℝ (fun τ => f (τ, q.2)) q.1 :=
  (hasDerivAt_time ((hf.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp))).differentiableAt

theorem good_pair (hW : IsOpen W) : ∀ {j : ℕ} {F : ℕ → ℝ × E → X} {H : ℕ → ℝ × E → Y},
    TimeGood W j F → TimeGood W j H → TimeGood W j (pairF F H)
  | 0, _, _, hF, hH => base_pair hW hF hH
  | j + 1, _, _, hF, hH => by
    refine ⟨base_pair hW hF.1 hH.1, good_congr hW (good_pair hW (j := j) hF.2 hH.2)
      ((hF.1.1.and hH.1.1).mono fun i hi q hq => ?_)⟩
    exact (((diffAt_time hW hi.1 hq).hasDerivAt.prodMk
      (diffAt_time hW hi.2 hq).hasDerivAt).deriv).symm

/-- Eventual values in a compact subset of `S` over each compact subset of `W`. -/
def EvCompactRange (W : Set (ℝ × E)) (S : Set X) (F : ℕ → ℝ × E → X) : Prop :=
  ∀ Q, IsCompact Q → Q ⊆ W → ∃ K, IsCompact K ∧ K ⊆ S ∧ ∀ᶠ i in atTop, ∀ q ∈ Q, F i q ∈ K

theorem compactRange_univ [FiniteDimensional ℝ X] {F : ℕ → ℝ × E → X} (h : SpatialBase W F) :
    EvCompactRange W univ F := by
  intro Q hQ hQW
  obtain ⟨C, hC⟩ := h.2 Q hQ hQW 0
  refine ⟨Metric.closedBall 0 C, isCompact_closedBall 0 C, subset_univ _,
    hC.mono fun i hi q hq => ?_⟩
  have := hi q hq
  rw [norm_iteratedFDeriv_zero] at this
  simpa using this

theorem base_comp (hW : IsOpen W) {Ψ : X → Y} {S : Set X} (hS : IsOpen S)
    (hΨ : ContDiffOn ℝ ∞ Ψ S) {F : ℕ → ℝ × E → X} (h : SpatialBase W F)
    (hmaps : ∀ᶠ i in atTop, MapsTo (F i) W S) (hr : EvCompactRange W S F) :
    SpatialBase W (fun i q => Ψ (F i q)) := by
  refine ⟨(h.1.and hmaps).mono fun i hi => hΨ.comp hi.1 hi.2, fun Q hQ hQW k => ?_⟩
  obtain ⟨K, hK, hKS, hFK⟩ := hr Q hQ hQW
  have hcΨ : ∀ m : ℕ, ∃ C, ∀ y ∈ K, ‖iteratedFDerivWithin ℝ m Ψ S y‖ ≤ C := fun m =>
    hK.exists_bound_of_continuousOn
      ((hΨ.continuousOn_iteratedFDerivWithin (natCast_le_infty m) hS.uniqueDiffOn).mono hKS)
  choose cΨ hcΨ using hcΨ
  have hcF : ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ q ∈ Q,
      ‖iteratedFDeriv ℝ m (fun z => F i (q.1, z)) q.2‖ ≤ C := fun m => h.2 Q hQ hQW m
  choose cF hcF using hcF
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
  have hall : ∀ᶠ i in atTop, ∀ m ∈ Finset.range (k + 1), ∀ q ∈ Q,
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
  have hx : q.2 ∈ {z : E | (q.1, z) ∈ W} ∩ f ⁻¹' S := ⟨hQW hq, hmp (hQW hq)⟩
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

end Closure

section Comp

variable {W : Set (ℝ × E)}

theorem good_comp (hW : IsOpen W) : ∀ (j : ℕ) {X Y : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (Ψ : X → Y) (S : Set X), IsOpen S → ContDiffOn ℝ ∞ Ψ S →
    ∀ F : ℕ → ℝ × E → X, TimeGood W j F → (∀ᶠ i in atTop, MapsTo (F i) W S) →
    EvCompactRange W S F → TimeGood W j (fun i q => Ψ (F i q)) := by
  intro j
  induction j with
  | zero => exact fun Ψ S hS hΨ F hF hm hr => base_comp hW hS hΨ hF hm hr
  | succ j ih =>
    intro X Y _ _ _ _ _ _ Ψ S hS hΨ F hF hm hr
    refine ⟨base_comp hW hS hΨ hF.1 hm hr, ?_⟩
    have hA : TimeGood W j (fun i q => fderiv ℝ Ψ (F i q)) :=
      ih (fderiv ℝ Ψ) S hS (hΨ.fderiv_of_isOpen hS (m := ∞) (by exact_mod_cast le_top)) F
        (good_of_succ hF) hm hr
    have hP := good_pair hW hA hF.2
    have hEv := ih (Y := Y) (fun p : (X →L[ℝ] Y) × X => p.1 p.2) univ isOpen_univ
      (contDiff_fst.clm_apply contDiff_snd).contDiffOn _ hP
      (Eventually.of_forall fun _ => mapsTo_univ _ _) (compactRange_univ (good_base hP))
    refine good_congr hW hEv ((hF.1.1.and hm).mono fun i hi q hq => ?_)
    have hΨd : DifferentiableAt ℝ Ψ (F i q) :=
      (hΨ.contDiffAt (hS.mem_nhds (hi.2 hq))).differentiableAt (by simp)
    exact ((hΨd.hasFDerivAt.comp_hasDerivAt q.1 (diffAt_time hW hi.1 hq).hasDerivAt).deriv).symm

end Comp

section Joint

variable [FiniteDimensional ℝ E] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {W : Set (ℝ × E)}

/-- Reassembly of a derivative on `ℝ × E` from its time and space parts. -/
def jointLin (p : X × (E →L[ℝ] X)) : ℝ × E →L[ℝ] X :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight p.1 + p.2.comp (ContinuousLinearMap.snd ℝ ℝ E)

omit [FiniteDimensional ℝ E] in
theorem contDiff_jointLin : ContDiff ℝ ∞ (jointLin (E := E) (X := X)) := by
  have h : ContDiff ℝ ∞ (fun p : X × (E →L[ℝ] X) =>
      (ContinuousLinearMap.smulRightL ℝ (ℝ × E) X (ContinuousLinearMap.fst ℝ ℝ E)) p.1 +
        p.2.comp (ContinuousLinearMap.snd ℝ ℝ E)) :=
    (((ContinuousLinearMap.smulRightL ℝ (ℝ × E) X)
      (ContinuousLinearMap.fst ℝ ℝ E)).contDiff.comp contDiff_fst).add
      (contDiff_snd.clm_comp contDiff_const)
  convert h using 1
  funext p
  ext x <;> simp [jointLin]

omit [FiniteDimensional ℝ E] in
theorem jointLin_eq (T : ℝ × E →L[ℝ] X) :
    T = jointLin (T (1, 0), T.comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
  ext x
  · simp only [jointLin, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_smul,
      ContinuousLinearMap.inr_apply]
    rw [Prod.mk_zero_zero, map_zero, add_zero]
  · simp [jointLin]

theorem joint_bound (hW : IsOpen W) : ∀ (n : ℕ) {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] (F : ℕ → ℝ × E → X), (∀ j, TimeGood W j F) →
    ∀ Q, IsCompact Q → Q ⊆ W → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ q ∈ Q,
      ‖iteratedFDeriv ℝ n (F i) q‖ ≤ C := by
  intro n
  induction n with
  | zero =>
    intro X _ _ _ F hF Q hQ hQW
    obtain ⟨C, hC⟩ := (good_base (hF 0)).2 Q hQ hQW 0
    refine ⟨C, hC.mono fun i hi q hq => ?_⟩
    have := hi q hq
    rw [norm_iteratedFDeriv_zero] at this ⊢
    exact this
  | succ n ih =>
    intro X _ _ _ F hF Q hQ hQW
    have hH : ∀ j, TimeGood W j (fun i q => jointLin (pairF (dTime F) (dSpace F) i q)) := fun j =>
      good_comp hW j (jointLin (E := E) (X := X)) univ isOpen_univ
        (contDiff_jointLin (E := E) (X := X)).contDiffOn _
        (good_pair hW (hF (j + 1)).2 (good_dSpace hW (hF j)))
        (Eventually.of_forall fun _ => mapsTo_univ _ _)
        (compactRange_univ (good_base (good_pair hW (hF 1).2 (good_dSpace hW (hF 0)))))
    obtain ⟨C, hC⟩ := ih (X := ℝ × E →L[ℝ] X) _ hH Q hQ hQW
    refine ⟨C, (hC.and (good_base (hF 0)).1).mono fun i hi q hq => ?_⟩
    have hev : fderiv ℝ (F i) =ᶠ[𝓝 q] fun q' => jointLin (pairF (dTime F) (dSpace F) i q') :=
      Filter.eventually_of_mem (hW.mem_nhds (hQW hq)) fun q' hq' => by
        rw [jointLin_eq (fderiv ℝ (F i) q')]
        simp only [pairF, dTime, dSpace]
        rw [dTime_eq hW hi.2 hq', dSpace_eq hW hi.2 hq']
    rw [← norm_iteratedFDeriv_fderiv, (hev.iteratedFDeriv ℝ n).eq_of_nhds]
    exact hi.1 q hq

end Joint

/-! ## `CoordinateFlowJointBoundStatement` -/

section Main

open RicciFlow.Analysis.Heat.ParabolicInterior RicciFlow.Analysis.Heat.ChartCurvature
open DifferentialGeometry.Analysis

/-- Finite dimensionality of `3`-linear forms on `ℝ^d`, recorded once. -/
scoped instance instFD3 (d : ℕ) : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := inferInstance

/-- Finite dimensionality of `4`-linear forms on `ℝ^d`, recorded once. -/
scoped instance instFD4 (d : ℕ) : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := inferInstance

/-- Finite dimensionality of `MetricJet2 d`, recorded once. -/
scoped instance instFDMetricJet2 (d : ℕ) : FiniteDimensional ℝ (MetricJet2 d) :=
  inferInstance

/-- Properness of `MetricJet2 d`, recorded once. -/
scoped instance instProperMetricJet2 (d : ℕ) : ProperSpace (MetricJet2 d) :=
  FiniteDimensional.proper_real _

/-- **Time derivatives from the coordinate flow equation** (`CoordinateFlowJointBoundStatement`).
The jets `j²_z G` take values, over each compact subset of `W`, in a compact set of positive
definite jets, inside the domain of `R`; so `∂_σ G = R ∘ j²_z G` propagates the spatial bounds
to every `∂_σ^j G` (`good_comp`), and `joint_bound` gives the joint derivative bounds. -/
theorem coordinateFlowJointBound : CoordinateFlowJointBoundStatement := by
  intro d R S hS hR hpos G W hW hsm hder hell hsp
  obtain ⟨lam, hlam, hlow⟩ := hell
  have hbase : SpatialBase W G := ⟨hsm, hsp⟩
  let J : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → MetricJet2 d :=
    pairF G (pairF (dSpace G) (dSpace (dSpace G)))
  have hposJ : ∀ p : MetricJet2 d, (∀ v, lam * ‖v‖ ^ 2 ≤ p.1 v v) → p ∈ S := fun p hp =>
    hpos p fun v hv => lt_of_lt_of_le (mul_pos hlam (pow_pos (norm_pos_iff.2 hv) 2)) (hp v)
  have hgood : ∀ j, TimeGood W j G := by
    intro j
    induction j with
    | zero => exact hbase
    | succ j ih =>
      refine ⟨hbase, ?_⟩
      have hJg : TimeGood W j J := good_pair hW ih
        (good_pair hW (good_dSpace hW ih) (good_dSpace hW (good_dSpace hW ih)))
      have hmaps : ∀ᶠ i in atTop, MapsTo (J i) W S :=
        hlow.mono fun i hi q hq => hposJ _ fun v => hi q hq v
      have hrange : EvCompactRange W S J := by
        intro Q hQ hQW
        obtain ⟨C, hC⟩ := (good_base hJg).2 Q hQ hQW 0
        have hcl : IsClosed {p : MetricJet2 d | ∀ v, lam * ‖v‖ ^ 2 ≤ p.1 v v} := by
          simp only [Set.ofPred_forall]
          exact isClosed_iInter fun v => isClosed_le continuous_const
            ((continuous_fst.clm_apply continuous_const).clm_apply continuous_const)
        refine ⟨Metric.closedBall 0 C ∩ {p | ∀ v, lam * ‖v‖ ^ 2 ≤ p.1 v v},
          (isCompact_closedBall 0 C).inter_right hcl, fun p hp => hposJ p hp.2,
          (hC.and hlow).mono fun i hi q hq => ⟨?_, fun v => hi.2 q (hQW hq) v⟩⟩
        have h0 := hi.1 q hq
        rw [norm_iteratedFDeriv_zero] at h0
        exact mem_closedBall_zero_iff.2 h0
      have hRJ := good_comp hW j R S hS hR J hJg hmaps hrange
      exact good_congr hW hRJ (hder.mono fun i hi q hq => (hi q hq).deriv.symm)
  exact ⟨hsm, fun Q hQ hQW m => joint_bound hW m G hgood Q hQ hQW⟩

end Main

/-! ## Calculus for Hamilton's spatial estimate -/

section Calc2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear isometric equivalence applied to a differentiable curve. -/
theorem hasDerivAt_linearIsometryEquiv {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (I : A ≃ₗᵢ[ℝ] B) {f : ℝ → A} {f' : A} {x : ℝ}
    (h : HasDerivAt f f' x) : HasDerivAt (fun τ => I (f τ)) (I f') x :=
  I.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h

/-- **`∂_σ ∂_z^k = ∂_z^k ∂_σ`** for a family smooth on an open subset of `ℝ × E`. -/
theorem hasDerivAt_iteratedFDeriv_time {W : Set (ℝ × E)} (hW : IsOpen W) : ∀ (k : ℕ)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : ℝ × E → X},
    ContDiffOn ℝ ∞ F W → ∀ {q : ℝ × E}, q ∈ W →
    HasDerivAt (fun τ => iteratedFDeriv ℝ k (fun z => F (τ, z)) q.2)
      (iteratedFDeriv ℝ k (fun z => deriv (fun τ => F (τ, z)) q.1) q.2) q.1 := by
  intro k
  induction k with
  | zero =>
    intro X _ _ F hF q hq
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E X).symm.toContinuousLinearEquiv.hasFDerivAt
      |>.comp_hasDerivAt q.1 (diffAt_time hW hF hq).hasDerivAt
  | succ k ih =>
    intro X _ _ F hF q hq
    have h : HasDerivAt
        (fun τ => iteratedFDeriv ℝ k (fun y => fderiv ℝ (fun z => F (τ, z)) y) q.2)
        (iteratedFDeriv ℝ k (fun y => deriv (fun τ => fderiv ℝ (fun z => F (τ, z)) y) q.1)
          q.2) q.1 :=
      ih (X := E →L[ℝ] X) (contDiffOn_dSpace hW hF) hq
    have hev : (fun y => deriv (fun τ => fderiv ℝ (fun z => F (τ, z)) y) q.1) =ᶠ[𝓝 q.2]
        fun y => fderiv ℝ (fun z => deriv (fun τ => F (τ, z)) q.1) y :=
      Filter.eventually_of_mem (space_mem_nhds hW hq) fun y hy =>
        dTime_dSpace hW hF (q := (q.1, y)) hy
    have h2 := hasDerivAt_linearIsometryEquiv (continuousMultilinearCurryRightEquiv' ℝ k E X).symm h
    have hfun : (fun τ => iteratedFDeriv ℝ (k + 1) (fun z => F (τ, z)) q.2) = fun τ =>
        (continuousMultilinearCurryRightEquiv' ℝ k E X).symm
          (iteratedFDeriv ℝ k (fun y => fderiv ℝ (fun z => F (τ, z)) y) q.2) :=
      funext fun τ => by rw [iteratedFDeriv_succ_eq_comp_right]; rfl
    rw [hfun, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      ← (hev.iteratedFDeriv ℝ k).eq_of_nhds]
    exact h2

end Calc2

section Gronwall

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Grönwall forward in time for `‖f'‖ ≤ K (1 + ‖f‖)`. -/
theorem norm_le_of_deriv_linear_fwd {f f' : ℝ → Y} {T K δ : ℝ} (hK : 0 ≤ K)
    (hf : ∀ τ ∈ Icc 0 T, HasDerivAt f (f' τ) τ)
    (hb : ∀ τ ∈ Icc 0 T, ‖f' τ‖ ≤ K * (1 + ‖f τ‖)) (h0 : ‖f 0‖ ≤ δ) :
    ∀ τ ∈ Icc 0 T, ‖f τ‖ ≤ (δ + 1) * Real.exp ((K + 1) * T) := by
  have hK1 : K + 1 ≠ 0 := by positivity
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h0
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := δ)
    (K := K + 1) (ε := K + 1) (a := 0) (b := T)
    (fun τ hτ => (hf τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (hf τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt) h0
    (fun τ hτ => by
      have := hb τ (Ico_subset_Icc_self hτ)
      nlinarith [norm_nonneg (f τ)])
  intro τ hτ
  have h1 := hg τ hτ
  rw [gronwallBound_of_K_ne_0 hK1] at h1
  simp only [sub_zero, div_self hK1, one_mul] at h1
  have he : Real.exp ((K + 1) * τ) ≤ Real.exp ((K + 1) * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hτ.2 (by positivity))
  have h2 := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ δ + 1)
  nlinarith

/-- Grönwall from `τ = 0` in both time directions for `‖f'‖ ≤ K (1 + ‖f‖)`. -/
theorem norm_le_of_deriv_linear {f f' : ℝ → Y} {T K δ : ℝ} (hK : 0 ≤ K)
    (hf : ∀ τ ∈ Icc (-T) T, HasDerivAt f (f' τ) τ)
    (hb : ∀ τ ∈ Icc (-T) T, ‖f' τ‖ ≤ K * (1 + ‖f τ‖)) (h0 : ‖f 0‖ ≤ δ) :
    ∀ τ ∈ Icc (-T) T, ‖f τ‖ ≤ (δ + 1) * Real.exp ((K + 1) * T) := by
  intro τ hτ
  rcases le_total 0 τ with h | h
  · exact norm_le_of_deriv_linear_fwd hK (fun τ hτ => hf τ ⟨by linarith [hτ.1, hτ.2], hτ.2⟩)
      (fun τ hτ => hb τ ⟨by linarith [hτ.1, hτ.2], hτ.2⟩) h0 τ ⟨h, hτ.2⟩
  · have hm : ∀ σ ∈ Icc 0 T, -σ ∈ Icc (-T) T := fun σ hσ =>
      ⟨by linarith [hσ.2], by linarith [hσ.1, hσ.2]⟩
    have key := norm_le_of_deriv_linear_fwd (f := fun σ => f (-σ))
      (f' := fun σ => (-1 : ℝ) • f' (-σ)) hK
      (fun σ hσ => (hf (-σ) (hm σ hσ)).scomp σ (hasDerivAt_neg σ))
      (fun σ hσ => by
        rw [norm_smul, norm_neg, norm_one, one_mul]
        exact hb (-σ) (hm σ hσ)) (by simpa using h0) (-τ) ⟨by linarith, by linarith [hτ.1]⟩
    simpa using key

end Gronwall

section Slices2

open RicciFlow.Bamler.Structure

/-- Derivatives of a slice `y ↦ h (y, c)` are bounded by the derivatives of `h`. -/
theorem norm_iteratedFDeriv_slice_le {A P Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {h : A × P → Z} {S : Set (A × P)} (hS : IsOpen S) (hh : ContDiffOn ℝ ∞ h S) {z : A}
    {c : P} (hz : (z, c) ∈ S) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => h (y, c)) z‖ ≤ ‖iteratedFDeriv ℝ k h (z, c)‖ := by
  have hS' : IsOpen ((fun p => p + ((0 : A), c)) ⁻¹' S) :=
    hS.preimage (continuous_id.add continuous_const)
  have hH : ContDiffOn ℝ ∞ (fun p => h (p + ((0 : A), c))) ((fun p => p + ((0 : A), c)) ⁻¹' S) :=
    hh.comp (contDiff_id.add contDiff_const).contDiffOn fun p hp => hp
  have hzc : ContinuousLinearMap.inl ℝ A P z + ((0 : A), c) = (z, c) := by simp
  have hx : ContinuousLinearMap.inl ℝ A P z ∈ (fun p => p + ((0 : A), c)) ⁻¹' S := by
    change ContinuousLinearMap.inl ℝ A P z + ((0 : A), c) ∈ S
    rw [hzc]
    exact hz
  have key := chartMetric_norm_iteratedFDeriv_comp_clm_le hS' hH
    (ContinuousLinearMap.inl ℝ A P) hx k
  have hfun : (fun p => h (p + ((0 : A), c))) ∘ ContinuousLinearMap.inl ℝ A P =
      fun y => h (y, c) := by
    funext y
    simp
  rw [hfun, iteratedFDeriv_comp_add_right, hzc] at key
  have h1 : ‖ContinuousLinearMap.inl ℝ A P‖ ^ k ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ A P)
  exact key.trans (mul_le_of_le_one_right (norm_nonneg _) h1)

/-- Derivatives of a bilinear-form valued map are bounded by those of its values on unit
vectors. -/
theorem norm_iteratedFDeriv_bilin_le {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {H : A → B →L[ℝ] B →L[ℝ] ℝ} {z : A}
    (hH : ContDiffAt ℝ ∞ H z) (k : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ v w : B, ‖v‖ = 1 → ‖w‖ = 1 → ‖iteratedFDeriv ℝ k (fun y => H y v w) z‖ ≤ C) :
    ‖iteratedFDeriv ℝ k H z‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun m => ?_
  have hp : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hP : 0 ≤ C * ∏ i, ‖m i‖ := mul_nonneg hC hp
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hP fun v hv =>
    ContinuousLinearMap.opNorm_le_of_unit_norm hP fun w hw => ?_
  let L : (B →L[ℝ] B →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (B →L[ℝ] ℝ) v)
  have hL := L.iteratedFDeriv_comp_left hH (i := k) (natCast_le_infty k)
  have h1 : iteratedFDeriv ℝ k H z m v w = iteratedFDeriv ℝ k (fun y => H y v w) z m := by
    have : (fun y => H y v w) = L ∘ H := rfl
    rw [this, hL]
    rfl
  rw [h1]
  exact ((iteratedFDeriv ℝ k (fun y => H y v w) z).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right (hb v w hv hw) hp)

/-- Bounds for each index below `k` combine into one bound. -/
theorem exists_eventually_bound_lt {P : ℕ → ℕ → ℝ → Prop}
    (hmono : ∀ j i C C', C ≤ C' → P j i C → P j i C') : ∀ k : ℕ,
    (∀ j < k, ∃ C, ∀ᶠ i in atTop, P j i C) → ∃ C, ∀ᶠ i in atTop, ∀ j < k, P j i C
  | 0, _ => ⟨0, Eventually.of_forall fun _ j hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, h => by
    obtain ⟨C, hC⟩ := exists_eventually_bound_lt hmono k fun j hj =>
      h j (Nat.lt_succ_of_lt hj)
    obtain ⟨C', hC'⟩ := h k (Nat.lt_succ_self k)
    refine ⟨max C C', (hC.and hC').mono fun i hi j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact hmono j i _ _ (le_max_left _ _) (hi.1 j hj)
    · exact hmono j i _ _ (le_max_right _ _) hi.2

end Slices2

/-! ## `HamiltonChartSpatialStatement`, over the coordinate Ricci growth child -/

section Spatial

open _root_.Manifold DifferentialGeometry Bundle DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.ParabolicInterior RicciFlow.Bamler.Structure
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Analysis.Heat.ChartCurvature

universe u uE

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (coordinate derivatives of the Ricci tensor).** For a metric `h` on `M`
(`d = dim M`) and `Φ : ℝ^d → M` smooth on an open `U ∋ z`, let `G = Φ^* h` (Hamilton's `g_{ab}`)
and `Rc(y) = ricciJetFormula (j²_y G)` (the coordinate Ricci tensor, `R_{ab}`). If
`G(z) ≥ λ`, `‖∂^j G(z)‖ ≤ B` for `j < k` and `|∇^j Rm|_h(Φ z) ≤ B` for `j ≤ k`, then
`‖∂^k Rc(z)‖ ≤ C (1 + ‖∂^k G(z)‖)` with `C` depending only on `d, k, λ, B`.

Source: the core of Hamilton, A compactness property for solutions of the Ricci flow, Amer.
J. Math. 117 (1995), proof of Lemma 2.4; Chow et al., The Ricci flow: techniques and
applications I, Ch. 3, Lemma 3.11. True: the statement is pointwise at `z`. Write
`∂_c T = ∇_c T + Γ * T` and iterate: `∂^k Rc` is a sum of terms
`∂^{i₁}Γ * ⋯ * ∂^{i_r}Γ * ∇^l Rc` with `i₁ + ⋯ + i_r + r + l = k`. The term `∂^{k-1}Γ * Rc`
is the only one containing `∂^k G`, linearly with coefficient `G⁻¹ * Rc`; every other
`∂^i Γ` (`i ≤ k - 2`) is a polynomial in `G⁻¹` and `∂^{≤ k-1} G`. `|G⁻¹| ≤ 1/λ`; the
coordinate components of `∇^l Rc` are bounded by `c(d) |∇^l Rm|_h ∏ |∂_a|_h` and
`|∂_a|_h² ≤ ‖G(z)‖`, which is `≤ B` for `k ≥ 1`. For `k = 0`,
`|Rc(v, w)| ≤ c(d) |Rm|_h |v|_h |w|_h ≤ c(d) B ‖G(z)‖ ‖v‖ ‖w‖`. Refutation check: the
bound must be linear (not merely finite) in `∂^k G`, and it is; a bound in terms of
`∂^{≤ k} G` alone is false (`∂^k Rc` contains `∂^{k+2} G`), which is why the curvature
derivatives enter. -/
def ChartRicciDerivativeGrowthStatement : Prop :=
  ∀ (d k : ℕ) (lam B : ℝ), 0 < lam → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [CompactSpace M] (h : SmoothRiemannianMetric 𝓘(ℝ, E) M)
      (Φ : EuclideanSpace ℝ (Fin d) → M) (U : Set (EuclideanSpace ℝ (Fin d)))
      (z : EuclideanSpace ℝ (Fin d)),
      d = Module.finrank ℝ E → IsOpen U → ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Φ U → z ∈ U →
      (∀ v, lam * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients h Φ z v v) →
      (∀ j < k, ‖iteratedFDeriv ℝ j (pullbackMetricCoefficients h Φ) z‖ ≤ B) →
      (∀ j ≤ k, curvDerivNorm j h (Φ z) ≤ B) →
      ‖iteratedFDeriv ℝ k
          (fun y => ricciJetFormula d (jet2 (pullbackMetricCoefficients h Φ) y)) z‖ ≤
        C * (1 + ‖iteratedFDeriv ℝ k (pullbackMetricCoefficients h Φ) z‖)

/-- **Hamilton's spatial estimate** (`HamiltonChartSpatialStatement E`), over the coordinate
Ricci growth child. A compact `Q ⊆ (-ρ², ρ²) × U` lies in a box `[-T, T] × K`. By strong
induction on `k`, `‖∂_z^k g_{ab}‖` is eventually bounded on the box: along `{z} × [-T, T]`,
`∂_σ ∂_z^k g = ∂_z^k ∂_σ g = -2 ∂_z^k Rc` (`hasDerivAt_iteratedFDeriv_time`,
`hasDerivAt_chartMetricTensorFamily`), the child bounds this by `C (1 + ‖∂_z^k g‖)` from the
ellipticity (`chartMetric_eventually_lower`), the lower order bounds and the curvature
derivative bounds, and Grönwall from `σ = 0` (`norm_le_of_deriv_linear`) applies, with the
`σ = 0` bound from the `C^k` convergence to `G∞`. -/
theorem hamiltonChartSpatial_of_growth (hgr : ChartRicciDerivativeGrowthStatement.{u} E) :
    HamiltonChartSpatialStatement.{u} E := by
  intro M _ _ _ _ _ g s ρ d Φ U V Ginf hd hρ hUo hUc hVo hUV hflow hsm hinj hG hGpos hconv
    hcurv hcd Q hQ hQsub k
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  have hW : IsOpen (Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U) := isOpen_Ioo.prod hUo
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  obtain ⟨lam, hlam, hlow⟩ := chartMetric_eventually_lower E M g s ρ d Φ U V Ginf hUc hUV
    hflow hG hGpos (hconv 0) hcurv
  have hwin : ∀ i, ∀ q ∈ Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U,
      Icc (s i - ρ ^ 2) (s i + ρ ^ 2) ∈ 𝓝 (s i + q.1) := fun i q hq =>
    Icc_mem_nhds (by linarith [hq.1.1]) (by linarith [hq.1.2])
  have hsmG : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (chartMetricTensorFamily (g i) (s i) (Φ i))
      (Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U) := by
    filter_upwards [hflow, hsm] with i hfi hsmi q hq
    have hmem : (s i + q.1, Φ i q.2) ∈
        Icc (s i - ρ ^ 2) (s i + ρ ^ 2) ×ˢ (univ : Set (M i)) :=
      ⟨mem_of_mem_nhds (hwin i q hq), mem_univ _⟩
    have hg := (hfi.metric_local_extension.contMDiffOn _ hmem).contMDiffAt
      (prod_mem_nhds (hwin i q hq) univ_mem)
    exact (chartMetricTensorFamily_contDiffAt (g i) (s i) (Φ i) q hg
      (hsmi q.2 (subset_closure hq.2))).contDiffWithinAt
  have hUon : ∀ᶠ i in atTop, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) U :=
    hsm.mono fun i hsmi z hz => (hsmi z (subset_closure hz)).contMDiffWithinAt
  have hderG : ∀ᶠ i in atTop, ∀ q ∈ Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U,
      HasDerivAt (fun τ => chartMetricTensorFamily (g i) (s i) (Φ i) (τ, q.2))
        ((-2 : ℝ) • ricciJetFormula d
          (jet2 (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (q.1, z')) q.2)) q.1 := by
    filter_upwards [hflow, hUon, hlow] with i hfi hUoni hlowi q hq
    have hinjU : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) y) := by
      intro y hy
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 := hlowi y (subset_closure hy) (s i)
        ⟨by linarith [sq_nonneg ρ], by linarith [sq_nonneg ρ]⟩ v
      rw [hv] at h1
      simp only [map_zero] at h1
      by_contra hv0
      exact (not_le.mpr (mul_pos hlam (pow_pos (norm_pos_iff.mpr hv0) 2))) h1
    exact hasDerivAt_chartMetricTensorFamily hfi (s i) hUo hUoni hinjU hdim (hwin i q hq) hq.2
  -- the box `[-T, T] × K`
  obtain ⟨T, hT0, hTρ, K, hK, hKU, hQbox⟩ : ∃ T : ℝ, 0 ≤ T ∧ T < ρ ^ 2 ∧ ∃ K,
      IsCompact K ∧ K ⊆ U ∧ Q ⊆ Icc (-T) T ×ˢ K := by
    rcases Q.eq_empty_or_nonempty with h | hne
    · exact ⟨0, le_rfl, hρ2, ∅, isCompact_empty, empty_subset _, by simp [h]⟩
    obtain ⟨q0, hq0, hmax⟩ := hQ.exists_isMaxOn hne
      (continuous_abs.comp continuous_fst).continuousOn
    refine ⟨|q0.1|, abs_nonneg _, abs_lt.2 (hQsub hq0).1, Prod.snd '' Q,
      hQ.image continuous_snd, ?_, fun q hq => ⟨abs_le.1 (isMaxOn_iff.1 hmax q hq),
        ⟨q, hq, rfl⟩⟩⟩
    rintro _ ⟨q, hq, rfl⟩
    exact (hQsub hq).2
  have hTW : ∀ τ ∈ Icc (-T) T, ∀ z ∈ K, (τ, z) ∈ Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U :=
    fun τ hτ z hz => ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hKU hz⟩
  -- the bound at `σ = 0`
  have hzero : ∀ k : ℕ, ∃ B0 : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (0, z')) z‖ ≤
        B0 := by
    intro k
    have hVo' : IsOpen (V ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)))) := hVo.prod isOpen_univ
    have hKc : IsCompact (closure U ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
      hUc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    have hcont : ContinuousOn (iteratedFDeriv ℝ k Ginf) (V ×ˢ univ) :=
      (hG.continuousOn_iteratedFDerivWithin (natCast_le_infty k) hVo'.uniqueDiffOn).congr
        fun x hx => (iteratedFDerivWithin_of_isOpen k hVo' hx).symm
    obtain ⟨CG, hCG⟩ := hKc.exists_bound_of_continuousOn
      (hcont.mono (prod_mono hUV (subset_univ _)))
    obtain ⟨k0, hk0⟩ := hconv k 1 one_pos
    refine ⟨1 + max CG 0, ?_⟩
    filter_upwards [hsmG, eventually_ge_atTop k0] with i hsmi hik z hz
    have hH : ContDiffOn ℝ ∞ (fun y => chartMetricTensorFamily (g i) (s i) (Φ i) (0, y)) U :=
      hsmi.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy =>
        ⟨⟨neg_lt_zero.2 hρ2, hρ2⟩, hy⟩
    refine norm_iteratedFDeriv_bilin_le (hH.contDiffAt (hUo.mem_nhds (hKU hz))) k
      (by positivity) fun v w hv hw => ?_
    set F3 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        ℝ := fun q => (g i (s i)).inner (Φ i q.1) (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.1)
          (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.2) with hF3
    have hfeq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) =>
          chartMetricTensorFamily (g i) (s i) (Φ i) (0, p.1) p.2.1 p.2.2) = F3 := by
      funext p
      simp only [hF3, chartMetricTensorFamily, add_zero]
      rfl
    have h3 : ContDiffOn ℝ ∞ F3 (U ×ˢ univ) := by
      rw [← hfeq]
      exact ((hH.comp contDiffOn_fst fun p hp => hp.1).clm_apply
        (contDiff_fst.comp contDiff_snd).contDiffOn).clm_apply
        (contDiff_snd.comp contDiff_snd).contDiffOn
    have hs := norm_iteratedFDeriv_slice_le (hUo.prod isOpen_univ) h3 (z := z) (c := (v, w))
      ⟨hKU hz, mem_univ _⟩ k
    refine le_trans (le_of_eq ?_) (hs.trans ?_)
    · rw [← hfeq]
    have hx : ((z, v, w) : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) ∈ closure U ×ˢ
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ⟨subset_closure (hKU hz), mem_closedBall_zero_iff.2 hv.le,
        mem_closedBall_zero_iff.2 hw.le⟩
    have h1 := hk0 i hik k le_rfl (z, v, w) hx
    simp only [mapDerivNorm] at h1
    have hF3x : ContDiffAt ℝ ∞ F3 (z, v, w) :=
      h3.contDiffAt ((hUo.prod isOpen_univ).mem_nhds ⟨hKU hz, mem_univ _⟩)
    have hGx : ContDiffAt ℝ ∞ Ginf (z, v, w) :=
      hG.contDiffAt (hVo'.mem_nhds ⟨hUV (subset_closure (hKU hz)), mem_univ _⟩)
    have hsplit : F3 = (fun y => F3 y - Ginf y) + Ginf := by
      funext y
      simp
    rw [hsplit, iteratedFDeriv_add_apply ((hF3x.sub hGx).of_le (natCast_le_infty k))
      (hGx.of_le (natCast_le_infty k))]
    exact (norm_add_le _ _).trans (add_le_add h1 ((hCG _ hx).trans (le_max_left _ _)))
  -- strong induction on the order
  have hbox : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K, ∀ τ ∈ Icc (-T) T,
      ‖iteratedFDeriv ℝ k (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (τ, z')) z‖ ≤
        C := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    obtain ⟨Bl, hBl⟩ := exists_eventually_bound_lt (P := fun j i C => ∀ z ∈ K,
        ∀ τ ∈ Icc (-T) T, ‖iteratedFDeriv ℝ j
          (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (τ, z')) z‖ ≤ C)
      (fun j i C C' hCC h z hz τ hτ => (h z hz τ hτ).trans hCC) k ih
    obtain ⟨Bc, hBc⟩ := exists_eventually_bound_lt (P := fun j i C => ∀ z ∈ K,
        ∀ σ ∈ Icc (-ρ ^ 2 + (ρ ^ 2 - T)) (ρ ^ 2), curvDerivNorm j (g i (s i + σ)) (Φ i z) ≤ C)
      (fun j i C C' hCC h z hz σ hσ => (h z hz σ hσ).trans hCC) (k + 1)
      fun j _ => hcd K hKU hK (ρ ^ 2 - T) (by linarith) j
    obtain ⟨C, hC0, hCg⟩ := hgr d k lam (max Bl Bc) hlam
    obtain ⟨B0, hB0⟩ := hzero k
    refine ⟨(B0 + 1) * Real.exp ((2 * C + 1) * T), ?_⟩
    filter_upwards [hBl, hBc, hB0, hsmG, hderG, hUon, hlow] with i hBli hBci hB0i hsmi hderi
      hUoni hlowi z hz τ hτ
    refine norm_le_of_deriv_linear
      (f := fun τ => iteratedFDeriv ℝ k
        (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (τ, z')) z)
      (f' := fun τ => iteratedFDeriv ℝ k
        (fun z' => deriv (fun τ' => chartMetricTensorFamily (g i) (s i) (Φ i) (τ', z')) τ) z)
      (by positivity)
      (fun τ hτ => hasDerivAt_iteratedFDeriv_time hW k hsmi (q := (τ, z)) (hTW τ hτ z hz))
      (fun τ' hτ' => ?_) (by simpa using hB0i z hz) τ hτ
    have hq := hTW τ' hτ' z hz
    have hev : (fun z' => deriv (fun τ'' => chartMetricTensorFamily (g i) (s i) (Φ i)
        (τ'', z')) τ') =ᶠ[𝓝 z] fun z' => (-2 : ℝ) • ricciJetFormula d
          (jet2 (fun y => chartMetricTensorFamily (g i) (s i) (Φ i) (τ', y)) z') :=
      Filter.eventually_of_mem (space_mem_nhds hW hq) fun z' hz' => (hderi (τ', z') hz').deriv
    have hh : ContDiffAt ℝ ∞ (fun z' => deriv (fun τ'' => chartMetricTensorFamily (g i) (s i)
        (Φ i) (τ'', z')) τ') z :=
      contDiffAt_space (q := (τ', z)) ((contDiffOn_dTime hW hsmi).contDiffAt (hW.mem_nhds hq))
    have hr : ContDiffAt ℝ ∞ (fun z' => ricciJetFormula d
        (jet2 (fun y => chartMetricTensorFamily (g i) (s i) (Φ i) (τ', y)) z')) z := by
      refine (hh.const_smul (-1 / 2 : ℝ)).congr_of_eventuallyEq (hev.mono fun z' hz' => ?_)
      simp only at hz' ⊢
      rw [hz', smul_smul]
      norm_num
    have hD : iteratedFDeriv ℝ k (fun z' => deriv (fun τ'' => chartMetricTensorFamily (g i)
        (s i) (Φ i) (τ'', z')) τ') z = (-2 : ℝ) • iteratedFDeriv ℝ k (fun z' => ricciJetFormula
          d (jet2 (fun y => chartMetricTensorFamily (g i) (s i) (Φ i) (τ', y)) z')) z := by
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
      exact iteratedFDeriv_const_smul_apply' (hr.of_le (natCast_le_infty k))
    have hτw : s i + τ' ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2) :=
      ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩
    have hgrw := hCg (M i) (g i (s i + τ')) (Φ i) U z hd hUo hUoni (hKU hz)
      (fun v => hlowi z (subset_closure (hKU hz)) (s i + τ') hτw v)
      (fun j hj => (hBli j hj z hz τ' hτ').trans (le_max_left _ _))
      (fun j hj => (hBci j (Nat.lt_succ_of_le hj) z hz τ'
        ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩).trans (le_max_right _ _))
    change ‖iteratedFDeriv ℝ k (fun z' => deriv (fun τ'' => chartMetricTensorFamily (g i)
        (s i) (Φ i) (τ'', z')) τ') z‖ ≤ 2 * C * (1 + ‖iteratedFDeriv ℝ k
          (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (τ', z')) z‖)
    have hgrw' : ‖iteratedFDeriv ℝ k (fun z' => ricciJetFormula d
        (jet2 (fun y => chartMetricTensorFamily (g i) (s i) (Φ i) (τ', y)) z')) z‖ ≤
          C * (1 + ‖iteratedFDeriv ℝ k
            (fun y => chartMetricTensorFamily (g i) (s i) (Φ i) (τ', y)) z‖) := hgrw
    rw [hD, norm_smul]
    norm_num
    nlinarith [hgrw']
  obtain ⟨C, hC⟩ := hbox k
  exact ⟨C, hC.mono fun i hi q hq => hi q.2 (hQbox hq).2 q.1 (hQbox hq).1⟩

/-- **Hamilton's coordinate lemma for the chart metric tensor family**, over the coordinate
Ricci growth child only. -/
theorem hamiltonChartMetricTensor_of_growth (hgr : ChartRicciDerivativeGrowthStatement.{u} E) :
    HamiltonChartMetricTensorStatement.{u} E :=
  hamiltonChartMetricTensor_of_children E (hamiltonChartSpatial_of_growth E hgr)
    coordinateFlowJointBound


end Spatial

end RicciFlow.Analysis.Heat.HamiltonChart

import IndexTheory.Index.FiniteWordEmbeddings
import IndexTheory.Index.ThirdMatrixProduct
import IndexTheory.Index.SpinorH2LocalWeakProducts4
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 1500000
namespace IndexTheory.Index.FiniteMixedProducts
open MeasureTheory Set OrderedWordNorm FiniteWordEmbeddings
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "E" => EuclideanSpace ℝ (Fin d)

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
private local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h4 : (4 : ℝ≥0∞)⁻¹ = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_inv (r := 4) (by norm_num)).symm
  rw [h4, ← ENNReal.coe_inv_two, ← ENNReal.coe_add]
  exact_mod_cast (show (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ by norm_num)⟩

/-- Actual ordinary L2 size; no new normed carrier is introduced. -/
abbrev l2Size {X : Type*} [NormedAddCommGroup X] (f : E → X) : ℝ :=
  (eLpNorm f 2 volume).toReal

/-- Literal L4 × L4 → L2 matrix application, including the actual toLp bound. -/
theorem apply_L4_bound {A : E → F →L[ℝ] G} {u : E → F}
    (hA : MemLp A 4 volume) (hu : MemLp u 4 volume) :
    MemLp (fun x => A x (u x)) 2 volume ∧
      l2Size (fun x => A x (u x)) ≤ ‖hA.toLp A‖ * ‖hu.toLp u‖ := by
  let B : (F →L[ℝ] G) →L[ℝ] F →L[ℝ] G := ContinuousLinearMap.id ℝ _
  have hp : MemLp (fun x => A x (u x)) 2 volume := B.memLp_of_bilin 2 hA hu
  refine ⟨hp, ?_⟩
  have he : B.holder 2 (hA.toLp A) (hu.toLp u) = hp.toLp (fun x => A x (u x)) := by
    apply Lp.ext
    filter_upwards [B.coeFn_holder (r := 2) (hA.toLp A) (hu.toLp u), hA.coeFn_toLp,
      hu.coeFn_toLp, hp.coeFn_toLp] with x hB hAx hux hpx
    exact (hB.trans (by rw [hAx,hux]; rfl)).trans hpx.symm
  have hn := B.norm_holder_apply_apply_le (r := 2) (hA.toLp A) (hu.toLp u)
  rw [he] at hn
  rw [Lp.norm_toLp] at hn
  refine hn.trans ?_
  calc
    ‖B‖ * ‖hA.toLp A‖ * ‖hu.toLp u‖ ≤ 1 * ‖hA.toLp A‖ * ‖hu.toLp u‖ := by
      gcongr
      exact ContinuousLinearMap.norm_id_le
    _ = _ := by rw [one_mul]

/-- Supremum × L2 matrix application. Its integrability is produced, rather
than assumed from two arbitrary L2 inputs. -/
theorem apply_sup_L2_bound {A : E → F →L[ℝ] G} {u : E → F}
    (hA : AEStronglyMeasurable A volume) (hu : MemLp u 2 volume)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖A x‖ ≤ C) :
    MemLp (fun x => A x (u x)) 2 volume ∧
      l2Size (fun x => A x (u x)) ≤ C * l2Size u := by
  have hmeas : AEStronglyMeasurable (fun x => A x (u x)) volume := (ContinuousLinearMap.id ℝ (F →L[ℝ] G)).continuous₂.comp_aestronglyMeasurable
    (hA.prodMk hu.aestronglyMeasurable)
  have hp : MemLp (fun x => A x (u x)) 2 volume := hu.of_le_mul hmeas (Filter.Eventually.of_forall fun x =>
    (ContinuousLinearMap.le_opNorm (A x) (u x)).trans (mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)))
  refine ⟨hp, ?_⟩
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas
    (Filter.Eventually.of_forall fun x =>
      (ContinuousLinearMap.le_opNorm (A x) (u x)).trans
        (mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _))) (2 : ℝ≥0∞)
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hu.ne) he
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using hn

/-- One constant precedes both smooth inputs. Every mixed term of total order
at most j≤3 has its correct Holder pair: coefficient order0 uses sup×L2;
positive orders use L4×L4. Coefficients require four, spinors j, L2 jets. -/
theorem exists_uniform_mixed_word_bound [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hd : d = 4) (K : Set E) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : E → F →L[ℝ] G) (u : E → F),
      ContDiff ℝ ∞ A → ContDiff ℝ ∞ u → tsupport A ⊆ K → HasCompactSupport u →
      ∀ (j : ℕ), j ≤ 3 → ∀ (M N : ℝ), 0 ≤ M → 0 ≤ N → WordL2Bound 4 A M → WordL2Bound j u N →
      ∀ r s, r+s ≤ j → ∀ (α : Fin r → Fin d) (β : Fin s → Fin d),
        MemLp (fun x => orderedPartial r α A x (orderedPartial s β u x)) 2 volume ∧
        l2Size (fun x => orderedPartial r α A x (orderedPartial s β u x)) ≤ C * M * N := by
  obtain ⟨S,hS,hSup⟩ := exists_uniform_word_sup (F := F →L[ℝ] G) hd K hK
  obtain ⟨P,hP,hFourA⟩ := exists_uniform_word_L4 (F := F →L[ℝ] G) hd
  obtain ⟨Q,hQ,hFourU⟩ := exists_uniform_word_L4 (F := F) hd
  refine ⟨S+P*Q, add_nonneg hS (mul_nonneg hP hQ), ?_⟩
  intro A u hA hu hAK huc j hj M N hM hN hAb hUb r s hrs α β
  have hAc : HasCompactSupport A := hK.of_isClosed_subset (isClosed_tsupport _) hAK
  by_cases hr : r = 0
  · have hs := hSup A hA hAK 4 M hAb r (by omega) α
    have hi := apply_sup_L2_bound
      ((contDiff_orderedPartial r α hA).continuous.aestronglyMeasurable)
      (memLp_orderedPartial s β hu huc) (mul_nonneg hS hM) hs
    refine ⟨hi.1, hi.2.trans ?_⟩
    calc
      S * M * l2Size (orderedPartial s β u) ≤ S * M * N :=
        mul_le_mul_of_nonneg_left (hUb s (by omega) β) (mul_nonneg hS hM)
      _ ≤ (S+P*Q) * M * N := by gcongr; exact le_add_of_nonneg_right (mul_nonneg hP hQ)
  · obtain ⟨hA4,hA4b⟩ := hFourA A hA hAc 4 M hAb r (by omega) α
    obtain ⟨hu4,hu4b⟩ := hFourU u hu huc j N hUb s (by omega) β
    have hi := apply_L4_bound hA4 hu4
    refine ⟨hi.1, hi.2.trans ?_⟩
    calc
      ‖hA4.toLp _‖ * ‖hu4.toLp _‖ ≤ (P*M)*(Q*N) :=
        mul_le_mul hA4b hu4b (norm_nonneg _) (mul_nonneg hP hM)
      _ = (P*Q)*M*N := by ring
      _ ≤ (S+P*Q)*M*N := by gcongr; exact le_add_of_nonneg_left hS

omit [NormedSpace ℝ G] in
private theorem add_bound {f g : E → G} {P Q : ℝ}
    (hf : MemLp f 2 volume ∧ l2Size f ≤ P)
    (hg : MemLp g 2 volume ∧ l2Size g ≤ Q) :
    MemLp (fun x => f x + g x) 2 volume ∧ l2Size (fun x => f x + g x) ≤ P+Q := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have hh := norm_add_le (hf.1.toLp f) (hg.1.toLp g)
  rw [← MemLp.toLp_add, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at hh
  exact hh.trans (add_le_add hf.2 hg.2)

/-- All genuine Leibniz terms through order three have a uniform joint bound.
No coefficient-dependent supremum constant or desired product bound is supplied.
The input premises are only actual individual finite L2 word bounds. -/
theorem exists_uniform_ordered_product_bound [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hd : d = 4) (K : Set E) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : E → F →L[ℝ] G) (u : E → F),
      ContDiff ℝ ∞ A → ContDiff ℝ ∞ u → tsupport A ⊆ K → HasCompactSupport u →
      ∀ (j : ℕ), j ≤ 3 → ∀ (M N : ℝ), 0 ≤ M → 0 ≤ N → WordL2Bound 4 A M → WordL2Bound j u N →
      ∀ r, r ≤ j → ∀ α : Fin r → Fin d,
        MemLp (orderedPartial r α (fun x => A x (u x))) 2 volume ∧
        l2Size (orderedPartial r α (fun x => A x (u x))) ≤ C * M * N := by
  obtain ⟨C,hC,hmix⟩ := exists_uniform_mixed_word_bound (F := F) (G := G) hd K hK
  refine ⟨8*C, mul_nonneg (by norm_num) hC, ?_⟩
  intro A u hA hu hAK huc j hj M N hM hN hAb hUb r hr α
  have hh := hmix A u hA hu hAK huc j hj M N hM hN hAb hUb
  have hnonneg : 0 ≤ C*M*N := mul_nonneg (mul_nonneg hC hM) hN
  have hr3 : r ≤ 3 := hr.trans hj
  interval_cases r
  · have h := hh 0 0 (by omega) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    refine ⟨h.1,h.2.trans ?_⟩
    nlinarith only [hnonneg]
  · have h0 := hh 0 1 (by omega) (fun i => Fin.elim0 i) ![α 0]
    have h1 := hh 1 0 (by omega) ![α 0] (fun i => Fin.elim0 i)
    have he : orderedPartial 1 α (fun x => A x (u x)) =
        fun x => A x (orderedPartial 1 ![α 0] u x) + orderedPartial 1 ![α 0] A x (u x) := by
      funext x
      change fderiv ℝ (fun y => A y (u y)) x _ = _
      rw [fderiv_clm_apply (hA.differentiable (by simp) x) (hu.differentiable (by simp) x)]
      rfl
    rw [he]
    have h := add_bound h0 h1
    refine ⟨h.1,h.2.trans ?_⟩
    nlinarith only [hnonneg]
  · have h0 := hh 0 2 (by omega) (fun i => Fin.elim0 i) ![α 0, α 1]
    have h1 := hh 1 1 (by omega) ![α 1] ![α 0]
    have h2 := hh 1 1 (by omega) ![α 0] ![α 1]
    have h3 := hh 2 0 (by omega) ![α 0, α 1] (fun i => Fin.elim0 i)
    have he : orderedPartial 2 α (fun x => A x (u x)) =
        fun x => A x (orderedPartial 2 ![α 0,α 1] u x) +
          orderedPartial 1 ![α 1] A x (orderedPartial 1 ![α 0] u x) +
          orderedPartial 1 ![α 0] A x (orderedPartial 1 ![α 1] u x) +
          orderedPartial 2 ![α 0,α 1] A x (u x) := by
      funext x
      exact SecondMatrixProduct.second_product_rule hA hu _ _ x
    rw [he]
    have h := add_bound (add_bound (add_bound h0 h1) h2) h3
    refine ⟨h.1,h.2.trans ?_⟩
    nlinarith only [hnonneg]
  · have h0 := hh 0 3 (by omega) (fun i => Fin.elim0 i) ![α 0,α 1,α 2]
    have h1 := hh 1 2 (by omega) ![α 2] ![α 0,α 1]
    have h2 := hh 1 2 (by omega) ![α 1] ![α 0,α 2]
    have h3 := hh 2 1 (by omega) ![α 1,α 2] ![α 0]
    have h4 := hh 1 2 (by omega) ![α 0] ![α 1,α 2]
    have h5 := hh 2 1 (by omega) ![α 0,α 2] ![α 1]
    have h6 := hh 2 1 (by omega) ![α 0,α 1] ![α 2]
    have h7 := hh 3 0 (by omega) ![α 0,α 1,α 2] (fun i => Fin.elim0 i)
    have he : orderedPartial 3 α (fun x => A x (u x)) =
        fun x => A x (orderedPartial 3 ![α 0,α 1,α 2] u x) +
          orderedPartial 1 ![α 2] A x (orderedPartial 2 ![α 0,α 1] u x) +
          orderedPartial 1 ![α 1] A x (orderedPartial 2 ![α 0,α 2] u x) +
          orderedPartial 2 ![α 1,α 2] A x (orderedPartial 1 ![α 0] u x) +
          orderedPartial 1 ![α 0] A x (orderedPartial 2 ![α 1,α 2] u x) +
          orderedPartial 2 ![α 0,α 2] A x (orderedPartial 1 ![α 1] u x) +
          orderedPartial 2 ![α 0,α 1] A x (orderedPartial 1 ![α 2] u x) +
          orderedPartial 3 ![α 0,α 1,α 2] A x (u x) := by
      funext x
      exact ThirdMatrixProduct.third_product_rule hA hu _ _ _ x
    rw [he]
    have h := add_bound (add_bound (add_bound (add_bound (add_bound (add_bound (add_bound
      h0 h1) h2) h3) h4) h5) h6) h7
    refine ⟨h.1,h.2.trans_eq ?_⟩
    ring

/-- A fixed continuous linear map commutes with actual ordered words, without
any permutation or weak-derivative realization. -/
theorem orderedPartial_clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : W →L[ℝ] G) : ∀ r (α : Fin r → Fin d) {v : E → W},
      ContDiff ℝ ∞ v → orderedPartial r α (fun x => L (v x)) =
        fun x => L (orderedPartial r α v x) := by
  intro r
  induction r with
  | zero => intros; rfl
  | succ r ih =>
    intro α v hv
    have hd : (fun x => fderiv ℝ (fun y => L (v y)) x (EuclideanSpace.single (α 0) 1)) =
        fun x => L (fderiv ℝ v x (EuclideanSpace.single (α 0) 1)) := by
      funext x
      exact congrArg (fun A => A (EuclideanSpace.single (α 0) 1))
        ((L.hasFDerivAt.comp x (hv.differentiable (by simp) x).hasFDerivAt).fderiv)
    change orderedPartial r _ _ = _
    rw [hd]
    exact ih _ ((hv.fderiv_right (by simp)).clm_apply contDiff_const)

/-- Actual word bounds transport through a FIXED linear fiber action, with its
operator norm explicit and independent of both variable inputs. -/
theorem wordL2Bound_clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : W →L[ℝ] G) {v : E → W} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    {k : ℕ} {N : ℝ} (hb : WordL2Bound k v N) :
    WordL2Bound k (fun x => L (v x)) (‖L‖*N) := by
  intro r hr α
  rw [orderedPartial_clm L r α hv]
  have hm := memLp_orderedPartial r α hv hc
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (L.continuous.comp_aestronglyMeasurable hm.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => L.le_opNorm _) (2 : ℝ≥0∞)
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hm.ne) he
  have hn' : l2Size (fun x => L (orderedPartial r α v x)) ≤ ‖L‖ * l2Size (orderedPartial r α v) := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] using hn
  exact hn'.trans (mul_le_mul_of_nonneg_left (hb r hr α) (norm_nonneg _))

/-- A genuine constant bilinear fiber action has one joint W4,2×Wj,2 bound
for every j≤3. This includes the actual two chiral Clifford model actions. -/
theorem exists_uniform_bilinear_ordered_product_bound
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (B : W →L[ℝ] F →L[ℝ] G) (hd : d = 4) (K : Set E) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : E → W) (u : E → F),
      ContDiff ℝ ∞ v → ContDiff ℝ ∞ u → tsupport v ⊆ K → HasCompactSupport u →
      ∀ (j : ℕ), j ≤ 3 → ∀ (M N : ℝ), 0 ≤ M → 0 ≤ N → WordL2Bound 4 v M → WordL2Bound j u N →
      ∀ r, r ≤ j → ∀ α : Fin r → Fin d,
        MemLp (orderedPartial r α (fun x => B (v x) (u x))) 2 volume ∧
        l2Size (orderedPartial r α (fun x => B (v x) (u x))) ≤ C * M * N := by
  obtain ⟨C,hC,hall⟩ := exists_uniform_ordered_product_bound (F := F) (G := G) hd K hK
  refine ⟨C*‖B‖, mul_nonneg hC (norm_nonneg B), ?_⟩
  intro v u hv hu hvK huc j hj M N hM hN hvb hub r hr α
  have hvc : HasCompactSupport v := hK.of_isClosed_subset (isClosed_tsupport _) hvK
  have hb := hall (fun x => B (v x)) u (B.contDiff.comp hv) hu
    ((tsupport_comp_subset B.map_zero v).trans hvK) huc j hj (‖B‖*M) N
    (mul_nonneg (norm_nonneg B) hM) hN (wordL2Bound_clm B hv hvc hvb) hub r hr α
  exact ⟨hb.1, hb.2.trans_eq (by ring)⟩

end IndexTheory.Index.FiniteMixedProducts

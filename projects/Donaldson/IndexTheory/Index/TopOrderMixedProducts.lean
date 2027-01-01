import IndexTheory.Index.FiniteMixedProducts
import IndexTheory.Index.FixedGeometryWordProducts
import Mathlib.Tactic.Linter

/-! Finite fourth-order joint products on the actual four-dimensional Euclidean
model. Both support buffers are fixed before the variable inputs. This is an
ordinary smooth finite-jet estimate, not a rough Sobolev realization theorem. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace IndexTheory.Index.TopOrderMixedProducts
open MeasureTheory Set OrderedWordNorm FiniteWordEmbeddings FiniteMixedProducts
open scoped ContDiff ENNReal NNReal
variable {d : ℕ} {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "E" => EuclideanSpace ℝ (Fin d)
private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The top coefficient derivative uses L2 × supremum, including actual
integrability and the ordinary L2 size bound. -/
theorem apply_L2_sup_bound {A : E → F →L[ℝ] G} {u : E → F}
    (hA : MemLp A 2 volume) (hu : AEStronglyMeasurable u volume)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖u x‖ ≤ C) :
    MemLp (fun x => A x (u x)) 2 volume ∧
      l2Size (fun x => A x (u x)) ≤ l2Size A * C := by
  have hmeas : AEStronglyMeasurable (fun x => A x (u x)) volume :=
    (ContinuousLinearMap.id ℝ (F →L[ℝ] G)).continuous₂.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk hu)
  have hb (x : E) : ‖A x (u x)‖ ≤ C * ‖A x‖ :=
    (ContinuousLinearMap.le_opNorm (A x) (u x)).trans
      ((mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hp : MemLp (fun x => A x (u x)) 2 volume :=
    hA.of_le_mul hmeas (Filter.Eventually.of_forall hb)
  refine ⟨hp, ?_⟩
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas
    (Filter.Eventually.of_forall hb) (2 : ℝ≥0∞)
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hA.ne) he
  have hh : l2Size (fun x => A x (u x)) ≤ C * l2Size A := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using hn
  exact hh.trans_eq (mul_comm _ _)

/-- One constant controls every mixed term through total order four. The
endpoints use sup × L2 and L2 × sup; intermediate terms use L4 × L4.
No bound depending on either variable input is selected afterward. -/
theorem exists_uniform_mixed_fourth_bound [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hd : d = 4) (K L : Set E) (hK : IsCompact K) (hL : IsCompact L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : E → F →L[ℝ] G) (u : E → F),
      ContDiff ℝ ∞ A → ContDiff ℝ ∞ u → tsupport A ⊆ K → tsupport u ⊆ L →
      ∀ M N : ℝ, 0 ≤ M → 0 ≤ N → WordL2Bound 4 A M → WordL2Bound 4 u N →
      ∀ r s, r+s ≤ 4 → ∀ (α : Fin r → Fin d) (β : Fin s → Fin d),
        MemLp (fun x => orderedPartial r α A x (orderedPartial s β u x)) 2 volume ∧
        l2Size (fun x => orderedPartial r α A x (orderedPartial s β u x)) ≤ C*M*N := by
  obtain ⟨S,hS,hSupA⟩ := exists_uniform_word_sup (F := F →L[ℝ] G) hd K hK
  obtain ⟨T,hT,hSupU⟩ := exists_uniform_word_sup (F := F) hd L hL
  obtain ⟨P,hP,hFourA⟩ := exists_uniform_word_L4 (F := F →L[ℝ] G) hd
  obtain ⟨Q,hQ,hFourU⟩ := exists_uniform_word_L4 (F := F) hd
  refine ⟨S+P*Q+T, add_nonneg (add_nonneg hS (mul_nonneg hP hQ)) hT, ?_⟩
  intro A u hA hu hAK huL M N hM hN hAb hUb r s hrs α β
  have hAc : HasCompactSupport A := hK.of_isClosed_subset (isClosed_tsupport _) hAK
  have huc : HasCompactSupport u := hL.of_isClosed_subset (isClosed_tsupport _) huL
  by_cases hr : r = 0
  · have hi := apply_sup_L2_bound
      ((contDiff_orderedPartial r α hA).continuous.aestronglyMeasurable)
      (memLp_orderedPartial s β hu huc) (mul_nonneg hS hM)
      (hSupA A hA hAK 4 M hAb r (by omega) α)
    refine ⟨hi.1, hi.2.trans ?_⟩
    calc
      S*M*l2Size (orderedPartial s β u) ≤ S*M*N :=
        mul_le_mul_of_nonneg_left (hUb s (by omega) β) (mul_nonneg hS hM)
      _ ≤ (S+P*Q+T)*M*N := by gcongr; linarith [mul_nonneg hP hQ]
  · by_cases hr4 : r = 4
    · have hi := apply_L2_sup_bound (memLp_orderedPartial r α hA hAc)
        ((contDiff_orderedPartial s β hu).continuous.aestronglyMeasurable)
        (mul_nonneg hT hN) (hSupU u hu huL 4 N hUb s (by omega) β)
      refine ⟨hi.1, hi.2.trans ?_⟩
      calc
        l2Size (orderedPartial r α A)*(T*N) ≤ M*(T*N) :=
          mul_le_mul_of_nonneg_right (hAb r (by omega) α) (mul_nonneg hT hN)
        _ = T*M*N := by ring
        _ ≤ (S+P*Q+T)*M*N := by gcongr; linarith [mul_nonneg hP hQ]
    · obtain ⟨hA4,hA4b⟩ := hFourA A hA hAc 4 M hAb r (by omega) α
      obtain ⟨hu4,hu4b⟩ := hFourU u hu huc 4 N hUb s (by omega) β
      have hi := apply_L4_bound hA4 hu4
      refine ⟨hi.1, hi.2.trans ?_⟩
      calc
        ‖hA4.toLp _‖*‖hu4.toLp _‖ ≤ (P*M)*(Q*N) :=
          mul_le_mul hA4b hu4b (norm_nonneg _) (mul_nonneg hP hM)
        _ = (P*Q)*M*N := by ring
        _ ≤ (S+P*Q+T)*M*N := by gcongr; linarith

omit [NormedSpace ℝ G] in
private theorem add_bound {f g : E → G} {P Q : ℝ}
    (hf : MemLp f 2 volume ∧ l2Size f ≤ P)
    (hg : MemLp g 2 volume ∧ l2Size g ≤ Q) :
    MemLp (fun x => f x + g x) 2 volume ∧ l2Size (fun x => f x + g x) ≤ P+Q := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have hh := norm_add_le (hf.1.toLp f) (hg.1.toLp g)
  rw [← MemLp.toLp_add, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at hh
  exact hh.trans (add_le_add hf.2 hg.2)

/-- Actual fourth-order multiplication with all sixteen ordered Leibniz terms,
and the earlier lower-order bounds. Both original finite word norms are inputs. -/
theorem exists_uniform_fourth_product_bound [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hd : d = 4) (K L : Set E) (hK : IsCompact K) (hL : IsCompact L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : E → F →L[ℝ] G) (u : E → F),
      ContDiff ℝ ∞ A → ContDiff ℝ ∞ u → tsupport A ⊆ K → tsupport u ⊆ L →
      ∀ M N : ℝ, 0 ≤ M → 0 ≤ N → WordL2Bound 4 A M → WordL2Bound 4 u N →
      ∀ r, r ≤ 4 → ∀ α : Fin r → Fin d,
        MemLp (orderedPartial r α (fun x => A x (u x))) 2 volume ∧
        l2Size (orderedPartial r α (fun x => A x (u x))) ≤ C*M*N := by
  obtain ⟨B,hB,hlower⟩ := exists_uniform_ordered_product_bound (F := F) (G := G) hd K hK
  obtain ⟨C,hC,hmix⟩ := exists_uniform_mixed_fourth_bound (F := F) (G := G) hd K L hK hL
  refine ⟨B+16*C, add_nonneg hB (mul_nonneg (by norm_num) hC), ?_⟩
  intro A u hA hu hAK huL M N hM hN hAb hUb r hr α
  have huc : HasCompactSupport u := hL.of_isClosed_subset (isClosed_tsupport _) huL
  by_cases hr3 : r ≤ 3
  · have hi := hlower A u hA hu hAK huc 3 (by omega) M N hM hN hAb
      (fun k hk γ => hUb k (by omega) γ) r hr3 α
    refine ⟨hi.1, hi.2.trans ?_⟩
    gcongr
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hC)
  · have heq : r = 4 := by omega
    subst r
    have hh := hmix A u hA hu hAK huL M N hM hN hAb hUb
    have h0 := hh 0 4 (by omega) ![] ![α 0,α 1,α 2,α 3]
    have h1 := hh 1 3 (by omega) ![α 3] ![α 0,α 1,α 2]
    have h2 := hh 1 3 (by omega) ![α 2] ![α 0,α 1,α 3]
    have h3 := hh 2 2 (by omega) ![α 2,α 3] ![α 0,α 1]
    have h4 := hh 1 3 (by omega) ![α 1] ![α 0,α 2,α 3]
    have h5 := hh 2 2 (by omega) ![α 1,α 3] ![α 0,α 2]
    have h6 := hh 2 2 (by omega) ![α 1,α 2] ![α 0,α 3]
    have h7 := hh 3 1 (by omega) ![α 1,α 2,α 3] ![α 0]
    have h8 := hh 1 3 (by omega) ![α 0] ![α 1,α 2,α 3]
    have h9 := hh 2 2 (by omega) ![α 0,α 3] ![α 1,α 2]
    have h10 := hh 2 2 (by omega) ![α 0,α 2] ![α 1,α 3]
    have h11 := hh 3 1 (by omega) ![α 0,α 2,α 3] ![α 1]
    have h12 := hh 2 2 (by omega) ![α 0,α 1] ![α 2,α 3]
    have h13 := hh 3 1 (by omega) ![α 0,α 1,α 3] ![α 2]
    have h14 := hh 3 1 (by omega) ![α 0,α 1,α 2] ![α 3]
    have h15 := hh 4 0 (by omega) ![α 0,α 1,α 2,α 3] ![]
    have he : orderedPartial 4 α (fun x => A x (u x)) =
        fun x => (A) x ((orderedPartial 4 ![α 0,α 1,α 2,α 3] u) x) +
          (orderedPartial 1 ![α 3] A) x ((orderedPartial 3 ![α 0,α 1,α 2] u) x) +
          (orderedPartial 1 ![α 2] A) x ((orderedPartial 3 ![α 0,α 1,α 3] u) x) +
          (orderedPartial 2 ![α 2,α 3] A) x ((orderedPartial 2 ![α 0,α 1] u) x) +
          (orderedPartial 1 ![α 1] A) x ((orderedPartial 3 ![α 0,α 2,α 3] u) x) +
          (orderedPartial 2 ![α 1,α 3] A) x ((orderedPartial 2 ![α 0,α 2] u) x) +
          (orderedPartial 2 ![α 1,α 2] A) x ((orderedPartial 2 ![α 0,α 3] u) x) +
          (orderedPartial 3 ![α 1,α 2,α 3] A) x ((orderedPartial 1 ![α 0] u) x) +
          (orderedPartial 1 ![α 0] A) x ((orderedPartial 3 ![α 1,α 2,α 3] u) x) +
          (orderedPartial 2 ![α 0,α 3] A) x ((orderedPartial 2 ![α 1,α 2] u) x) +
          (orderedPartial 2 ![α 0,α 2] A) x ((orderedPartial 2 ![α 1,α 3] u) x) +
          (orderedPartial 3 ![α 0,α 2,α 3] A) x ((orderedPartial 1 ![α 1] u) x) +
          (orderedPartial 2 ![α 0,α 1] A) x ((orderedPartial 2 ![α 2,α 3] u) x) +
          (orderedPartial 3 ![α 0,α 1,α 3] A) x ((orderedPartial 1 ![α 2] u) x) +
          (orderedPartial 3 ![α 0,α 1,α 2] A) x ((orderedPartial 1 ![α 3] u) x) +
          (orderedPartial 4 ![α 0,α 1,α 2,α 3] A) x ((u) x) := by
      funext x
      exact FourthMatrixProduct.fourth_product_rule hA hu _ _ _ _ x
    rw [he]
    have hi := (add_bound (add_bound (add_bound (add_bound (add_bound (add_bound (add_bound (add_bound (add_bound (add_bound (add_bound (add_bound (add_bound (add_bound (add_bound h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15)
    refine ⟨hi.1, hi.2.trans ?_⟩
    calc
      _ = (16*C)*M*N := by ring
      _ ≤ (B+16*C)*M*N := by gcongr; exact le_add_of_nonneg_left hB

/-- A fixed bilinear fiber action has a genuine fourth-order joint bound.
Both support buffers and the action precede the two variable inputs. -/
theorem exists_uniform_bilinear_fourth_product_bound
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (B : W →L[ℝ] F →L[ℝ] G) (hd : d = 4)
    (K L : Set E) (hK : IsCompact K) (hL : IsCompact L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : E → W) (u : E → F),
      ContDiff ℝ ∞ v → ContDiff ℝ ∞ u → tsupport v ⊆ K → tsupport u ⊆ L →
      ∀ M N : ℝ, 0 ≤ M → 0 ≤ N → WordL2Bound 4 v M → WordL2Bound 4 u N →
      ∀ r, r ≤ 4 → ∀ α : Fin r → Fin d,
        MemLp (orderedPartial r α (fun x => B (v x) (u x))) 2 volume ∧
        l2Size (orderedPartial r α (fun x => B (v x) (u x))) ≤ C*M*N := by
  obtain ⟨C,hC,hall⟩ := exists_uniform_fourth_product_bound (F := F) (G := G) hd K L hK hL
  refine ⟨C*‖B‖, mul_nonneg hC (norm_nonneg B), ?_⟩
  intro v u hv hu hvK huL M N hM hN hvb hub r hr α
  have hvc : HasCompactSupport v := hK.of_isClosed_subset (isClosed_tsupport _) hvK
  have hb := hall (fun x => B (v x)) u (B.contDiff.comp hv) hu
    ((tsupport_comp_subset B.map_zero v).trans hvK) huL (‖B‖*M) N
    (mul_nonneg (norm_nonneg B) hM) hN (wordL2Bound_clm B hv hvc hvb) hub r hr α
  exact ⟨hb.1, hb.2.trans_eq (by ring)⟩

/-- A fixed smooth compact geometric bilinear field also has a fourth-order
joint bound. Its derivatives enter only the fixed constant; the coefficient and
spinor remain variable. The spinor support buffer is fixed explicitly. -/
theorem exists_uniform_geometric_fourth_product_bound
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hd : d = 4) (B : E → W →L[ℝ] (F →L[ℝ] G))
    (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (L : Set E) (hL : IsCompact L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : E → W) (u : E → F),
      ContDiff ℝ ∞ v → ContDiff ℝ ∞ u → HasCompactSupport v → tsupport u ⊆ L →
      ∀ M N : ℝ, 0 ≤ M → 0 ≤ N → WordL2Bound 4 v M → WordL2Bound 4 u N →
      ∀ r, r ≤ 4 → ∀ α : Fin r → Fin d,
        MemLp (orderedPartial r α (fun x => B x (v x) (u x))) 2 volume ∧
        l2Size (orderedPartial r α (fun x => B x (v x) (u x))) ≤ C*M*N := by
  obtain ⟨K,hK,hfixed⟩ := FixedGeometryWordProducts.exists_uniform_fixed_word_bound B hB hBc
  obtain ⟨P,hP,hjoint⟩ := exists_uniform_fourth_product_bound (F := F) (G := G)
    hd (tsupport B) L hBc hL
  refine ⟨P*K,mul_nonneg hP hK,?_⟩
  intro v u hv hu hvc huL M N hM hN hvm hun r hr α
  have hs : tsupport (fun x => B x (v x)) ⊆ tsupport B := closure_mono (by
    intro x hx
    change B x (v x) ≠ 0 at hx
    change B x ≠ 0
    intro hz
    exact hx (by rw [hz]; rfl))
  have hh := hjoint (fun x => B x (v x)) u (hB.clm_apply hv) hu hs huL
    (K*M) N (mul_nonneg hK hM) hN (hfixed v hv hvc M hM hvm) hun r hr α
  exact ⟨hh.1,hh.2.trans_eq (by ring)⟩

end IndexTheory.Index.TopOrderMixedProducts

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatKillingFieldGrowthChildren
import Mathlib.Geometry.Manifold.Riemannian.PathELength

/-! # (β1a-2-i-d): local Lipschitz bounds chain along paths

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7138.
Proves the generic child `RiemannianLocalLipschitzChainStatement`
(`FlatKillingFieldGrowthChildren.lean`): take a `C¹` path from `x₀` to `x` of almost minimal
length, a Lebesgue number for the neighbourhoods along it, and add the bounds over `N` equal
steps, using `d ≤ pathELength` on each step and the additivity of `pathELength`.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold Bundle DifferentialGeometry Topology Metric
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Bamler.Structure
namespace FlatKillingFieldGrowthChainProof

/-- The chaining along a continuous path on `[0, 1]`, for an abstract distance `D` dominated by
an additive length `L`. -/
theorem chain_aux {M : Type*} [TopologicalSpace M] (D : M → M → ℝ≥0∞) (F κ : M → ℝ)
    (γ : ℝ → M) (L : ℝ → ℝ → ℝ≥0∞) (hγ : ContinuousOn γ (Icc 0 1))
    (hL0 : ∀ a, L a a = 0) (hLadd : ∀ a b c, a ≤ b → b ≤ c → L a b + L b c = L a c)
    (hL1 : L 0 1 ≠ ⊤) (hDL : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → D (γ s) (γ t) ≤ L s t)
    (hκ : ∀ x, 0 ≤ κ x)
    (hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 (γ τ), ∀ y ∈ U, κ y = κ (γ τ) ∧
      ∀ z ∈ U, F z ≤ F y + κ (γ τ) * (D y z).toReal) :
    F (γ 1) ≤ F (γ 0) + κ (γ 0) * (L 0 1).toReal := by
  have hrad : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∃ U : Set M,
      (∀ y ∈ U, κ y = κ (γ τ) ∧ ∀ z ∈ U, F z ≤ F y + κ (γ τ) * (D y z).toReal) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, dist t τ < δ → γ t ∈ U := by
    intro τ hτ
    obtain ⟨U, hU, hUp⟩ := hloc τ hτ
    have hpre : γ ⁻¹' U ∈ 𝓝[Icc 0 1] τ := (hγ τ hτ).preimage_mem_nhdsWithin hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hpre
    exact ⟨δ, hδ, U, hUp, fun t ht htd => hball ⟨htd, ht⟩⟩
  choose δ hδ U hU hγU using hrad
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1)
    (c := fun i : Icc (0 : ℝ) 1 => ball (i : ℝ) (δ i i.2)) isCompact_Icc
    (fun _ => isOpen_ball)
    (fun t ht => mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self (hδ t ht)⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNη : 1 < η * N := by
    rw [div_lt_iff₀ hη] at hN
    linarith
  set t : ℕ → ℝ := fun k => (k : ℝ) / N with ht
  have ht_mem : ∀ k ≤ N, t k ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hk)⟩
  have hmono : ∀ k, t k ≤ t (k + 1) := fun k => by
    simp only [ht]
    gcongr
    linarith
  have hstep : ∀ k, dist (t (k + 1)) (t k) < η := fun k => by
    have h : t (k + 1) - t k = 1 / N := by
      simp only [ht]
      push_cast
      ring
    rw [Real.dist_eq, h, abs_of_pos (by positivity), div_lt_iff₀ hNpos]
    exact hNη
  have hLfin : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → L a b ≠ ⊤ := by
    intro a b ha hab hb
    refine ne_top_of_le_ne_top hL1 ?_
    calc L a b ≤ L 0 a + L a b := le_add_self
      _ ≤ L 0 a + L a b + L b 1 := le_self_add
      _ = L 0 1 := by rw [hLadd 0 a b ha hab, hLadd 0 b 1 (ha.trans hab) hb]
  have hind : ∀ k ≤ N, κ (γ (t k)) = κ (γ 0) ∧
      F (γ (t k)) ≤ F (γ 0) + κ (γ 0) * (L 0 (t k)).toReal := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [ht, hL0]
    | succ k ih =>
      intro hk
      have hk' : k ≤ N := by omega
      obtain ⟨hκk, hFk⟩ := ih hk'
      have hmk := ht_mem k hk'
      have hmk1 := ht_mem (k + 1) hk
      obtain ⟨i, hi⟩ := hleb (t k) hmk
      have h1 : γ (t k) ∈ U i i.2 := hγU i i.2 (t k) hmk (hi (mem_ball_self hη))
      have h2 : γ (t (k + 1)) ∈ U i i.2 :=
        hγU i i.2 _ hmk1 (hi (by rw [mem_ball]; exact hstep k))
      obtain ⟨hκ1, hF1⟩ := hU i i.2 _ h1
      have hκ2 := (hU i i.2 _ h2).1
      have hD := hDL (t k) (t (k + 1)) hmk.1 (hmono k) hmk1.2
      have hfin := hLfin (t k) (t (k + 1)) hmk.1 (hmono k) hmk1.2
      have hfin0 := hLfin 0 (t k) le_rfl hmk.1 hmk.2
      have hDr : (D (γ (t k)) (γ (t (k + 1)))).toReal ≤ (L (t k) (t (k + 1))).toReal :=
        ENNReal.toReal_mono hfin hD
      have hadd : (L 0 (t (k + 1))).toReal =
          (L 0 (t k)).toReal + (L (t k) (t (k + 1))).toReal := by
        rw [← hLadd 0 (t k) (t (k + 1)) hmk.1 (hmono k), ENNReal.toReal_add hfin0 hfin]
      refine ⟨hκ2.trans (hκ1.symm.trans hκk), ?_⟩
      have hF2 := hF1 _ h2
      rw [← hκ1, hκk] at hF2
      calc F (γ (t (k + 1)))
          ≤ F (γ (t k)) + κ (γ 0) * (D (γ (t k)) (γ (t (k + 1)))).toReal := hF2
        _ ≤ F (γ 0) + κ (γ 0) * (L 0 (t k)).toReal +
            κ (γ 0) * (L (t k) (t (k + 1))).toReal :=
          add_le_add hFk (mul_le_mul_of_nonneg_left hDr (hκ _))
        _ = F (γ 0) + κ (γ 0) * (L 0 (t (k + 1))).toReal := by
          rw [hadd]
          ring
  have hN1 : t N = 1 := by
    simp only [ht]
    exact div_self hNpos.ne'
  have := (hind N le_rfl).2
  rwa [hN1] at this

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The chaining for a general model, with the Riemannian distance of `g`. -/
theorem chain_riemannian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (F κ : M → ℝ) (x₀ : M) (hκ : ∀ x, 0 ≤ κ x)
    (hloc : ∀ x, riemannianEDistOf g x₀ x ≠ ⊤ → ∃ U ∈ 𝓝 x, ∀ y ∈ U,
      κ y = κ x ∧ ∀ z ∈ U, F z ≤ F y + κ x * (riemannianEDistOf g y z).toReal)
    (x : M) (hx : riemannianEDistOf g x₀ x ≠ ⊤) :
    F x ≤ F x₀ + κ x₀ * (riemannianEDistOf g x₀ x).toReal := by
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hD : ∀ a b, riemannianEDistOf g a b = Manifold.riemannianEDist I a b :=
    fun _ _ => rfl
  have hκ0 := hκ x₀
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set r : ℝ := (riemannianEDistOf g x₀ x).toReal + ε / (κ x₀ + 1) with hr
  have hεr : 0 < ε / (κ x₀ + 1) := div_pos hε (by linarith)
  have hr0 : 0 ≤ r := by positivity
  have hlt : Manifold.riemannianEDist I x₀ x < ENNReal.ofReal r := by
    rw [← hD, ← ENNReal.ofReal_toReal hx, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      ENNReal.toReal_nonneg]
    linarith
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hlt
  have hL1 : pathELength I γ 0 1 ≠ ⊤ := ne_top_of_lt hlen
  have hDL : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 →
      riemannianEDistOf g (γ s) (γ t) ≤ pathELength I γ s t := by
    intro s t hs hst ht
    rw [hD]
    exact riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc hs ht)) rfl rfl hst
  have hloc' : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 (γ τ), ∀ y ∈ U, κ y = κ (γ τ) ∧
      ∀ z ∈ U, F z ≤ F y + κ (γ τ) * (riemannianEDistOf g y z).toReal := by
    intro τ hτ
    refine hloc (γ τ) (ne_top_of_le_ne_top hL1 ?_)
    calc riemannianEDistOf g x₀ (γ τ) ≤ pathELength I γ 0 τ := by
          rw [hD]
          exact riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl hτ.2)) hγ0 rfl
            hτ.1
      _ ≤ pathELength I γ 0 1 := pathELength_mono le_rfl hτ.2
  have key := chain_aux (riemannianEDistOf g) F κ γ (pathELength I γ) hγ.continuousOn
    (fun _ => pathELength_self) (fun _ _ _ hab hbc => pathELength_add hab hbc) hL1 hDL hκ hloc'
  rw [hγ0, hγ1] at key
  have hLr : (pathELength I γ 0 1).toReal ≤ r := ENNReal.toReal_le_of_le_ofReal hr0 hlen.le
  have hsmall : κ x₀ * (ε / (κ x₀ + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  calc F x ≤ F x₀ + κ x₀ * (pathELength I γ 0 1).toReal := key
    _ ≤ F x₀ + κ x₀ * r := by gcongr
    _ = F x₀ + κ x₀ * (riemannianEDistOf g x₀ x).toReal + κ x₀ * (ε / (κ x₀ + 1)) := by
        rw [hr]
        ring
    _ ≤ F x₀ + κ x₀ * (riemannianEDistOf g x₀ x).toReal + ε := by linarith

end FlatKillingFieldGrowthChainProof

/-- **(β1a-2-i-d) proved.** Local Lipschitz bounds with a locally constant constant chain along
paths of almost minimal length. -/
theorem riemannianLocalLipschitzChain : RiemannianLocalLipschitzChainStatement.{u} :=
  fun _ _ _ _ _ g F κ x₀ hκ hloc x hx =>
    FlatKillingFieldGrowthChainProof.chain_riemannian g F κ x₀ hκ hloc x hx

end RicciFlow.Bamler.Structure

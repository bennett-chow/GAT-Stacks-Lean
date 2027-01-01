/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeRadialSweepCaptureSplit
import RicciFlow.Bamler.Structure.RiemannianConformalLocalLipschitzProof
import RicciFlow.Bamler.Structure.HomothetyFlowMinimalExitProof

/-! # Box 2.18, (Cp-3): the homothety flow does not stretch Lipschitz curves

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (l.750–771), behind l.770
(`∇²f = g/2`, l.767). The target is (Cp-3) `HomothetyFlowCurveLipschitzStatement`
(`ConeRadialSweepCaptureSplit.lean`, frozen, hypothesis-free). Write `W = -2∇f`, `D_t`
(`homothetyFlowDomain`) and `Φ_t` (`homothetyFlowMap`).

* `le_of_locally_additive_chain`: generic chain lemma for a distance function `d` with
  `d z z = 0` and the triangle inequality (Lebesgue number, uniform partition), PROVED.
* `homothetyFlowCurveLipschitz_of_conformal`: (Cp-3) over (Hv-2)
  `HomothetyFlowConformalStatement`. By (Hv-2) `D_t` is open and `Φ_t^* g = e^{-2t} g` there;
  `Φ_t` is `C¹` on `D_t` (`homothetyFlowMap_contMDiffOn`), so (HD-2L′)
  `riemannianConformalLocalLipschitz'` makes `Φ_t` locally `e^{-t}`-, hence `1`-Lipschitz for
  `d_g`; the chain lemma along `σ([s₁, s₂])` finishes.
* `homothetyFlowCurveLipschitz_of_jacobiInner`: (Cp-3) over (Cf-2)
  `HomothetyFlowJacobiInnerStatement` alone ((Cf-1) `homothetyFlowDomainSmooth` is proved).
* `coneRadialSweepCapture_of_jacobiInner`: (Sw-cap) `ConeRadialSweepCaptureStatement` over (Cf-2)
  alone, via `coneRadialSweepCapture_of_lipChild` ((Cp-1) proved, J523).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology DifferentialGeometry Metric
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- **Chain lemma for a distance function.** Let `d` vanish on the diagonal and satisfy the
triangle inequality. If `Ψ` is locally (in the parameter `s ∈ [a, b]`) bounded by an additive
interval length `ℓ`, then `d(Ψ a, Ψ b) ≤ ℓ(a, b)` (Lebesgue number, uniform partition). -/
theorem le_of_locally_additive_chain {Z : Type*} (d : Z → Z → ℝ≥0∞)
    (hself : ∀ z, d z z = 0) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {a b : ℝ} (hab : a ≤ b) (Ψ : ℝ → Z) (ℓ : ℝ → ℝ → ℝ≥0∞)
    (hadd : ∀ x y z : ℝ, x ≤ y → y ≤ z → ℓ x y + ℓ y z = ℓ x z)
    (hloc : ∀ s ∈ Icc a b, ∃ V ∈ 𝓝[Icc a b] s, ∀ s₁ ∈ V, ∀ s₂ ∈ V,
      s₁ ∈ Icc a b → s₂ ∈ Icc a b → s₁ ≤ s₂ → d (Ψ s₁) (Ψ s₂) ≤ ℓ s₁ s₂) :
    d (Ψ a) (Ψ b) ≤ ℓ a b := by
  choose! V hV hVc using hloc
  have hδ : ∀ s ∈ Icc a b, ∃ δ > 0, ball s δ ∩ Icc a b ⊆ V s := fun s hs =>
    Metric.mem_nhdsWithin_iff.1 (hV s hs)
  choose! δ hδpos hδV using hδ
  obtain ⟨η, hη, hcov⟩ := lebesgue_number_lemma_of_metric (s := Icc a b)
    (c := fun i : Icc a b => ball (i : ℝ) (δ i)) isCompact_Icc (fun _ => isOpen_ball)
    (fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩, mem_ball_self (hδpos s hs)⟩)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / η)
  set N : ℕ := N₀ + 1 with hN_def
  have hNpos : (0 : ℝ) < N := by positivity
  have hNη : (b - a) / N < η := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hη] at hN₀
    have : (N₀ : ℝ) < N := by simp [N]
    nlinarith
  set u : ℕ → ℝ := fun k => a + (b - a) * min ((k : ℝ) / N) 1 with hu_def
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  have hu : Monotone u := fun i j hij => by
    simp only [u]
    gcongr
  have huI : ∀ k, u k ∈ Icc a b := fun k => by
    have h0 : 0 ≤ min ((k : ℝ) / N) 1 := le_min (by positivity) zero_le_one
    have h1 : min ((k : ℝ) / N) 1 ≤ 1 := min_le_right _ _
    constructor
    · simp only [u]; nlinarith
    · simp only [u]; nlinarith
  have hu0 : u 0 = a := by simp [u]
  have huN : u N = b := by simp [u]
  have hstep : ∀ k, d (Ψ (u k)) (Ψ (u (k + 1))) ≤ ℓ (u k) (u (k + 1)) := by
    intro k
    obtain ⟨i, hi⟩ := hcov (u k) (huI k)
    have hle : u k ≤ u (k + 1) := hu (Nat.le_succ k)
    have hmin : min (((k + 1 : ℕ) : ℝ) / N) 1 ≤ min ((k : ℝ) / N) 1 + 1 / N := by
      rw [← min_add_add_right]
      refine min_le_min (le_of_eq ?_) (by linarith [one_div_pos.2 hNpos])
      push_cast
      rw [add_div]
    have hle2 : u (k + 1) ≤ u k + (b - a) / N := by
      simp only [u]
      have := mul_le_mul_of_nonneg_left hmin hba
      rw [mul_add, mul_one_div] at this
      linarith
    have hk1 : u (k + 1) ∈ ball (u k) η := by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have h1 : u k ∈ V i := hδV i i.2 ⟨hi (mem_ball_self hη), huI k⟩
    have h2 : u (k + 1) ∈ V i := hδV i i.2 ⟨hi hk1, huI (k + 1)⟩
    exact hVc i i.2 _ h1 _ h2 (huI k) (huI (k + 1)) hle
  have hchain : ∀ m, d (Ψ (u 0)) (Ψ (u m)) ≤
      ∑ k ∈ Finset.range m, d (Ψ (u k)) (Ψ (u (k + 1))) := by
    intro m
    induction m with
    | zero => simp [hself]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      calc d (Ψ (u 0)) (Ψ (u (m + 1)))
          ≤ d (Ψ (u 0)) (Ψ (u m)) + d (Ψ (u m)) (Ψ (u (m + 1))) := htri _ _ _
        _ ≤ _ := by gcongr
  have hsum : ∀ m, ∑ k ∈ Finset.range m, ℓ (u k) (u (k + 1)) ≤ ℓ (u 0) (u m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← hadd (u 0) (u m) (u (m + 1)) (hu (Nat.zero_le m))
        (hu (Nat.le_succ m))]
      gcongr
  calc d (Ψ a) (Ψ b) = d (Ψ (u 0)) (Ψ (u N)) := by rw [hu0, huN]
    _ ≤ ∑ k ∈ Finset.range N, d (Ψ (u k)) (Ψ (u (k + 1))) := hchain N
    _ ≤ ∑ k ∈ Finset.range N, ℓ (u k) (u (k + 1)) := Finset.sum_le_sum fun k _ => hstep k
    _ ≤ ℓ (u 0) (u N) := hsum N
    _ = ℓ a b := by rw [hu0, huN]

/-- **(Cp-3) over (Hv-2).** By (Hv-2) `D_t` is open and `Φ_t^* g = (e^{-t})² g` on it, and `Φ_t`
is `C¹` on `D_t`; (HD-2L′) gives each point of `D_t` a neighbourhood on which `Φ_t` is
`e^{-t}`-, hence `1`-Lipschitz for `d_g`. Pulled back by the continuous `σ`, these are
neighbourhoods in the parameter, and the chain lemma with `ℓ(x, y) = L (y - x)` gives
`d_g(Φ_t σ s₁, Φ_t σ s₂) ≤ L |s₁ - s₂|`. -/
theorem homothetyFlowCurveLipschitz_of_conformal (hconf : HomothetyFlowConformalStatement) :
    HomothetyFlowCurveLipschitzStatement := by
  intro n M _ _ _ _ g f hhess t ht σ L hD hσ hLip s₁ hs₁ s₂ hs₂
  obtain ⟨hopen, hconfD⟩ := hconf M g f hhess t ht
  set Φ := homothetyFlowMap g f t with hΦ
  have hlam : 0 < Real.exp (-t) := Real.exp_pos _
  have hexp : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hloc1 : ∀ p ∈ homothetyFlowDomain g f t, ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V,
      riemannianEDistOf (I := 𝓡 n) g (Φ x) (Φ y) ≤ riemannianEDistOf (I := 𝓡 n) g x y := by
    intro p hp
    obtain ⟨V, hV, hVlip⟩ := riemannianConformalLocalLipschitz' M g (Real.exp (-t)) hlam _ Φ
      hopen (homothetyFlowMap_contMDiffOn g f ht)
      (fun a ha => ⟨(hconfD a ha).1, fun v w => by rw [(hconfD a ha).2 v w, hexp]⟩) p hp
    refine ⟨V, hV, fun x hx y hy => (hVlip x hx y hy).trans ?_⟩
    calc ENNReal.ofReal (Real.exp (-t)) * riemannianEDistOf (I := 𝓡 n) g x y
        ≤ 1 * riemannianEDistOf (I := 𝓡 n) g x y := by
          gcongr
          rw [ENNReal.ofReal_le_one]
          exact Real.exp_le_one_iff.2 (by linarith)
      _ = _ := one_mul _
  set ℓ : ℝ → ℝ → ℝ≥0∞ := fun x y => ENNReal.ofReal (L * (y - x)) with hℓ
  have hadd : ∀ x y z : ℝ, x ≤ y → y ≤ z → ℓ x y + ℓ y z = ℓ x z := by
    intro x y z hxy hyz
    simp only [hℓ]
    rw [ENNReal.ofReal_mul' (sub_nonneg.2 hxy), ENNReal.ofReal_mul' (sub_nonneg.2 hyz),
      ENNReal.ofReal_mul' (by linarith), ← mul_add,
      ← ENNReal.ofReal_add (sub_nonneg.2 hxy) (sub_nonneg.2 hyz)]
    congr 2
    ring
  have key : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      riemannianEDistOf (I := 𝓡 n) g (Φ (σ a)) (Φ (σ b)) ≤ ENNReal.ofReal (L * |a - b|) := by
    intro a ha b hb hab
    have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha.1 hb.2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
    refine le_of_locally_additive_chain (riemannianEDistOf (I := 𝓡 n) g)
      (riemannianEDistOf_self g) (riemannianEDistOf_triangle g) hab (fun s => Φ (σ s)) ℓ
      hadd ?_
    intro s hs
    obtain ⟨V, hV, hVlip⟩ := hloc1 (σ s) (hD s (hsub hs))
    refine ⟨σ ⁻¹' V, ((hσ s (hsub hs)).mono hsub).preimage_mem_nhdsWithin hV, ?_⟩
    intro u hu v hv huI hvI huv
    calc riemannianEDistOf (I := 𝓡 n) g (Φ (σ u)) (Φ (σ v))
        ≤ riemannianEDistOf (I := 𝓡 n) g (σ u) (σ v) := hVlip _ hu _ hv
      _ ≤ ENNReal.ofReal (L * |u - v|) := hLip u (hsub huI) v (hsub hvI)
      _ = ℓ u v := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)]
  rcases le_total s₁ s₂ with h12 | h21
  · exact key s₁ hs₁ s₂ hs₂ h12
  · rw [riemannianEDistOf_comm, abs_sub_comm]
    exact key s₂ hs₂ s₁ hs₁ h21

/-- **(Cp-3) over (Cf-2) alone.** (Hv-2) follows from (Cf-1) `homothetyFlowDomainSmooth`
(PROVED, J514) and (Cf-2) `HomothetyFlowJacobiInnerStatement`
(`homothetyFlowConformal_of_children`). -/
theorem homothetyFlowCurveLipschitz_of_jacobiInner (hjac : HomothetyFlowJacobiInnerStatement) :
    HomothetyFlowCurveLipschitzStatement :=
  homothetyFlowCurveLipschitz_of_conformal
    (homothetyFlowConformal_of_children homothetyFlowDomainSmooth hjac)

/-- **(Sw-cap) `ConeRadialSweepCaptureStatement` over (Cf-2) alone.** (Cp-3) is
`homothetyFlowCurveLipschitz_of_jacobiInner`, and `coneRadialSweepCapture_of_lipChild` (J523)
supplies (Cf-1), (Cp-1) and (Cp-2). -/
theorem coneRadialSweepCapture_of_jacobiInner (hjac : HomothetyFlowJacobiInnerStatement) :
    ConeRadialSweepCaptureStatement :=
  coneRadialSweepCapture_of_lipChild (homothetyFlowCurveLipschitz_of_jacobiInner hjac)

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.IsometryDerivBoundsGen
import RicciFlow.Bamler.Structure.ConeLimitRadialWindowConvergence
import DifferentialGeometry.Analysis.Calculus.MapConvergence.DeterminantSign

/-! # Isometries with values in a compact set subconverge in `C^∞` to an isometry

Hamilton, *A compactness property for solutions of the Ricci flow* (1995), §4; used in
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 5800–5838 (the preimages
`θ_j = (ψ_j|)⁻¹ ∘ χ_j` near one point), with Bamler II, Theorem 9.31.

`exists_isometry_subseq_cInf`: in the setting of `isometryDerivBounds_of_mapsTo` (isometries
`f_k : (U, b_k) → (V, a_k)`, `a_k → m_a`, `b_k → m_b` in `C^∞`, compacta mapped into compacta),
for every open `U₀` with compact closure in `U` a subsequence `f_{ψ k}` converges in `C^∞` on
compacta of `U₀` to a smooth `F : U₀ → V` with `F^* m_a = m_b` and injective differential.
The derivative bounds are `isometryDerivBounds_of_mapsTo`; Arzelà–Ascoli is applied to the
coordinates (`exists_common_smooth_limits_of_bounds`); the isometry equation passes to the limit
by the `C¹` convergence of `f_k` and the `C⁰` convergence of `a_k`, `b_k`.
`exists_isometry_subseq_cInf_of_eq` is the same between `ℝⁿ` and `ℝᵈ` with `d = n`.

`exists_common_smooth_limits_of_bounds` lives in a Bamler module
(`ConeLimitRadialWindowConvergence.lean`); it is generic and could move to
`Analysis/Calculus/Compactness`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology
namespace RicciFlow.Analysis

/-- Local notation for `ℝⁿ` with its Euclidean structure. -/
local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- **Isometries with values in compacta subconverge in `C^∞` to an isometry.** Under the
hypotheses of `isometryDerivBounds_of_mapsTo`, for every open `U₀` with compact closure in `U`
there are a subsequence `ψ` and a smooth `F` on `U₀` such that every `f_{ψ k}` is smooth on `U₀`,
`f_{ψ k} → F` in `C^∞` on compacta of `U₀`, `F(U₀) ⊆ V`, `F^* m_a = m_b` on `U₀`, and `DF` is
injective on `U₀`. -/
theorem exists_isometry_subseq_cInf (n : ℕ) (U V U₀ : Set 𝔼[n]) (f : ℕ → 𝔼[n] → 𝔼[n])
    (a b : ℕ → 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ) (ma mb : 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ)
    (hU : IsOpen U) (hV : IsOpen V)
    (hma : ContDiffOn ℝ ∞ ma (V ×ˢ univ))
    (hposa : ∀ z ∈ V, ∀ v : 𝔼[n], v ≠ 0 → 0 < ma (z, v, v))
    (hmaB : ∀ z, ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ, ∀ v w, ma (z, v, w) = B v w)
    (hmb : ContDiffOn ℝ ∞ mb (U ×ˢ univ))
    (hposb : ∀ z ∈ U, ∀ v : 𝔼[n], v ≠ 0 → 0 < mb (z, v, v))
    (hmbB : ∀ z, ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ, ∀ v w, mb (z, v, w) = B v w)
    (haB : ∀ k z, ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ, ∀ v w, a k (z, v, w) = B v w)
    (hbB : ∀ k z, ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ, ∀ v w, b k (z, v, w) = B v w)
    (ha : ∀ K ⊆ V, IsCompact K → ∀ p : ℕ,
      MapCPConvergenceOn (K ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1)) p a ma)
    (hb : ∀ K ⊆ U, IsCompact K → ∀ p : ℕ,
      MapCPConvergenceOn (K ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1)) p b mb)
    (hasm : ∀ K ⊆ V, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, ∀ v w,
      ContDiffAt ℝ ∞ (a k) (z, v, w))
    (hbsm : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, ∀ v w,
      ContDiffAt ℝ ∞ (b k) (z, v, w))
    (hiso : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, ContDiffAt ℝ ∞ (f k) z ∧
      ∀ v w, b k (z, v, w) = a k (f k z, fderiv ℝ (f k) z v, fderiv ℝ (f k) z w))
    (hmaps : ∀ K ⊆ U, IsCompact K → ∃ K₂ ⊆ V, IsCompact K₂ ∧
      ∀ᶠ k in atTop, MapsTo (f k) K K₂)
    (hU₀ : IsOpen U₀) (hU₀c : IsCompact (closure U₀)) (hU₀U : closure U₀ ⊆ U) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ F : 𝔼[n] → 𝔼[n], ContDiffOn ℝ ∞ F U₀ ∧
      (∀ k, ContDiffOn ℝ ∞ (f (ψ k)) U₀) ∧
      MapCInfConvergenceOnCompacts U₀ (fun k => f (ψ k)) F ∧ MapsTo F U₀ V ∧
      (∀ z ∈ U₀, ∀ v w, mb (z, v, w) = ma (F z, fderiv ℝ F z v, fderiv ℝ F z w)) ∧
      ∀ z ∈ U₀, Function.Injective (fderiv ℝ F z) := by
  have hbd := isometryDerivBounds_of_mapsTo n U V f a b ma mb hU hV hma hposa hmaB hmb hposb
    hmbB haB hbB ha hb hasm hbsm hiso hmaps
  have hU₀U' : U₀ ⊆ U := subset_closure.trans hU₀U
  have hsm : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (f k) U₀ := by
    filter_upwards [hiso _ hU₀U hU₀c] with k hk z hz
    exact (hk z (subset_closure hz)).1.contDiffWithinAt
  -- Arzelà–Ascoli on the coordinates
  set P : Fin n → 𝔼[n] →L[ℝ] ℝ := fun i => EuclideanSpace.proj i with hPdef
  obtain ⟨φ, hφ, G, hG⟩ := RicciFlow.Bamler.Structure.exists_common_smooth_limits_of_bounds hU₀
    (fun i k z => P i (f k z))
    (fun i => hsm.mono fun k hk => (P i).contDiff.comp_contDiffOn hk)
    (fun i Q hQ hQU m => by
      obtain ⟨C, hC⟩ := hbd Q (hQU.trans hU₀U') hQ m
      refine ⟨‖P i‖ * C, ?_⟩
      filter_upwards [hC, hiso Q (hQU.trans hU₀U') hQ] with k hk hk' z hz
      calc ‖iteratedFDeriv ℝ m (fun z => P i (f k z)) z‖
          ≤ ‖P i‖ * ‖iteratedFDeriv ℝ m (f k) z‖ :=
            (P i).norm_iteratedFDeriv_comp_left (hk' z hz).1 (by exact_mod_cast le_top)
        _ ≤ ‖P i‖ * C := mul_le_mul_of_nonneg_left (hk z hz) (norm_nonneg _))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually hsm)
  set ψ : ℕ → ℕ := fun j => φ (j + N₀) with hψdef
  have hψ : StrictMono ψ := fun i j hij => hφ (by omega)
  have hψsm : ∀ k, ContDiffOn ℝ ∞ (f (ψ k)) U₀ := fun k => hN₀ _ (by omega)
  have hcomp : ∀ i, MapCInfConvergenceOnCompacts U₀ (fun k z => P i (f (ψ k) z)) (G i) :=
    fun i => (hG i).2.comp_tendsto_atTop (tendsto_add_atTop_nat N₀)
  have hpic : ∀ k, ContDiffOn ℝ ∞ (fun z (i : Fin n) => P i (f (ψ k) z)) U₀ := fun k =>
    contDiffOn_pi.2 fun i => (P i).contDiff.comp_contDiffOn (hψsm k)
  have hGc : ContDiffOn ℝ ∞ (fun z (i : Fin n) => G i z) U₀ :=
    contDiffOn_pi.2 fun i => (hG i).1
  have hpi := mapCInfConvergence_pi hU₀ hcomp
    (fun i k => (P i).contDiff.comp_contDiffOn (hψsm k)) (fun i => (hG i).1)
  set L : (Fin n → ℝ) →L[ℝ] 𝔼[n] :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) ≃L[ℝ] 𝔼[n]).toContinuousLinearMap
    with hLdef
  have hL := mapCInfConvergence_clm hU₀ L hpi hpic hGc
  set F : 𝔼[n] → 𝔼[n] := fun z => L (fun i => G i z) with hFdef
  have hLf : ∀ k z, L (fun i => P i (f (ψ k) z)) = f (ψ k) z := fun k z => by
    ext i
    simp [hLdef, hPdef]
  have hconv : MapCInfConvergenceOnCompacts U₀ (fun k => f (ψ k)) F := by
    simpa only [hLf] using hL
  have hFc : ContDiffOn ℝ ∞ F U₀ := L.contDiff.comp_contDiffOn hGc
  -- values
  have hFV : MapsTo F U₀ V := by
    intro z hz
    obtain ⟨K₂, hK₂V, hK₂, hev⟩ :=
      hmaps {z} (singleton_subset_iff.2 (hU₀U' hz)) isCompact_singleton
    exact hK₂V (hK₂.isClosed.mem_of_tendsto (tendsto_of_cInf hconv hz)
      ((hψ.tendsto_atTop.eventually hev).mono fun k hk => hk rfl))
  -- the isometry equation in the limit
  have hid : ∀ z ∈ U₀, ∀ v w, mb (z, v, w) = ma (F z, fderiv ℝ F z v, fderiv ℝ F z w) := by
    intro z hz
    have hz1 : ({z} : Set 𝔼[n]) ⊆ U := singleton_subset_iff.2 (hU₀U' hz)
    obtain ⟨K₂, hK₂V, hK₂, hev⟩ := hmaps {z} hz1 isCompact_singleton
    obtain ⟨C₁, hC₁⟩ := hbd {z} hz1 isCompact_singleton 1
    set ρ : ℝ := 1 / (|C₁| + 1) with hρ
    have hρpos : 0 < ρ := by positivity
    have hρ1 : ρ ≤ 1 := by
      rw [hρ, div_le_one (by positivity)]
      linarith [abs_nonneg C₁]
    have hC₁ρ : |C₁| * ρ ≤ 1 := by
      rw [hρ, mul_one_div, div_le_one (by positivity)]
      linarith
    have hFd : DifferentiableAt ℝ F z :=
      (hFc.contDiffAt (hU₀.mem_nhds hz)).differentiableAt (by simp)
    have hDf : Tendsto (fun k => fderiv ℝ (f (ψ k)) z) atTop (𝓝 (fderiv ℝ F z)) :=
      DifferentialGeometry.Analysis.tendsto_fderiv_of_mapCPConvergenceOn
        (hconv {z} isCompact_singleton (singleton_subset_iff.2 hz) 1) rfl hFd
        (Eventually.of_forall fun k =>
          ((hψsm k).contDiffAt (hU₀.mem_nhds hz)).differentiableAt (by simp))
    have hDv : ∀ v, Tendsto (fun k => fderiv ℝ (f (ψ k)) z v) atTop
        (𝓝 (fderiv ℝ F z v)) := fun v =>
      ((ContinuousLinearMap.apply ℝ 𝔼[n] v).continuous.tendsto _).comp hDf
    have hsmall : ∀ v w : 𝔼[n], ‖v‖ ≤ ρ → ‖w‖ ≤ ρ →
        mb (z, v, w) = ma (F z, fderiv ℝ F z v, fderiv ℝ F z w) := by
      intro v w hv hw
      have hvB : v ∈ closedBall (0 : 𝔼[n]) 1 := mem_closedBall_zero_iff.2 (hv.trans hρ1)
      have hwB : w ∈ closedBall (0 : 𝔼[n]) 1 := mem_closedBall_zero_iff.2 (hw.trans hρ1)
      have hL1 : Tendsto (fun k => b (ψ k) (z, v, w)) atTop (𝓝 (mb (z, v, w))) :=
        (tendstoUniformlyOn_of_cPConvergence
          ((hb {z} hz1 isCompact_singleton 0).comp_subseq hψ)).tendsto_at ⟨rfl, hvB, hwB⟩
      set y : ℕ → 𝔼[n] × 𝔼[n] × 𝔼[n] := fun k =>
        (f (ψ k) z, fderiv ℝ (f (ψ k)) z v, fderiv ℝ (f (ψ k)) z w) with hydef
      have hy : Tendsto y atTop (𝓝 (F z, fderiv ℝ F z v, fderiv ℝ F z w)) :=
        (tendsto_of_cInf hconv hz).prodMk_nhds ((hDv v).prodMk_nhds (hDv w))
      have hnorm : ∀ u : 𝔼[n], ‖u‖ ≤ ρ → ∀ᶠ k in atTop,
          fderiv ℝ (f (ψ k)) z u ∈ closedBall (0 : 𝔼[n]) 1 := by
        intro u hu
        filter_upwards [hψ.tendsto_atTop.eventually hC₁] with k hk
        have h1 : ‖fderiv ℝ (f (ψ k)) z‖ ≤ |C₁| := by
          rw [← norm_iteratedFDeriv_one]
          exact (hk z rfl).trans (le_abs_self _)
        rw [mem_closedBall_zero_iff]
        calc ‖fderiv ℝ (f (ψ k)) z u‖ ≤ ‖fderiv ℝ (f (ψ k)) z‖ * ‖u‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ |C₁| * ρ := mul_le_mul h1 hu (norm_nonneg _) (abs_nonneg _)
          _ ≤ 1 := hC₁ρ
      have hmem : ∀ᶠ k in atTop, y k ∈ K₂ ×ˢ (closedBall (0 : 𝔼[n]) 1 ×ˢ closedBall 0 1) := by
        filter_upwards [hψ.tendsto_atTop.eventually hev, hnorm v hv, hnorm w hw]
          with k hk hkv hkw
        exact ⟨hk rfl, hkv, hkw⟩
      have hcw : ContinuousWithinAt ma (K₂ ×ˢ (closedBall (0 : 𝔼[n]) 1 ×ˢ closedBall 0 1))
          (F z, fderiv ℝ F z v, fderiv ℝ F z w) :=
        ((hma.contDiffAt ((hV.prod isOpen_univ).mem_nhds ⟨hFV hz, trivial⟩)).continuousAt
          ).continuousWithinAt
      have hR1 : Tendsto (fun k => a (ψ k) (y k)) atTop
          (𝓝 (ma (F z, fderiv ℝ F z v, fderiv ℝ F z w))) :=
        (tendstoUniformlyOn_of_cPConvergence
          ((ha K₂ hK₂V hK₂ 0).comp_subseq hψ)).tendsto_comp hcw
          (tendsto_nhdsWithin_iff.2 ⟨hy, hmem⟩)
      have heq : ∀ᶠ k in atTop, b (ψ k) (z, v, w) = a (ψ k) (y k) := by
        filter_upwards [hψ.tendsto_atTop.eventually (hiso {z} hz1 isCompact_singleton)]
          with k hk
        exact (hk z rfl).2 v w
      exact tendsto_nhds_unique (hL1.congr' heq) hR1
    intro v w
    obtain ⟨Bb, hBb⟩ := hmbB z
    obtain ⟨Ba, hBa⟩ := hmaB (F z)
    have hscale : ∀ u : 𝔼[n], ‖(ρ / (‖u‖ + 1)) • u‖ ≤ ρ := fun u => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg u]
    have h := hsmall _ _ (hscale v) (hscale w)
    rw [hBb, hBa] at h
    simp only [map_smul, smul_apply, smul_eq_mul] at h
    have hsv : ρ / (‖v‖ + 1) ≠ 0 := by positivity
    have hsw : ρ / (‖w‖ + 1) ≠ 0 := by positivity
    rw [hBb, hBa]
    exact mul_left_cancel₀ hsw (mul_left_cancel₀ hsv (by linarith))
  refine ⟨ψ, hψ, F, hFc, hψsm, hconv, hFV, hid, fun z hz => ?_⟩
  refine (injective_iff_map_eq_zero (fderiv ℝ F z)).2 fun u hu => ?_
  by_contra hne
  have h := hposb z (hU₀U' hz) u hne
  obtain ⟨Ba, hBa⟩ := hmaB (F z)
  rw [hid z hz u u, hu, hBa] at h
  simp at h

/-- `exists_isometry_subseq_cInf` between `ℝⁿ` and `ℝᵈ` with `d = n`. -/
theorem exists_isometry_subseq_cInf_of_eq (n d : ℕ) (hd : d = n) (U U₀ : Set 𝔼[n])
    (V : Set 𝔼[d]) (f : ℕ → 𝔼[n] → 𝔼[d])
    (a : ℕ → 𝔼[d] × 𝔼[d] × 𝔼[d] → ℝ) (b : ℕ → 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ)
    (ma : 𝔼[d] × 𝔼[d] × 𝔼[d] → ℝ) (mb : 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ)
    (hU : IsOpen U) (hV : IsOpen V)
    (hma : ContDiffOn ℝ ∞ ma (V ×ˢ univ))
    (hposa : ∀ z ∈ V, ∀ v : 𝔼[d], v ≠ 0 → 0 < ma (z, v, v))
    (hmaB : ∀ z, ∃ B : 𝔼[d] →L[ℝ] 𝔼[d] →L[ℝ] ℝ, ∀ v w, ma (z, v, w) = B v w)
    (hmb : ContDiffOn ℝ ∞ mb (U ×ˢ univ))
    (hposb : ∀ z ∈ U, ∀ v : 𝔼[n], v ≠ 0 → 0 < mb (z, v, v))
    (hmbB : ∀ z, ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ, ∀ v w, mb (z, v, w) = B v w)
    (haB : ∀ k z, ∃ B : 𝔼[d] →L[ℝ] 𝔼[d] →L[ℝ] ℝ, ∀ v w, a k (z, v, w) = B v w)
    (hbB : ∀ k z, ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ, ∀ v w, b k (z, v, w) = B v w)
    (ha : ∀ K ⊆ V, IsCompact K → ∀ p : ℕ,
      MapCPConvergenceOn (K ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1)) p a ma)
    (hb : ∀ K ⊆ U, IsCompact K → ∀ p : ℕ,
      MapCPConvergenceOn (K ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1)) p b mb)
    (hasm : ∀ K ⊆ V, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, ∀ v w,
      ContDiffAt ℝ ∞ (a k) (z, v, w))
    (hbsm : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, ∀ v w,
      ContDiffAt ℝ ∞ (b k) (z, v, w))
    (hiso : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, ContDiffAt ℝ ∞ (f k) z ∧
      ∀ v w, b k (z, v, w) = a k (f k z, fderiv ℝ (f k) z v, fderiv ℝ (f k) z w))
    (hmaps : ∀ K ⊆ U, IsCompact K → ∃ K₂ ⊆ V, IsCompact K₂ ∧
      ∀ᶠ k in atTop, MapsTo (f k) K K₂)
    (hU₀ : IsOpen U₀) (hU₀c : IsCompact (closure U₀)) (hU₀U : closure U₀ ⊆ U) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ F : 𝔼[n] → 𝔼[d], ContDiffOn ℝ ∞ F U₀ ∧
      (∀ k, ContDiffOn ℝ ∞ (f (ψ k)) U₀) ∧
      MapCInfConvergenceOnCompacts U₀ (fun k => f (ψ k)) F ∧ MapsTo F U₀ V ∧
      (∀ z ∈ U₀, ∀ v w, mb (z, v, w) = ma (F z, fderiv ℝ F z v, fderiv ℝ F z w)) ∧
      ∀ z ∈ U₀, Function.Injective (fderiv ℝ F z) := by
  subst hd
  exact exists_isometry_subseq_cInf _ U V U₀ f a b ma mb hU hV hma hposa hmaB hmb hposb hmbB
    haB hbB ha hb hasm hbsm hiso hmaps hU₀ hU₀c hU₀U

end RicciFlow.Analysis

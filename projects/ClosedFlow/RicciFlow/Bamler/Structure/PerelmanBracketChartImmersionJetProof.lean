/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.PerelmanBracketChartC2TendstoProof

/-! # (c0) and (c2) of the `C²` chart convergence of the Perelman bracket

Two generic children of `perelmanBracketChartC2Tendsto_of_children`
(`PerelmanBracketChartC2TendstoProof.lean`), proved here:

* `perelmanBracketChartLocalImmersion : PerelmanBracketChartLocalImmersionStatement E` (c0):
  on `U' = interior K ∩ c'.target ∩ c'⁻¹ ⁻¹' U` the chart inverse is a smooth immersion, and the
  `C⁰` part of the slice convergence makes `ψₖ ∘ c'⁻¹` an immersion there for large `k` (the limit
  form `g(dc'⁻¹ v, dc'⁻¹ v)` is `≥ λ > 0` on the compact `K × S¹`);
* `perelmanBracketChartJetTendsto : PerelmanBracketChartJetTendstoStatement E` (c2), through
  (c2a) `tendsto_jet2_of_mapCPConvergenceOn_at` (pointwise `C²` convergence gives `jet2`
  convergence) and (c2b) `mapCPConvergenceOn_coefficientGram_of_slice` (entrywise affine slice
  and matrix assembly).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u uE

namespace RicciFlow.Bamler.Structure

/-! ## Generic convergence facts -/

section Generic

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- `C^p` convergence only sees the tail of the sequence. -/
theorem mapCPConvergenceOn_add_iff {K : Set V} {p : ℕ} {Φ : ℕ → V → F} {Φ₀ : V → F} (j : ℕ) :
    MapCPConvergenceOn K p (fun k => Φ (k + j)) Φ₀ ↔ MapCPConvergenceOn K p Φ Φ₀ := by
  constructor
  · intro h ε hε
    obtain ⟨k0, hk0⟩ := h ε hε
    refine ⟨k0 + j, fun k hk r hr x hx => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, k = i + j := ⟨k - j, by omega⟩
    exact hk0 i (by omega) r hr x hx
  · intro h ε hε
    obtain ⟨k0, hk0⟩ := h ε hε
    exact ⟨k0, fun k hk r hr x hx => hk0 (k + j) (by omega) r hr x hx⟩

/-- `C^p` convergence transported along pointwise equal maps. -/
theorem mapCPConvergenceOn_of_forall_eq {K : Set V} {p : ℕ} {Φ Ψ : ℕ → V → F} {Φ₀ Ψ₀ : V → F}
    (h : MapCPConvergenceOn K p Φ Φ₀) (hΦ : ∀ k x, Φ k x = Ψ k x) (h₀ : ∀ x, Φ₀ x = Ψ₀ x) :
    MapCPConvergenceOn K p Ψ Ψ₀ := by
  obtain rfl : Φ = Ψ := funext fun k => funext (hΦ k)
  obtain rfl : Φ₀ = Ψ₀ := funext h₀
  exact h

/-- **(c2a)** `C²` convergence at a point `w ∈ K`, with the maps eventually `C²` at `w` and the
limit `C²` at `w`, gives convergence of the `2`-jets at `w`. -/
theorem tendsto_jet2_of_mapCPConvergenceOn_at {K : Set V} {w : V} (hw : w ∈ K)
    {Φ : ℕ → V → F} {Φ₀ : V → F} (h : MapCPConvergenceOn K 2 Φ Φ₀)
    (hΦ : ∀ᶠ k in atTop, ContDiffAt ℝ 2 (Φ k) w) (hΦ₀ : ContDiffAt ℝ 2 Φ₀ w) :
    Tendsto (fun k => jet2 (Φ k) w) atTop (𝓝 (jet2 Φ₀ w)) := by
  have key : ∀ k, ContDiffAt ℝ 2 (Φ k) w →
      ‖Φ k w - Φ₀ w‖ = mapDerivNorm 0 (Φ k) Φ₀ w ∧
      ‖fderiv ℝ (Φ k) w - fderiv ℝ Φ₀ w‖ = mapDerivNorm 1 (Φ k) Φ₀ w ∧
      ‖fderiv ℝ (fderiv ℝ (Φ k)) w - fderiv ℝ (fderiv ℝ Φ₀) w‖ =
        mapDerivNorm 2 (Φ k) Φ₀ w := by
    intro k hk
    have hev : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ (Φ k) y ∧ DifferentiableAt ℝ Φ₀ y := by
      filter_upwards [hk.eventually (by simp), hΦ₀.eventually (by simp)] with y h1 h2
      exact ⟨h1.differentiableAt (by simp), h2.differentiableAt (by simp)⟩
    have hfd : fderiv ℝ (fun y => Φ k y - Φ₀ y) =ᶠ[𝓝 w]
        fun y => fderiv ℝ (Φ k) y - fderiv ℝ Φ₀ y := by
      filter_upwards [hev] with y hy
      exact fderiv_fun_sub hy.1 hy.2
    have h2k : DifferentiableAt ℝ (fderiv ℝ (Φ k)) w :=
      (hk.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have h20 : DifferentiableAt ℝ (fderiv ℝ Φ₀) w :=
      (hΦ₀.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    refine ⟨by simp only [mapDerivNorm, norm_iteratedFDeriv_zero], ?_, ?_⟩
    · rw [mapDerivNorm, norm_iteratedFDeriv_one,
        fderiv_fun_sub hev.self_of_nhds.1 hev.self_of_nhds.2]
    · have h1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fun y => Φ k y - Φ₀ y) (x := w)
        (n := 1)
      rw [norm_iteratedFDeriv_one, hfd.fderiv_eq, fderiv_fun_sub h2k h20] at h1
      exact h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k0, hk0⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨k1, hk1⟩ := eventually_atTop.mp hΦ
  refine ⟨max k0 k1, fun k hk => ?_⟩
  obtain ⟨e0, e1, e2⟩ := key k (hk1 k (le_of_max_le_right hk))
  have hb : ∀ r ≤ 2, mapDerivNorm r (Φ k) Φ₀ w ≤ ε / 2 := fun r hr =>
    hk0 k (le_of_max_le_left hk) r hr w hw
  have hlt : ε / 2 < ε := half_lt_self hε
  simp only [jet2]
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
  simp only [dist_eq_norm]
  exact ⟨(e0.trans_le (hb 0 (by norm_num))).trans_lt hlt,
    (e1.trans_le (hb 1 (by norm_num))).trans_lt hlt, (e2.trans_le (hb 2 le_rfl)).trans_lt hlt⟩

/-- A continuous linear map that kills no unit vector is injective. -/
theorem injective_of_forall_norm_eq_one_ne_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] (L : V →L[ℝ] W) (h : ∀ u : V, ‖u‖ = 1 → L u ≠ 0) :
    Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  refine h (‖v‖⁻¹ • v) ?_ ?_
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  · rw [map_smul, hv, smul_zero]

end Generic

/-- **(c2b)** Joint `C^p` convergence of `(z, v, w) ↦ Bₖ(z)(v, w)` on `S × B₁ × B₁`, with `Bₖ`
eventually and the limit `C^p` on an open `W`, gives `C^p` convergence at a point `z₀ ∈ S ∩ W`
of the coefficient matrices in the basis `chartModelBasis V`. -/
theorem mapCPConvergenceOn_coefficientGram_of_slice {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S W : Set V} (hW : IsOpen W) {z₀ : V}
    (hz₀S : z₀ ∈ S) (hz₀W : z₀ ∈ W) {p : ℕ} (B : ℕ → V → V →L[ℝ] V →L[ℝ] ℝ)
    (B₀ : V → V →L[ℝ] V →L[ℝ] ℝ) (hB : ∀ᶠ k in atTop, ContDiffOn ℝ p (B k) W)
    (hB₀ : ContDiffOn ℝ p B₀ W)
    (h : MapCPConvergenceOn (S ×ˢ (Metric.closedBall (0 : V) 1 ×ˢ Metric.closedBall (0 : V) 1))
      p (fun k q => B k q.1 q.2.1 q.2.2) (fun q => B₀ q.1 q.2.1 q.2.2)) :
    MapCPConvergenceOn {z₀} p (fun k => coefficientGram (B k)) (coefficientGram B₀) := by
  obtain ⟨j, hj⟩ := eventually_atTop.mp hB
  refine (mapCPConvergenceOn_add_iff j).mp ?_
  have hsh := (mapCPConvergenceOn_add_iff j).mpr h
  have hBj : ∀ k, ContDiffOn ℝ p (B (k + j)) W := fun k => hj _ (Nat.le_add_left j k)
  obtain ⟨u, hu, hbu⟩ : ∃ u : Fin (Module.finrank ℝ V) → V, (∀ l, ‖u l‖ = 1) ∧
      ∀ l, chartModelBasis V l = ‖chartModelBasis V l‖ • u l := by
    have hbn : ∀ l, ‖chartModelBasis V l‖ ≠ 0 := fun l =>
      norm_ne_zero_iff.mpr ((chartModelBasis V).ne_zero l)
    refine ⟨fun l => ‖chartModelBasis V l‖⁻¹ • chartModelBasis V l, fun l => ?_, fun l => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hbn l)]
    · rw [smul_inv_smul₀ (hbn l)]
  let O : Set (V × V × V) := W ×ˢ univ
  have hO : IsOpen O := hW.prod isOpen_univ
  have hFc : ∀ C : V → V →L[ℝ] V →L[ℝ] ℝ, ContDiffOn ℝ p C W →
      ContDiffOn ℝ p (fun q : V × V × V => C q.1 q.2.1 q.2.2) O := fun C hC =>
    ((hC.comp contDiff_fst.contDiffOn fun q hq => hq.1).clm_apply
      (contDiff_fst.comp contDiff_snd).contDiffOn).clm_apply
      (contDiff_snd.comp contDiff_snd).contDiffOn
  have hentry : ∀ C : V → V →L[ℝ] V →L[ℝ] ℝ, ContDiffOn ℝ p C W → ∀ l m,
      ContDiffOn ℝ p (fun y => C y (chartModelBasis V l) (chartModelBasis V m)) W :=
    fun C hC l m => (hC.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hz₀ : ({z₀} : Set V) ⊆ W := singleton_subset_iff.mpr hz₀W
  have hlm : ∀ l m, MapCPConvergenceOn {z₀} p
      (fun k y => B (k + j) y (chartModelBasis V l) (chartModelBasis V m))
      (fun y => B₀ y (chartModelBasis V l) (chartModelBasis V m)) := by
    intro l m
    let Λ : V →L[ℝ] V × V × V := ContinuousLinearMap.inl ℝ V (V × V)
    let a : V × V × V := (0, u l, u m)
    have hpt : ∀ y, Λ y + a = (y, u l, u m) := fun y => by simp [Λ, a]
    have hΛa : ∀ y ∈ W, Λ y + a ∈ O := fun y hy => by
      rw [hpt]
      exact ⟨hy, mem_univ _⟩
    have hD : ∀ y ∈ ({z₀} : Set V), Λ y + a ∈
        (S ×ˢ (Metric.closedBall (0 : V) 1 ×ˢ Metric.closedBall (0 : V) 1)) ∩ O := by
      intro y hy
      rw [mem_singleton_iff.mp hy, hpt]
      exact ⟨⟨hz₀S, mem_closedBall_zero_iff.mpr (hu l).le,
        mem_closedBall_zero_iff.mpr (hu m).le⟩, hz₀W, mem_univ _⟩
    have hsl := ChartScalar.mapCPConvergenceOn_affine_slice hO (fun k => hFc _ (hBj k))
      (hFc _ hB₀) Λ (ContinuousLinearMap.norm_inl_le_one ℝ V (V × V)) a hD hsh
    have hfi : ∀ C : V → V →L[ℝ] V →L[ℝ] ℝ, ContDiffOn ℝ p C W →
        ContDiffOn ℝ p (fun y => (fun q : V × V × V => C q.1 q.2.1 q.2.2) (Λ y + a)) W :=
      fun C hC => (hFc C hC).comp (Λ.contDiff.add contDiff_const).contDiffOn hΛa
    have hsc := ChartScalar.mapCPConvergenceOn_comp_clm hW hz₀ (fun k => hfi _ (hBj k))
      (hfi _ hB₀) ((‖chartModelBasis V l‖ * ‖chartModelBasis V m‖) • ContinuousLinearMap.id ℝ ℝ)
      hsl
    have e : ∀ (C : V → V →L[ℝ] V →L[ℝ] ℝ) (y : V),
        ((‖chartModelBasis V l‖ * ‖chartModelBasis V m‖) • ContinuousLinearMap.id ℝ ℝ)
          ((fun q : V × V × V => C q.1 q.2.1 q.2.2) (Λ y + a)) =
          C y (chartModelBasis V l) (chartModelBasis V m) := by
      intro C y
      simp only [hpt]
      conv_rhs => rw [hbu l, hbu m]
      simp only [map_smul, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul]
      ring
    exact mapCPConvergenceOn_of_forall_eq hsc (fun k y => e (B (k + j)) y) (fun y => e B₀ y)
  have hrow : ∀ l, MapCPConvergenceOn {z₀} p
      (fun k y m => B (k + j) y (chartModelBasis V l) (chartModelBasis V m))
      (fun y m => B₀ y (chartModelBasis V l) (chartModelBasis V m)) := fun l =>
    ChartScalar.mapCPConvergenceOn_pi hW hz₀ (hlm l) (fun m k => hentry _ (hBj k) l m)
      (fun m => hentry _ hB₀ l m)
  exact ChartScalar.mapCPConvergenceOn_pi hW hz₀ hrow
    (fun l k => contDiffOn_pi.mpr fun m => hentry _ (hBj k) l m)
    (fun l => contDiffOn_pi.mpr fun m => hentry _ hB₀ l m)

/-- The differential of the inverse of an atlas chart is injective. -/
theorem mfderiv_atlas_symm_injective {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ c.target) : Function.Injective (mfderiv (𝓡 d) (𝓡 d) c.symm z) := by
  have hm := IsManifold.subset_maximalAtlas (I := 𝓡 d) (n := ∞) hc
  have hs : MDifferentiableAt (𝓡 d) (𝓡 d) c.symm z :=
    (contMDiffAt_symm_of_mem_maximalAtlas hm hz).mdifferentiableAt (by simp)
  have hc' : MDifferentiableAt (𝓡 d) (𝓡 d) c (c.symm z) :=
    (contMDiffAt_of_mem_maximalAtlas hm (c.map_target hz)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp z hc' hs
  have hid : mfderiv (𝓡 d) (𝓡 d) (c ∘ c.symm) z = mfderiv (𝓡 d) (𝓡 d) id z :=
    Filter.EventuallyEq.mfderiv_eq ((c.eventually_right_inverse hz).mono fun y hy => hy)
  have key : ∀ v, mfderiv (𝓡 d) (𝓡 d) c (c.symm z) (mfderiv (𝓡 d) (𝓡 d) c.symm z v) = v := by
    intro v
    have h := congrArg (fun T => T v) hcomp
    rw [hid, mfderiv_id] at h
    exact h.symm
  intro v w hvw
  rw [← key v, ← key w, hvw]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## (c0) -/

/-- **(c0) `PerelmanBracketChartLocalImmersionStatement`**, proved. -/
theorem perelmanBracketChartLocalImmersion :
    PerelmanBracketChartLocalImmersionStatement.{u} E := by
  intro d N _ _ _ _ M _ _ _ _ g gk ψ c' K U p hd hc' hp hK hKt hKn hU hpU hψ hg
  have hm := IsManifold.subset_maximalAtlas (I := 𝓡 d) (n := ∞) hc'
  have hcs : ContMDiffOn (𝓡 d) (𝓡 d) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hm
  have hcp : c'.symm (c' p) = p := c'.left_inv hp
  have hinj : ∀ y ∈ c'.target, Function.Injective (mfderiv (𝓡 d) (𝓡 d) c'.symm y) :=
    fun y hy => mfderiv_atlas_symm_injective hc' hy
  have hB₀ : ContinuousOn (Geometry.pullbackMetricCoefficients g c'.symm) c'.target :=
    (Geometry.contDiffOn_pullback_metric_coefficients g c'.open_target hcs).continuousOn
  obtain ⟨lam, hlam, hlamle⟩ : ∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ K,
      ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        lam ≤ Geometry.pullbackMetricCoefficients g c'.symm z v v := by
    rcases (K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).eq_empty_or_nonempty
      with hE | hne
    · refine ⟨1, one_pos, fun z hz v hv => ?_⟩
      have hmem : (z, v) ∈ K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
        ⟨hz, mem_sphere_zero_iff_norm.mpr hv⟩
      rw [hE] at hmem
      simp at hmem
    · have hcont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          Geometry.pullbackMetricCoefficients g c'.symm q.1 q.2 q.2)
          (K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
        ((hB₀.comp continuousOn_fst fun q hq => hKt hq.1).clm_apply continuousOn_snd).clm_apply
          continuousOn_snd
      obtain ⟨q, hq, hmin⟩ := (hK.prod (isCompact_sphere _ _)).exists_isMinOn hne hcont
      have hq2 : q.2 ≠ 0 := fun h0 => by
        have h1 := mem_sphere_zero_iff_norm.mp hq.2
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      refine ⟨_, Geometry.pullbackMetricCoefficients_pos g (hinj q.1 (hKt hq.1)) hq2,
        fun z hz v hv => ?_⟩
      exact isMinOn_iff.mp hmin (z, v) ⟨hz, mem_sphere_zero_iff_norm.mpr hv⟩
  obtain ⟨k0, hk0⟩ := hg (lam / 2) (half_pos hlam)
  refine ⟨interior K ∩ (c'.target ∩ c'.symm ⁻¹' U),
    isOpen_interior.inter (c'.isOpen_inter_preimage_symm hU),
    ⟨mem_interior_iff_mem_nhds.mpr hKn, c'.map_source hp, by rw [mem_preimage, hcp]; exact hpU⟩,
    hcs.mono fun y hy => hy.2.1, fun y hy => hinj y hy.2.1, ?_⟩
  filter_upwards [hψ, eventually_ge_atTop k0] with k hk hkk
  refine ⟨hk.comp (hcs.mono fun y hy => hy.2.1) fun y hy => hy.2.2, fun y hy => ?_⟩
  have hyK : y ∈ K := interior_subset hy.1
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] TangentSpace 𝓘(ℝ, E) ((ψ k ∘ c'.symm) y) :=
    mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ k ∘ c'.symm) y
  refine injective_of_forall_norm_eq_one_ne_zero L fun v hv hLv => ?_
  have hb := hk0 k hkk 0 (Nat.zero_le _) (y, v, v)
    ⟨hyK, mem_closedBall_zero_iff.mpr hv.le, mem_closedBall_zero_iff.mpr hv.le⟩
  have h0 : rowSliceMetricCoord (gk k) (ψ k) c' (y, v, v) = 0 := by
    change (gk k).inner ((ψ k ∘ c'.symm) y) (L v) (L v) = 0
    rw [hLv]
    simp
  have h2 : ‖rowSliceMetricCoord (gk k) (ψ k) c' (y, v, v) - sliceMetricCoord g c' (y, v, v)‖ ≤
      lam / 2 := by
    simpa only [mapDerivNorm, norm_iteratedFDeriv_zero] using hb
  rw [h0, zero_sub, norm_neg, Real.norm_eq_abs] at h2
  have h1 : lam ≤ sliceMetricCoord g c' (y, v, v) := hlamle y hyK v hv
  have h3 := le_abs_self (sliceMetricCoord g c' (y, v, v))
  linarith

/-! ## (c2) -/

/-- **(c2) `PerelmanBracketChartJetTendstoStatement`**, proved from (c2a) and (c2b). -/
theorem perelmanBracketChartJetTendsto : PerelmanBracketChartJetTendstoStatement.{u} E := by
  intro d N _ _ _ _ M _ _ _ _ g f gk fk ψ c' K U p hd hc' hp hK hKt hKn hU hpU hψ hf hfk hg hfc
  have hm := IsManifold.subset_maximalAtlas (I := 𝓡 d) (n := ∞) hc'
  have hcs : ContMDiffOn (𝓡 d) (𝓡 d) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hm
  have hz₀t : c' p ∈ c'.target := c'.map_source hp
  have hcp : c'.symm (c' p) = p := c'.left_inv hp
  have hz₀K : c' p ∈ K := mem_of_mem_nhds hKn
  have hWo : IsOpen (c'.target ∩ c'.symm ⁻¹' U) := c'.isOpen_inter_preimage_symm hU
  have hz₀W : c' p ∈ c'.target ∩ c'.symm ⁻¹' U :=
    ⟨hz₀t, by rw [mem_preimage, hcp]; exact hpU⟩
  have hcomp : ∀ k, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (ψ k) U →
      ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (ψ k ∘ c'.symm) (c'.target ∩ c'.symm ⁻¹' U) :=
    fun k hk => hk.comp (hcs.mono inter_subset_left) fun y hy => hy.2
  have hBk : ∀ k, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (ψ k) U → ContDiffOn ℝ ∞
      (Geometry.pullbackMetricCoefficients (gk k) (ψ k ∘ c'.symm))
      (c'.target ∩ c'.symm ⁻¹' U) := fun k hk =>
    Geometry.contDiffOn_pullback_metric_coefficients (gk k) hWo (hcomp k hk)
  have hB₀ : ContDiffOn ℝ ∞ (Geometry.pullbackMetricCoefficients g c'.symm) c'.target :=
    Geometry.contDiffOn_pullback_metric_coefficients g c'.open_target hcs
  have hcoef := mapCPConvergenceOn_coefficientGram_of_slice hWo hz₀K hz₀W (p := 2)
    (fun k => Geometry.pullbackMetricCoefficients (gk k) (ψ k ∘ c'.symm))
    (Geometry.pullbackMetricCoefficients g c'.symm)
    (by
      filter_upwards [hψ] with k hk
      exact (hBk k hk).of_le (by simp))
    ((hB₀.mono inter_subset_left).of_le (by simp)) hg
  refine Tendsto.prodMk_nhds
    (tendsto_jet2_of_mapCPConvergenceOn_at (mem_singleton _) hcoef ?_ ?_)
    (tendsto_jet2_of_mapCPConvergenceOn_at hz₀K hfc ?_ ?_)
  · filter_upwards [hψ] with k hk
    exact (coefficientGramCLM (EuclideanSpace ℝ (Fin d))).contDiff.comp_contDiffAt _
      (((hBk k hk).contDiffAt (hWo.mem_nhds hz₀W)).of_le (by simp))
  · exact (coefficientGramCLM (EuclideanSpace ℝ (Fin d))).contDiff.comp_contDiffAt _
      ((hB₀.contDiffAt (c'.open_target.mem_nhds hz₀t)).of_le (by simp))
  · filter_upwards [hψ, hfk] with k hk hfk'
    have h1 : ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (ψ k ∘ c'.symm) (c' p) :=
      (hcomp k hk).contMDiffAt (hWo.mem_nhds hz₀W)
    have h2 := hfk'.comp_of_eq h1 (by simp only [Function.comp_apply, hcp])
    exact (contMDiffAt_iff_contDiffAt.mp h2).of_le (by simp)
  · have h2 := hf.comp_of_eq (hcs.contMDiffAt (c'.open_target.mem_nhds hz₀t)) hcp
    exact (contMDiffAt_iff_contDiffAt.mp h2).of_le (by simp)

end RicciFlow.Bamler.Structure

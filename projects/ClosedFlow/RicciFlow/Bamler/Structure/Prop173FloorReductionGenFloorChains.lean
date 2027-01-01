/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FrontierGen
import RicciFlow.Bamler.Structure.PotentialRadiusPointPicking
import RicciFlow.Geometry.Metric.ExplicitPathLength

/-! # Short chains for the intrinsic path distance of a subset

Bamler III, arXiv:2009.03243v2, `Cl_r_pp_point_picking` on a fiber `y(t, ·)⁻¹(a)` whose
intrinsic distance is the path distance `subsetPathEDist` (infimum of lengths of `C¹` curves
inside the fiber). A curve of length `< D R` inside the subset is cut by arclength
(continuity of the length, intermediate value theorem) into `m > 20 D` pieces of length
`< R / 20`; each piece, affinely reparametrized to `[0, 1]`, bounds the path distance of its
endpoints. The potential-retention induction of `actual_potential_radius_half_bound_along_chain`
and the compact point picking are then repeated for an arbitrary distance with short chains.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Bamler.Structure

section Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The length of an affine reparametrization `u ↦ γ(s + u (s' - s))` on `[0, 1]`, `s ≤ s'`. -/
theorem riemannianPathELength_affine_of_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ) {s s' : ℝ} (h : s ≤ s') :
    riemannianPathELength g (fun u => γ (s + u * (s' - s))) 0 1 =
      riemannianPathELength g γ s s' := by
  let : Bundle.RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  simp only [riemannianPathELength_eq_pathELength]
  have hmono : MonotoneOn (fun u : ℝ => s + u * (s' - s)) (Icc 0 1) := fun u _ v _ huv => by
    simp only
    nlinarith
  have hdiff : DifferentiableOn ℝ (fun u : ℝ => s + u * (s' - s)) (Icc 0 1) := by
    fun_prop
  have hh := pathELength_comp_of_monotoneOn (I := 𝓘(ℝ, E)) (γ := γ) zero_le_one hmono hdiff
    ((hγ.mdifferentiable one_ne_zero).mdifferentiableOn)
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at hh
  exact hh

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The length of an affine reparametrization `u ↦ γ(s + u (s' - s))` on `[0, 1]`, `s' ≤ s`. -/
theorem riemannianPathELength_affine_of_ge (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ) {s s' : ℝ} (h : s' ≤ s) :
    riemannianPathELength g (fun u => γ (s + u * (s' - s))) 0 1 =
      riemannianPathELength g γ s' s := by
  let : Bundle.RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  simp only [riemannianPathELength_eq_pathELength]
  have hanti : AntitoneOn (fun u : ℝ => s + u * (s' - s)) (Icc 0 1) := fun u _ v _ huv => by
    simp only
    nlinarith
  have hdiff : DifferentiableOn ℝ (fun u : ℝ => s + u * (s' - s)) (Icc 0 1) := by
    fun_prop
  have hh := pathELength_comp_of_antitoneOn (I := 𝓘(ℝ, E)) (γ := γ) zero_le_one hanti hdiff
    ((hγ.mdifferentiable one_ne_zero).mdifferentiableOn)
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at hh
  exact hh

/-- A `C¹` curve with `γ([0, 1]) ⊆ S` bounds the path distance in `S` of two of its points by
the length between them. -/
theorem subsetPathEDist_le_of_curve (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (S : Set M)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ) (hS : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ S)
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    subsetPathEDist g S (γ s) (γ s') ≤ riemannianPathELength g γ (min s s') (max s s') := by
  have hη : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun u => γ (s + u * (s' - s))) := by
    apply hγ.comp
    rw [contMDiff_iff_contDiff]
    fun_prop
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, γ (s + u * (s' - s)) ∈ S := by
    intro u hu
    apply hS
    constructor <;> nlinarith [hu.1, hu.2, hs.1, hs.2, hs'.1, hs'.2]
  have hle : subsetPathEDist g S (γ s) (γ s') ≤
      riemannianPathELength g (fun u => γ (s + u * (s' - s))) 0 1 := by
    unfold subsetPathEDist
    refine iInf_le_of_le (fun u => γ (s + u * (s' - s))) (iInf_le_of_le hη
      (iInf_le_of_le (by simp only [zero_mul, add_zero]) (iInf_le_of_le
        (by simp only [one_mul, add_sub_cancel]) (iInf_le_of_le hmem le_rfl))))
  refine hle.trans_eq ?_
  rcases le_total s s' with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact riemannianPathELength_affine_of_le g γ hγ h
  · rw [min_eq_right h, max_eq_left h]
    exact riemannianPathELength_affine_of_ge g γ hγ h

/-- Lengths are additive along `[0, 1]`: `ℓ(s') = ℓ(s) + L(s, s')` in real numbers, when the
total length is finite. -/
theorem riemannianPathELength_toReal_add (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : ℝ → M)
    (hfin : riemannianPathELength g γ 0 1 ≠ ⊤) {s s' : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ s')
    (h2 : s' ≤ 1) :
    (riemannianPathELength g γ 0 s').toReal =
      (riemannianPathELength g γ 0 s).toReal + (riemannianPathELength g γ s s').toReal := by
  rw [← riemannianPathELength_add g γ h0 h1, ENNReal.toReal_add]
  · exact ne_top_of_le_ne_top hfin (riemannianPathELength_mono g γ le_rfl (h1.trans h2))
  · exact ne_top_of_le_ne_top hfin (riemannianPathELength_mono g γ h0 h2)

/-- Lengths of short parameter intervals are uniformly small (absolute continuity of the
integral of the speed), when the total length on `[0, 1]` is finite. -/
theorem exists_riemannianPathELength_small (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : ℝ → M) (hfin : riemannianPathELength g γ 0 1 ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ 1 → s' - s < r →
      riemannianPathELength g γ s s' < ENNReal.ofReal ε := by
  have hfin' : ∫⁻ u, ENNReal.ofReal (Real.sqrt
      (g.inner (γ u) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u 1)))
      ∂(volume.restrict (Ioo (0 : ℝ) 1)) ≠ ⊤ := hfin
  obtain ⟨δe, hδe, hδ⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin'
    (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨r, -, hr0, hr1⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδe
  refine ⟨r, ENNReal.ofReal_pos.mp hr0, ?_⟩
  intro s s' h0 h1 h2 h3
  have hμ : volume.restrict (Ioo (0 : ℝ) 1) (Ioo s s') < δe := by
    rw [Measure.restrict_apply measurableSet_Ioo]
    calc volume (Ioo s s' ∩ Ioo 0 1) ≤ volume (Ioo s s') := measure_mono inter_subset_left
      _ = ENNReal.ofReal (s' - s) := Real.volume_Ioo
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal h3.le
      _ < δe := hr1
  have hh := hδ _ hμ
  rw [Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo h0 h2)] at hh
  exact hh

/-- The length from `0` is continuous on `[0, 1]` when the total length is finite. -/
theorem continuousOn_riemannianPathELength_toReal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : ℝ → M) (hfin : riemannianPathELength g γ 0 1 ≠ ⊤) :
    ContinuousOn (fun s => (riemannianPathELength g γ 0 s).toReal) (Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  obtain ⟨r, hr, hsmall⟩ := exists_riemannianPathELength_small g γ hfin hε
  refine ⟨r, hr, fun a ha hab => ?_⟩
  rw [Real.dist_eq] at hab ⊢
  obtain ⟨hab1, hab2⟩ := abs_lt.mp hab
  rcases le_total a b with h | h
  · rw [riemannianPathELength_toReal_add g γ hfin ha.1 h hb.2]
    have hl := ENNReal.toReal_lt_of_lt_ofReal (hsmall a b ha.1 h hb.2 (by linarith))
    rw [abs_lt]
    constructor <;> linarith [ENNReal.toReal_nonneg (a := riemannianPathELength g γ a b)]
  · rw [riemannianPathELength_toReal_add g γ hfin hb.1 h ha.2]
    have hl := ENNReal.toReal_lt_of_lt_ofReal (hsmall b a hb.1 h ha.2 (by linarith))
    rw [abs_lt]
    constructor <;> linarith [ENNReal.toReal_nonneg (a := riemannianPathELength g γ b a)]

/-- **Short chains for the path distance in a subset.** If `x` and `z` are at path distance
`< D R` in `S`, then for `m > 20 D` there are `m + 1` points of `S` from `x` to `z` with
consecutive path distances `< R / 20`. -/
theorem exists_short_subsetPath_chain (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (S : Set M)
    (x z : M) {D R : ℝ} (hD : 0 < D) (hR : 0 < R)
    (hz : subsetPathEDist g S x z < ENNReal.ofReal (D * R)) (m : ℕ) (hm : 20 * D < (m : ℝ)) :
    ∃ p : ℕ → M, p 0 = x ∧ p m = z ∧ (∀ k, p k ∈ S) ∧
      ∀ k < m, subsetPathEDist g S (p k) (p (k + 1)) < ENNReal.ofReal (R / 20) := by
  unfold subsetPathEDist at hz
  simp only [iInf_lt_iff] at hz
  obtain ⟨γ, hγ, h0, h1, hS, hlen⟩ := hz
  have hfin : riemannianPathELength g γ 0 1 ≠ ⊤ := ne_top_of_lt hlen
  set ℓ : ℝ → ℝ := fun s => (riemannianPathELength g γ 0 s).toReal with hℓ
  have hℓ0 : ℓ 0 = 0 := by
    simp only [hℓ, riemannianPathELength, Ioo_self, Measure.restrict_empty, lintegral_zero_measure,
      ENNReal.toReal_zero]
  have hL : ℓ 1 < D * R := ENNReal.toReal_lt_of_lt_ofReal hlen
  have hL0 : 0 ≤ ℓ 1 := ENNReal.toReal_nonneg
  have hmpos : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, lt_irrefl] at hmpos
  have hivt := intermediate_value_Icc zero_le_one
    (continuousOn_riemannianPathELength_toReal g γ hfin)
  have hpick : ∀ k : ℕ, ∃ s ∈ Icc (0 : ℝ) 1, ℓ s = ((min k m : ℕ) : ℝ) * ℓ 1 / m := by
    intro k
    apply hivt
    change _ ∈ Icc (ℓ 0) (ℓ 1)
    rw [hℓ0]
    have hkm : ((min k m : ℕ) : ℝ) ≤ m := by exact_mod_cast min_le_right k m
    constructor
    · positivity
    · rw [div_le_iff₀ hmpos]
      nlinarith
  choose s hs hℓs using hpick
  let s' : ℕ → ℝ := fun k => if k = 0 then 0 else if k = m then 1 else s k
  have hs' : ∀ k, s' k ∈ Icc (0 : ℝ) 1 := by
    intro k
    simp only [s']
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hs k
  have hℓs' : ∀ k ≤ m, ℓ (s' k) = (k : ℝ) * ℓ 1 / m := by
    intro k hk
    simp only [s']
    split_ifs with hk0 hkm
    · rw [hℓ0, hk0, Nat.cast_zero, zero_mul, zero_div]
    · rw [hkm, mul_div_cancel_left₀ _ hmpos.ne']
    · rw [hℓs k, min_eq_left hk]
  refine ⟨fun k => γ (s' k), ?_, ?_, fun k => hS _ (hs' k), ?_⟩
  · simp only [s', ↓reduceIte, h0]
  · simp only [s', hm0, ↓reduceIte, h1]
  intro k hk
  refine (subsetPathEDist_le_of_curve g S γ hγ hS (hs' k) (hs' (k + 1))).trans_lt ?_
  have hmin0 : 0 ≤ min (s' k) (s' (k + 1)) := le_min (hs' k).1 (hs' (k + 1)).1
  have hmax1 : max (s' k) (s' (k + 1)) ≤ 1 := max_le (hs' k).2 (hs' (k + 1)).2
  have hfin2 : riemannianPathELength g γ (min (s' k) (s' (k + 1))) (max (s' k) (s' (k + 1))) ≠
      ⊤ := ne_top_of_le_ne_top hfin (riemannianPathELength_mono g γ hmin0 hmax1)
  rw [← ENNReal.ofReal_toReal hfin2]
  apply ENNReal.ofReal_lt_ofReal_iff'.mpr
  refine ⟨?_, by positivity⟩
  have hadd := riemannianPathELength_toReal_add g γ hfin hmin0 (min_le_max) hmax1
  have hk1 := hℓs' k hk.le
  have hk2 := hℓs' (k + 1) hk
  have hstep : ℓ (s' (k + 1)) - ℓ (s' k) = ℓ 1 / m := by
    rw [hk1, hk2]
    push_cast
    ring
  have hval : (riemannianPathELength g γ (min (s' k) (s' (k + 1)))
      (max (s' k) (s' (k + 1)))).toReal = ℓ 1 / m := by
    rcases le_total (s' k) (s' (k + 1)) with h | h
    · rw [min_eq_left h, max_eq_right h] at hadd ⊢
      change ℓ (s' (k + 1)) = ℓ (s' k) + _ at hadd
      linarith
    · rw [min_eq_right h, max_eq_left h] at hadd ⊢
      change ℓ (s' k) = ℓ (s' (k + 1)) + _ at hadd
      have hnn := ENNReal.toReal_nonneg (a := riemannianPathELength g γ (s' (k + 1)) (s' k))
      have hL1 : 0 ≤ ℓ 1 / m := by positivity
      linarith
  rw [hval, div_lt_iff₀ hmpos]
  nlinarith

end Metric

section PointPicking

private theorem cutoff_weight_abs_sub_le' (c u v : ℝ) :
    |min c (max 0 (u - c)) - min c (max 0 (v - c))| ≤ |u - v| := by
  have hm : |max 0 (u - c) - max 0 (v - c)| ≤ |u - v| := by
    simpa only [max_comm, sub_sub_sub_cancel_right] using
      abs_max_sub_max_le_abs (u - c) (v - c) 0
  have hh := abs_min_sub_min_le_max c (max 0 (u - c)) c (max 0 (v - c))
  simp only [sub_self, abs_zero] at hh
  exact hh.trans ((max_eq_right (abs_nonneg
    (max 0 (u - c) - max 0 (v - c)))).le.trans hm)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
/-- `actual_potential_radius_half_bound_along_chain` for an arbitrary distance `d` on the
fiber: the proof only uses the one-hop oscillation bound and the step bounds. -/
theorem potential_radius_half_bound_along_chain_of_dist
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (K : KernelFunction M) (s T : ℝ) (pole : M) (F : ℝ)
    {Fiber : Type*} (d : Fiber → Fiber → ℝ≥0∞) (ι : Fiber → M) (q : Fiber)
    (hRq : 0 < (curvatureRadius S (ι q) s).toReal)
    (hwq : 0 < kernelPotentialCutoffWeight S.base.metric K s T pole F (ι q))
    (hcompare : ∀ z : Fiber,
      (curvatureRadius S (ι q) s).toReal *
        (kernelPotentialCutoffWeight S.base.metric K s T pole F (ι z) /
          kernelPotentialCutoffWeight S.base.metric K s T pole F (ι q)) ^ 4 ≤
        (curvatureRadius S (ι z) s).toReal)
    {κ L : ℝ} (hκ : 0 < κ) (hκfour : (1 / 2 : ℝ) ≤ κ ^ 4) (hL : 0 ≤ L)
    (hosc : ∀ z z' : Fiber,
      (curvatureRadius S (ι q) s).toReal / 2 ≤ (curvatureRadius S (ι z) s).toReal →
      Real.exp (-F / 4) / 2 < Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4) →
      d z z' < ENNReal.ofReal ((curvatureRadius S (ι q) s).toReal / 20) →
      |Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4) -
        Real.exp (-kernelPotential S.base.metric K s T pole (ι z') / 4)| ≤ L)
    (m : ℕ) (hbudget : (m : ℝ) * L <
      (1 - κ) * kernelPotentialCutoffWeight S.base.metric K s T pole F (ι q))
    (x : ℕ → Fiber) (hx : x 0 = q)
    (hstep : ∀ k < m, d (x k) (x (k + 1)) <
      ENNReal.ofReal ((curvatureRadius S (ι q) s).toReal / 20)) :
    ∀ k ≤ m,
      κ * kernelPotentialCutoffWeight S.base.metric K s T pole F (ι q) <
        kernelPotentialCutoffWeight S.base.metric K s T pole F (ι (x k)) ∧
      (curvatureRadius S (ι q) s).toReal / 2 ≤ (curvatureRadius S (ι (x k)) s).toReal := by
  let R (z : Fiber) := (curvatureRadius S (ι z) s).toReal
  let u (z : Fiber) := Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4)
  let c := Real.exp (-F / 4) / 2
  let w (z : Fiber) := kernelPotentialCutoffWeight S.base.metric K s T pole F (ι z)
  have hretain {k : ℕ} (hk : k ≤ m) (hb : w q - (k : ℝ) * L ≤ w (x k)) :
      κ * w q < w (x k) := by
    have hkm : (k : ℝ) * L ≤ (m : ℝ) * L := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hL
    dsimp only [w] at hb ⊢
    nlinarith only [hbudget, hkm, hb]
  have hhalf {z : Fiber} (hz : κ * w q < w z) : R q / 2 ≤ R z := by
    have hratio : κ ≤ w z / w q := (le_div_iff₀ hwq).mpr hz.le
    have hpow := pow_le_pow_left₀ hκ.le hratio 4
    have hh : R q * (1 / 2 : ℝ) ≤ R q * (w z / w q) ^ 4 :=
      mul_le_mul_of_nonneg_left (hκfour.trans hpow) hRq.le
    exact (by linarith only [hh] : R q / 2 ≤ R q * (w z / w q) ^ 4).trans (hcompare z)
  have hbound : ∀ k, k ≤ m → w q - (k : ℝ) * L ≤ w (x k) := by
    intro k
    induction k with
    | zero => intro _; simp only [Nat.cast_zero, zero_mul, sub_zero, hx, le_refl]
    | succ k ih =>
      intro hk
      have hkm : k ≤ m := Nat.le_of_succ_le hk
      have hb := ih hkm
      have hr := hretain hkm hb
      have hw : 0 < w (x k) := (mul_pos hκ hwq).trans hr
      have hu : c < u (x k) := by
        have hh : 0 < max 0 (u (x k) - c) := hw.trans_le (min_le_right _ _)
        by_contra hn
        rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt hn))] at hh
        exact (lt_irrefl 0) hh
      have hosc' := hosc (x k) (x (k + 1)) (hhalf hr) hu (hstep k (by omega))
      have hcut : |w (x k) - w (x (k + 1))| ≤ L :=
        (cutoff_weight_abs_sub_le' c (u (x k)) (u (x (k + 1)))).trans hosc'
      have hdrop := (le_abs_self (w (x k) - w (x (k + 1)))).trans hcut
      push_cast
      nlinarith only [hb, hdrop]
  intro k hk
  have hr := hretain hk (hbound k hk)
  exact ⟨hr, hhalf hr⟩

variable [CompactSpace M] [PreconnectedSpace M]

/-- **`Cl_r_pp_point_picking` for an arbitrary distance with short chains.** As
`exists_actual_potential_radius_point_picking_of_compact`, with the intrinsic Riemannian
distance of a fiber manifold replaced by any `d` for which `D₀ R`-close points are joined by
`m`-step chains of `R / 20`-steps for every `m > 20 D₀`. -/
theorem exists_potential_radius_point_picking_of_chains
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hi : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b) (hs : s ∈ D.carrier) (pole : M)
    {Fiber : Type*} [TopologicalSpace Fiber] [CompactSpace Fiber]
    (d : Fiber → Fiber → ℝ≥0∞) (ι : Fiber → M) (hι : Continuous ι)
    {C F D₀ : ℝ} (hC : 0 ≤ C) (hD : 0 < D₀)
    (hchain : ∀ (q z : Fiber) (R : ℝ), 0 < R → d q z < ENNReal.ofReal (D₀ * R) →
      ∀ m : ℕ, 20 * D₀ < (m : ℝ) → ∃ x : ℕ → Fiber, x 0 = q ∧ x m = z ∧
        ∀ k < m, d (x k) (x (k + 1)) < ENNReal.ofReal (R / 20))
    (hosc : ∀ z z' : Fiber, ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
      h ≤ (curvatureRadius S (ι z) s).toReal →
      Real.exp (-F / 4) / 2 < Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4) →
      d z z' < ENNReal.ofReal (h / 10) →
      |Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4) -
        Real.exp (-kernelPotential S.base.metric K s T pole (ι z') / 4)| ≤ C * h ^ (1 / 4 : ℝ))
    (p : Fiber) (hF : kernelPotential S.base.metric K s T pole (ι p) ≤ F)
    (hbad : curvatureRadius S (ι p) s <
      ENNReal.ofReal (potentialRadiusPointPickingThreshold C F D₀)) :
    ∃ q : Fiber,
      Real.exp (-F / 4) / 2 <
        Real.exp (-kernelPotential S.base.metric K s T pole (ι q) / 4) ∧
      curvatureRadius S (ι q) s ≤ curvatureRadius S (ι p) s ∧
      curvatureRadius S (ι q) s <
        ENNReal.ofReal (potentialRadiusPointPickingThreshold C F D₀) ∧
      ∀ z : Fiber, d q z <
        ENNReal.ofReal (D₀ * (curvatureRadius S (ι q) s).toReal) →
        (curvatureRadius S (ι q) s).toReal / 2 ≤ (curvatureRadius S (ι z) s).toReal := by
  let c := Real.exp (-F / 4) / 2
  let m : ℕ := Nat.ceil (20 * D₀) + 1
  let α := c / (20 * (m : ℝ) * (C + 1))
  let σ := potentialRadiusPointPickingThreshold C F D₀
  have hc : 0 < c := by dsimp only [c]; positivity
  have hmpos : 0 < (m : ℝ) := by dsimp only [m]; positivity
  have hm : 20 * D₀ < (m : ℝ) := by
    have hh := Nat.le_ceil (20 * D₀)
    dsimp only [m]
    push_cast
    linarith only [hh]
  have hC1 : 0 < C + 1 := by linarith only [hC]
  have hα : 0 < α := div_pos hc (mul_pos (mul_pos (by norm_num) hmpos) hC1)
  have hσ : σ ∈ Ioc (0 : ℝ) (1 / 10) :=
    potentialRadiusPointPickingThreshold_mem hC F D₀
  have hfinite : curvatureRadius S (ι p) s ≠ ⊤ := ne_top_of_lt hbad
  obtain ⟨q, hwq, hqp, huq, hweighted, hcompare⟩ :=
    exists_actual_potential_radius_weighted_selection S hS hi hreg hK has hsT hTb hs pole
      ι hι p hF hfinite
  let R := (curvatureRadius S (ι q) s).toReal
  let w := kernelPotentialCutoffWeight S.base.metric K s T pole F (ι q)
  have hRqfin : curvatureRadius S (ι q) s ≠ ⊤ := ne_top_of_le_ne_top hfinite hqp
  have hR : 0 < R := ENNReal.toReal_pos (curvatureRadius_pos S hS hs (ι q)).ne' hRqfin
  have hw : 0 < w := hwq
  have hratio : 0 < w / c := div_pos hw hc
  have hpσ : (curvatureRadius S (ι p) s).toReal < σ := by
    have hh := (ENNReal.toReal_lt_toReal hfinite ENNReal.ofReal_ne_top).mpr hbad
    change (curvatureRadius S (ι p) s).toReal < (ENNReal.ofReal σ).toReal at hh
    rw [ENNReal.toReal_ofReal hσ.1.le] at hh
    exact hh
  have hσα : σ ≤ α ^ 4 := min_le_right _ _
  have hRfour : R < (α * (w / c)) ^ 4 := by
    calc
      R ≤ (curvatureRadius S (ι p) s).toReal * (w / c) ^ 4 := hweighted
      _ < σ * (w / c) ^ 4 := mul_lt_mul_of_pos_right hpσ (pow_pos hratio 4)
      _ ≤ α ^ 4 * (w / c) ^ 4 := mul_le_mul_of_nonneg_right hσα (pow_nonneg hratio.le 4)
      _ = _ := (mul_pow _ _ _).symm
  have hRσ : R < σ :=
    (ENNReal.toReal_le_toReal hRqfin hfinite).mpr hqp |>.trans_lt hpσ
  let root := (R / 2) ^ (1 / 4 : ℝ)
  have hroot : 0 ≤ root := Real.rpow_nonneg (by linarith only [hR]) _
  have hrootfour : root ^ 4 = R / 2 := by
    have hh := Real.rpow_inv_natCast_pow (n := 4) (by linarith only [hR] : 0 ≤ R / 2)
      (by decide : (4 : ℕ) ≠ 0)
    norm_num only [show ((4 : ℕ) : ℝ)⁻¹ = (1 / 4 : ℝ) by norm_num] at hh
    exact hh
  have hrootlt : root < α * (w / c) := by
    apply (pow_lt_pow_iff_left₀ hroot (mul_pos hα hratio).le (by decide : (4 : ℕ) ≠ 0)).mp
    rw [hrootfour]
    exact (by linarith only [hR] : R / 2 ≤ R).trans_lt hRfour
  let L := C * root
  have hL : 0 ≤ L := mul_nonneg hC hroot
  have hbudget : (m : ℝ) * L < (1 - (9 / 10 : ℝ)) * w := by
    have hcoef : C / (20 * (C + 1)) < (1 / 10 : ℝ) := by
      apply (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 20) hC1)).mpr
      nlinarith only [hC]
    calc
      (m : ℝ) * L ≤ (m : ℝ) * (C * (α * (w / c))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrootlt.le hC) hmpos.le
      _ = (C / (20 * (C + 1))) * w := by
        dsimp only [α]
        field_simp [hc.ne', hmpos.ne', hC1.ne']
      _ < (1 / 10 : ℝ) * w := mul_lt_mul_of_pos_right hcoef hw
      _ = _ := by ring
  have hosc' (z z' : Fiber)
      (hz : R / 2 ≤ (curvatureRadius S (ι z) s).toReal)
      (hu : c < Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4))
      (hd : d z z' < ENNReal.ofReal (R / 20)) :
      |Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4) -
        Real.exp (-kernelPotential S.base.metric K s T pole (ι z') / 4)| ≤ L := by
    have hsmall : R / 2 ≤ (1 / 10 : ℝ) := by linarith only [hRσ, hσ.2, hR]
    apply hosc z z' (R / 2) ⟨by linarith only [hR], hsmall⟩ hz hu
    simpa only [show R / 2 / 10 = R / 20 by ring] using hd
  refine ⟨q, huq, hqp, hqp.trans_lt hbad, ?_⟩
  intro z hz
  obtain ⟨x, hx, hxm, hstep⟩ := hchain q z R hR hz m hm
  have hh := potential_radius_half_bound_along_chain_of_dist S K s T pole F d ι q
    hR hwq hcompare (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num) hL hosc' m hbudget x hx
    hstep m le_rfl
  simpa only [hxm] using hh.2

end PointPicking

end RicciFlow.Bamler.Structure

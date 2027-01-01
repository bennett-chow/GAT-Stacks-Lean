/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.DistanceIndex
import DifferentialGeometry.Geometry.Comparison.Distance.Calabi
import RicciFlow.Geometry.SquaredDistanceLaplacian
import RicciFlow.Analysis.SpecialFunctions.SineTestFunctions

/-!
# Second variation barriers for the distance along a minimizing geodesic

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36(B)
(`H_n`-concentration), evolving case. Its source [7, Theorem 3.5] proves
`(∂_t - Δ_x - Δ_y) d_t²(x, y) ≥ -H_n` in the barrier sense from the second variation of length
along a minimizing geodesic with the test fields `sin(π s / 2d) e_i`. This file supplies the
fixed-metric (second variation) half. The two-point bound splits into one-endpoint bounds along
ONE geodesic, so that its Ricci terms combine with the time derivative of the length.

- `exists_tail_support`: let `σ` be a unit-speed geodesic from `O`, minimizing on `[0, r]`,
  `x = σ(r)`, and `0 < a ≤ r / 2`. Calabi's trick with the split point `σ(a)` gives
  `ρ = a + r_{σ(a)}`, smooth near `x`, above `d(O, ·)` near `x`, equal to `r` at `x`, with
  `|∇ρ(x)| = 1`, such that for every smooth `φ` with `φ(0) = 0`, `φ(r - a) = 1`,
  `Δρ(x) ≤ ∫₀^{r-a} ((n - 1) φ'(t)² - φ(t)² Ric(σ'(a + t), σ'(a + t))) dt`
  (DifferentialGeometry's index-form bound `branchLap_le_ricci_integral_of_minimizing` on the
  tail of `σ`, which has no conjugate points).
- `laplacian_le_of_isLocalMax_sub_sq_tail`: the viscosity form for `d(O, ·)²`: if `w` is smooth
  and `w - d(O, ·)²` is locally maximal at `x`, then `Δw(x) ≤ 2 r ∫₀^{r-a} (...) + 2`.
- `Real.exists_split_sin_bound` (in `RicciFlow.Analysis.SpecialFunctions.SineTestFunctions`):
  with `φ(t) = sin(π t / 2(d - a))` on both tails, the Ricci weights `sin²` and `cos²` sum to
  `1` up to `O(a)`, and the energies to `(n - 1)π² / 4d` up to `O(a)`.
- `exists_minimizingGeodesic_twoPoint_barrier`: **the two-point barrier.** For `x ≠ y` and a
  unit-speed minimizing geodesic `σ` from `x` to `y`, `d = d(x, y)`, if `w₁ - d(·, y)²` is locally
  maximal at `x` and `w₂ - d(x, ·)²` at `y`, then for every `ε > 0`
  `Δw₁(x) + Δw₂(y) ≤ (n - 1)π²/2 + 4 - 2d ∫₀^d Ric(σ', σ') + ε`.
- `laplacian_add_le_of_isLocalMax_sub_sqDist_self`: on the diagonal, `Δw₁(x) + Δw₂(x) ≤ 4n`.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `continuous_ricciTensor_curveVelocity` from private
`continuous_ricciTensor_mfderiv` in `Geometry/Comparison/Variation/RicciIntegral.lean`. Changes:
renamed, with `curveVelocity γ t` in place of `mfderiv 𝓘(ℝ, ℝ) I γ t 1`, as a public lemma.
-/

open Set Filter Function Bundle Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Geometry

section RicciAlongCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The Ricci curvature of the velocity of a `C¹` curve is continuous in the parameter. -/
theorem continuous_ricciTensor_curveVelocity
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) :
    Continuous fun t => ricciTensor (I := I) g (γ t) (curveVelocity (I := I) γ t)
      (curveVelocity (I := I) γ t) := by
  have hLift : Continuous
      (fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hVel : Continuous
      (fun t : ℝ => (TotalSpace.mk' E (γ t)
        (mfderiv 𝓘(ℝ, ℝ) I γ t 1) : TangentBundle I M)) :=
    (hγ.continuous_tangentMap le_rfl).comp hLift
  have hRicSec : Continuous
      (fun t : ℝ => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (γ t) (ricciTensor (I := I) g (γ t))) :=
    (ricciTensor_contMDiff (I := I) g).continuous.comp hγ.continuous
  have hScalar : Continuous
      (fun t : ℝ => TotalSpace.mk' ℝ (E := fun _ : M => ℝ) (γ t)
        (ricciTensor (I := I) g (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1))) :=
    Continuous.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ) (b := γ) hRicSec hVel hVel
  exact (continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp hScalar


end RicciAlongCurve

section Tail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Conjugacy depends on the base point only through equality. -/
private theorem isConjVec_of_eq {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm (I := I) (M := M) g} {p q : M} (h : p = q) {e : E}
    (hc : IsConjVec (I := I) g hEnorm p e) : IsConjVec (I := I) g hEnorm q e := by
  subst h
  exact hc

/-- **Calabi's split support along a fixed minimizing geodesic.** Let `σ` be the unit-speed
geodesic from `O` with initial velocity `u`, minimizing on `[0, r]`, and `0 < a ≤ r / 2`. Then
`ρ = a + r_{σ(a)}` (the distance from the split point `σ(a)` through an exponential inverse
branch) is smooth near `x = σ(r)`, lies above `d(O, ·)` near `x`, equals `r` at `x`, has unit
gradient at `x`, and for every smooth `φ` with `φ(0) = 0`, `φ(r - a) = 1`,
`Δρ(x) ≤ ∫₀^{r-a} ((n - 1) φ'² - φ² Ric(σ'(a + t), σ'(a + t))) dt`. -/
theorem exists_tail_support (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (O : M) (u : TangentSpace I O)
    (hu : g.inner O u u = 1) (σ : ℝ → M) (hσ : σ = intrinsicGeodesic (I := I) g hEnorm O u)
    {r : ℝ} (hr : 0 < r) (hmin : riemannianEDist I O (σ r) = ENNReal.ofReal r)
    {a : ℝ} (ha : 0 < a) (har : a ≤ r / 2) :
    ∃ ρ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ρ (σ r) ∧ ρ (σ r) = r ∧
      (∀ᶠ y in 𝓝 (σ r), (riemannianEDist I O y).toReal ≤ ρ y) ∧
      (∀ᶠ y in 𝓝 (σ r), MDifferentiableAt I 𝓘(ℝ, ℝ) ρ y) ∧
      MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (T% fun y : M => gradientFun (I := I) g ρ y) (σ r) ∧
      g.inner (σ r) (gradientFun (I := I) g ρ (σ r)) (gradientFun (I := I) g ρ (σ r)) = 1 ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → φ 0 = 0 → φ (r - a) = 1 →
        laplacian (LeviCivita g) g ρ (σ r) ≤
          ∫ t in (0 : ℝ)..(r - a), ((Module.finrank ℝ E : ℝ) - 1) * deriv φ t ^ 2 -
            φ t ^ 2 * ricciTensor (I := I) g (σ (a + t)) (curveVelocity (I := I) σ (a + t))
              (curveVelocity (I := I) σ (a + t)) := by
  classical
  subst hσ
  set σ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm O u with hσdef
  set x : M := σ r with hx
  set ℓ : ℝ := r - a with hℓdef
  have hℓ : 0 < ℓ := by rw [hℓdef]; linarith
  have hσs : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := intrinsicGeodesic_contMDiff (I := I) g hEnorm O u
  have hunit (s : ℝ) :
      g.inner (σ s) (curveVelocity (I := I) σ s) (curveVelocity (I := I) σ s) = 1 :=
    (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm O u s).trans hu
  have hdist : (riemannianEDist I O x).toReal = r := by
    rw [hx, hmin, ENNReal.toReal_ofReal hr.le]
  -- the tail `τ(t) = σ(t + a)` is the geodesic from `σ(a)` with velocity `σ'(a)`
  set w : TangentSpace I (σ a) := curveVelocity (I := I) σ a with hwdef
  have hτ : (fun t => σ (t + a)) = intrinsicGeodesic (I := I) g hEnorm (σ a) w :=
    intrinsicGeodesic_continuation (I := I) g hEnorm O u a
  have hw1 : g.inner (σ a) w w = 1 := hunit a
  have hτx : intrinsicGeodesic (I := I) g hEnorm (σ a) w ℓ = x := by
    rw [← hτ, hx, hℓdef]
    change σ (r - a + a) = σ r
    rw [sub_add_cancel]
  -- distances along the split
  have hOa : riemannianEDist I O (σ a) ≤ ENNReal.ofReal a := by
    have h := intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm O u (s := 0) (t := a) ha.le
    rwa [intrinsicGeodesic_zero, hu, Real.sqrt_one, one_mul, sub_zero] at h
  have hax : riemannianEDist I (σ a) x ≤ ENNReal.ofReal ℓ := by
    have h := intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm (σ a) w (s := 0) (t := ℓ)
      hℓ.le
    rwa [intrinsicGeodesic_zero, hw1, Real.sqrt_one, one_mul, sub_zero, hτx] at h
  have htri : riemannianEDist I O x ≤ riemannianEDist I O (σ a) + riemannianEDist I (σ a) x :=
    Manifold.riemannianEDist_triangle
  have hOaE : riemannianEDist I O (σ a) = ENNReal.ofReal a := by
    refine le_antisymm hOa ?_
    by_contra hlt
    push Not at hlt
    have h1 : riemannianEDist I O x < ENNReal.ofReal a + ENNReal.ofReal ℓ :=
      htri.trans_lt (ENNReal.add_lt_add_of_lt_of_le (hax.trans_lt ENNReal.ofReal_lt_top).ne
        hlt hax)
    rw [← ENNReal.ofReal_add ha.le hℓ.le, hx, hmin, hℓdef, add_sub_cancel] at h1
    exact lt_irrefl _ h1
  have haxE : riemannianEDist I (σ a) x = ENNReal.ofReal ℓ := by
    refine le_antisymm hax ?_
    by_contra hlt
    push Not at hlt
    have h1 : riemannianEDist I O x < ENNReal.ofReal a + ENNReal.ofReal ℓ :=
      htri.trans_lt (ENNReal.add_lt_add_of_le_of_lt (hOa.trans_lt ENNReal.ofReal_lt_top).ne
        hOa hlt)
    rw [← ENNReal.ofReal_add ha.le hℓ.le, hx, hmin, hℓdef, add_sub_cancel] at h1
    exact lt_irrefl _ h1
  -- the tail is minimizing
  have hτmin : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 ℓ) → η 0 = σ a →
      η ℓ = intrinsicGeodesic (I := I) g hEnorm (σ a) w ℓ →
      arcLength (I := I) g (intrinsicGeodesic (I := I) g hEnorm (σ a) w) 0 ℓ ≤
        arcLength (I := I) g η 0 ℓ := by
    intro η hη hη0 hηℓ
    have hnn : 0 ≤ arcLength (I := I) g η 0 ℓ := by
      unfold arcLength
      exact intervalIntegral.integral_nonneg hℓ.le fun _ _ => Real.sqrt_nonneg _
    have hed : riemannianEDist I (η 0) (η ℓ) ≤ ENNReal.ofReal (arcLength (I := I) g η 0 ℓ) :=
      Geometry.Riemannian.Geodesic.riemannianEDist_le_arcLength (I := I) g hℓ.le hη
        (fun t _ => hEnorm (η t) _)
    rw [hη0, hηℓ, hτx, haxE] at hed
    rw [arcLength_radial (I := I) g hEnorm (σ a) w, hw1, Real.sqrt_one, sub_zero, mul_one]
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hed
  -- non-conjugacy of the endpoint along the tail, from the DifferentialGeometry split lemma
  set v : TangentSpace I O := r • u with hvdef
  have hγv : intrinsicGeodesic (I := I) g hEnorm O v = fun s => σ (r * s + 0) := by
    funext s
    rw [add_zero]
    exact intrinsicGeo_smul_apply (I := I) g hEnorm O u r s
  have hexp : expMapIntrinsic (I := I) g hEnorm O v = x := by
    rw [expMapIntrinsic_def, hγv]
    change σ (r * 1 + 0) = x
    rw [mul_one, add_zero]
  have hlen : Real.sqrt (g.inner O v v) = (riemannianEDist I O x).toReal := by
    rw [hdist, hvdef, sqrt_gInner_smul_self (I := I) g O hr.le u, hu, Real.sqrt_one, mul_one]
  have hrpos : 0 < (riemannianEDist I O x).toReal := hdist ▸ hr
  set s₀ : ℝ := a / r with hs₀def
  have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos ha hr, (div_lt_one hr).mpr (by linarith)⟩
  have hrs₀ : r * s₀ + 0 = a := by
    rw [hs₀def, add_zero]
    field_simp
  have hnot := Geometry.Riemannian.Variation.tail_not_conj_of_min (I := I) g hEnorm v hexp hlen
    hrpos hs₀
  dsimp only at hnot
  have hzproj : (intrinsicVelocityLift (I := I) g hEnorm O v s₀).proj = σ a := by
    rw [Geometry.Riemannian.Exponential.velocityLift_proj, hγv]
    change σ (r * s₀ + 0) = σ a
    rw [hrs₀]
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I σ (r * s₀ + 0) :=
    (hσs (r * s₀ + 0)).mdifferentiableAt (by simp)
  have hzsnd : (((1 - s₀) • (intrinsicVelocityLift (I := I) g hEnorm O v s₀).snd :
      TangentSpace I _) : E) = ((ℓ • w : TangentSpace I (σ a)) : E) := by
    change (1 - s₀) • (mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic (I := I) g hEnorm O v) s₀ 1 : E) = _
    rw [hγv]
    have h := curveVelocity_comp_affine (I := I) σ r 0 s₀ hmd
    change (mfderiv 𝓘(ℝ, ℝ) I (fun s => σ (r * s + 0)) s₀ 1 : E) =
      (r • curveVelocity (I := I) σ (r * s₀ + 0) : E) at h
    rw [h]
    have hcv : (curveVelocity (I := I) σ (r * s₀ + 0) : E) = (w : E) := by
      rw [hwdef, hrs₀]
    rw [smul_smul, hcv, hℓdef]
    congr 1
    rw [hs₀def]
    field_simp
  have hnot' : ¬ IsConjVec (I := I) g hEnorm (σ a)
      (tangentSpaceModelContinuousLinearEquiv (I := I) (σ a) (ℓ • w)) := by
    intro hc
    apply hnot
    have hc' := isConjVec_of_eq hzproj.symm hc
    change IsConjVec (I := I) g hEnorm _ ((ℓ • w : TangentSpace I (σ a)) : E) at hc'
    rw [← hzsnd] at hc'
    exact hc'
  obtain ⟨B, hsource⟩ := branch_of_not_conj (I := I) g hEnorm hnot'
  -- the support function
  set ρ : M → ℝ := fun y => a + branchRadius (I := I) g B y with hρdef
  -- the Calabi tail along `σ`
  set uE : E := ((ℓ • w : TangentSpace I (σ a)) : E) with huE
  have hsrcE : uE ∈ B.hom.source := hsource
  have hscale : Continuous (fun t : ℝ => t • uE) := continuous_id.smul continuous_const
  have hsource_nhds : {t : ℝ | t • uE ∈ B.hom.source} ∈ 𝓝 (1 : ℝ) := by
    apply hscale.continuousAt.preimage_mem_nhds
    simpa only [one_smul] using B.hom.open_source.mem_nhds hsrcE
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hsource_nhds
  set b' : ℝ := 1 + ε / 2 with hb'
  have hb'1 : 1 < b' := by rw [hb']; linarith
  have hw1' : g.inner (σ a) ((tangentSpaceModelContinuousLinearEquiv (I := I) (σ a)).symm (w : E))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) (σ a)).symm (w : E)) = 1 := hw1
  have hno : ∀ t ∈ Ioo (0 : ℝ) b', ¬ IsConjVec (I := I) g hEnorm (σ a)
      ((t • (ℓ • w) : TangentSpace I (σ a)) : E) := by
    intro t ht
    rcases lt_trichotomy t 1 with h1 | h1 | h1
    · have hc : t * ℓ ∈ Ioo (0 : ℝ) ℓ := ⟨mul_pos ht.1 hℓ, by nlinarith⟩
      have h := not_conj_of_min_len (I := I) g hEnorm (σ a) (w : E) hw1' ℓ hτmin hc
      rw [smul_smul]
      exact h
    · subst h1
      rw [one_smul]
      exact hnot'
    · refine B.not_conj (u := t • (ℓ • w)) (hε_sub ?_)
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [ht.2]
  have hnorm : Real.sqrt (g.inner (σ a) (ℓ • w) (ℓ • w)) = ℓ := by
    rw [sqrt_gInner_smul_self (I := I) g (σ a) hℓ.le w, hw1, Real.sqrt_one, mul_one]
  have hmap : B.hom uE = x := by
    have h := (B.hom_eq hsrcE).symm
    simp only at h
    rw [h, tangentSpaceModelContinuousLinearEquiv_symm_apply, expMapIntrinsic_def]
    change intrinsicGeodesic (I := I) g hEnorm (σ a) (ℓ • w) 1 = x
    rw [intrinsicGeodesic_smul (I := I) g hEnorm (σ a) w ℓ, hτx]
  let tail : CalabiTail (I := I) g hEnorm O x r :=
    { splitPoint := σ a
      endpointVector := ℓ • w
      initialLength := a
      terminalLength := ℓ
      branch := B
      conjugateScale := b'
      initialLength_pos := ha
      initialLength_nonneg := ha.le
      terminalLength_pos := hℓ
      length_sum := by rw [hℓdef]; ring
      half_le_terminalLength := by rw [hℓdef]; linarith
      initial_edist := hOaE
      endpointVector_norm := hnorm
      source_mem := hsrcE
      map_eq := hmap
      one_lt_conjugateScale := hb'1
      no_conjugate := hno }
  -- a Ricci lower bound along the tail geodesic, only needed for the frame inside DG's lemma
  set γt : ℝ → M := intrinsicGeodesic (I := I) g hEnorm (σ a) (ℓ • w) with hγt
  have hγts : ContMDiff 𝓘(ℝ, ℝ) I ∞ γt := intrinsicGeodesic_contMDiff (I := I) g hEnorm _ _
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b')).exists_bound_of_continuousOn
    (continuous_ricciTensor_curveVelocity g (hγts.of_le (by simp))).continuousOn
  set q : ℝ := Real.sqrt |C| / ℓ with hqdef
  have hq : 0 ≤ q := div_nonneg (Real.sqrt_nonneg _) hℓ.le
  have hRic : 0 < Module.finrank ℝ E - 1 →
      ∀ t ∈ Ioo (0 : ℝ) tail.conjugateScale,
        -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
            g.inner (γt t) (curveVelocity (I := I) γt t) (curveVelocity (I := I) γt t) ≤
          ricciTensor (I := I) g (γt t) (curveVelocity (I := I) γt t)
            (curveVelocity (I := I) γt t) := by
    intro hn t ht
    have hspeed : g.inner (γt t) (curveVelocity (I := I) γt t) (curveVelocity (I := I) γt t) =
        ℓ ^ 2 := by
      rw [hγt]
      change g.inner _ (mfderiv 𝓘(ℝ, ℝ) I _ t 1) (mfderiv 𝓘(ℝ, ℝ) I _ t 1) = _
      rw [intrinsicGeodesic_speedSq_eq (I := I) g hEnorm (σ a) (ℓ • w) t,
        gInner_smul_self (I := I) g (σ a) ℓ w, hw1, mul_one]
    rw [hspeed]
    have hb : |ricciTensor (I := I) g (γt t) (curveVelocity (I := I) γt t)
        (curveVelocity (I := I) γt t)| ≤ C := by
      simpa only [Real.norm_eq_abs] using hC t ⟨ht.1.le, ht.2.le⟩
    have hn1 : (1 : ℝ) ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by exact_mod_cast hn
    have hq2 : q ^ 2 * ℓ ^ 2 = |C| := by
      rw [hqdef, div_pow, Real.sq_sqrt (abs_nonneg C)]
      field_simp
    have hCnn : 0 ≤ |C| := abs_nonneg C
    have h1 : -|C| ≤ ricciTensor (I := I) g (γt t) (curveVelocity (I := I) γt t)
        (curveVelocity (I := I) γt t) := by
      have := neg_abs_le (ricciTensor (I := I) g (γt t) (curveVelocity (I := I) γt t)
        (curveVelocity (I := I) γt t))
      linarith [le_abs_self C]
    nlinarith
  obtain ⟨hρs, hρx, hupper, hρev, hρgrad, hgradnorm, -⟩ :=
    calabi_support_of_tail (I := I) g hEnorm q hq tail hRic
  refine ⟨ρ, hρs, hρx, hupper, hρev, hρgrad, hgradnorm, ?_⟩
  intro φ hφ hφ0 hφℓ
  -- `Δρ = Δ r_{σ(a)}` at `x`
  have hlapρ : laplacian (LeviCivita g) g ρ x =
      laplacian (LeviCivita g) g (branchRadius (I := I) g B) x := by
    have h := laplacian_add_const (I := I) (LeviCivita g) g (-a) hρev hρgrad
    have hfun : (fun y => -a + ρ y) = branchRadius (I := I) g B := by
      funext y
      simp only [hρdef]
      ring
    rw [hfun] at h
    exact h.symm
  have hlap := branchLap_le_ricci_integral_of_minimizing (I := I) g hEnorm (σ a) w ℓ hℓ hw1 B
    hsource hτmin φ hφ hφ0 hφℓ
  dsimp only at hlap
  rw [hτx] at hlap
  rw [hlapρ]
  refine hlap.trans_eq (intervalIntegral.integral_congr fun t _ => ?_)
  rw [← hτ]
  have hcv : curveVelocity (I := I) (fun s => σ (s + a)) t = curveVelocity (I := I) σ (t + a) := by
    have h := curveVelocity_comp_affine (I := I) σ 1 a t ((hσs _).mdifferentiableAt (by simp))
    have e1 : (fun s => σ (1 * s + a)) = (fun s => σ (s + a)) := by
      funext s
      rw [one_mul]
    rw [e1, one_mul, one_smul] at h
    exact h
  simp only
  rw [hcv, add_comm t a]
  rfl

/-- **The one-endpoint second variation bound for the squared distance.** In the setting of
`exists_tail_support`, if `w` is smooth and `w - d(O, ·)²` is locally maximal at `x = σ(r)`,
then for every smooth `φ` with `φ(0) = 0`, `φ(r - a) = 1`,
`Δw(x) ≤ 2 r ∫₀^{r-a} ((n - 1) φ'² - φ² Ric(σ'(a + t), σ'(a + t))) dt + 2`. -/
theorem laplacian_le_of_isLocalMax_sub_sq_tail (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (O : M) (u : TangentSpace I O)
    (hu : g.inner O u u = 1) (σ : ℝ → M) (hσ : σ = intrinsicGeodesic (I := I) g hEnorm O u)
    {r : ℝ} (hr : 0 < r) (hmin : riemannianEDist I O (σ r) = ENNReal.ofReal r)
    {a : ℝ} (ha : 0 < a) (har : a ≤ r / 2) {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w)
    (hmax : IsLocalMax (fun y => w y - (riemannianEDist I O y).toReal ^ 2) (σ r))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) (hφ1 : φ (r - a) = 1) :
    laplacian (LeviCivita g) g w (σ r) ≤
      2 * r * (∫ t in (0 : ℝ)..(r - a), ((Module.finrank ℝ E : ℝ) - 1) * deriv φ t ^ 2 -
        φ t ^ 2 * ricciTensor (I := I) g (σ (a + t)) (curveVelocity (I := I) σ (a + t))
          (curveVelocity (I := I) σ (a + t))) + 2 := by
  obtain ⟨ρ, hρs, hρx, hupper, hρev, hρgrad, hgradnorm, hlap⟩ :=
    exists_tail_support g hEnorm O u hu σ hσ hr hmin ha har
  have hmin' : IsLocalMin (fun y => ρ y * ρ y - w y) (σ r) := by
    filter_upwards [hupper, hmax] with y hy hmy
    have h0 : 0 ≤ (riemannianEDist I O y).toReal := ENNReal.toReal_nonneg
    have hsq : (riemannianEDist I O y).toReal ^ 2 ≤ ρ y * ρ y := by
      rw [sq]
      exact mul_le_mul hy hy h0 (h0.trans hy)
    have hx : ρ (σ r) * ρ (σ r) = (riemannianEDist I O (σ r)).toReal ^ 2 := by
      rw [hρx, hmin, ENNReal.toReal_ofReal hr.le, sq]
    change ρ (σ r) * ρ (σ r) - w (σ r) ≤ ρ y * ρ y - w y
    rw [hx]
    linarith
  have hcmp := laplacian_le_of_isLocalMin_sub (LeviCivita g) g (leviCivita_isMetricCompatible g)
    (BoundarylessManifold.isInteriorPoint (I := I)) ((hρs.mul hρs).of_le (by simp))
    ((hw _).of_le (by simp)) hmin'
  have hmul : laplacian (LeviCivita g) g (ρ * ρ) (σ r) = _ :=
    laplacian_mul_at (I := I) (LeviCivita g) g hρev hρev hρgrad hρgrad
  rw [hmul, hgradnorm, hρx] at hcmp
  have hl := hlap φ hφ hφ0 hφ1
  nlinarith

end Tail

section TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- **The diagonal case.** For any metric on a compact manifold, if `w₁ - d(·, x)²` and
`w₂ - d(x, ·)²` are locally maximal at `x`, then `Δw₁(x) + Δw₂(x) ≤ 4n`. -/
theorem laplacian_add_le_of_isLocalMax_sub_sqDist_self (g : SmoothRiemannianMetric I M)
    (x : M) {w₁ w₂ : M → ℝ} (hw₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ w₁) (hw₂ : ContMDiff I 𝓘(ℝ, ℝ) ∞ w₂)
    (hmax₁ : IsLocalMax (fun z => w₁ z - (riemannianEDistOf (I := I) g z x).toReal ^ 2) x)
    (hmax₂ : IsLocalMax (fun z => w₂ z - (riemannianEDistOf (I := I) g x z).toReal ^ 2) x) :
    laplacian (LeviCivita g) g w₁ x + laplacian (LeviCivita g) g w₂ x ≤
      4 * Module.finrank ℝ E := by
  have h := isLaplacianLEViscosityAt_sqDist_self g x
  have h₁ := h w₁ hw₁ (by simpa only [riemannianEDistOf_comm (I := I) g x] using hmax₁)
  have h₂ := h w₂ hw₂ hmax₂
  linarith

variable [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **The two-point second variation barrier** ([7, Theorem 3.5], spatial part). For
distinct points `x ≠ y` of a compact connected manifold with `d = d_g(x, y)`, there is a
unit-speed minimizing geodesic `σ` from `x` to `y = σ(d)` such that, whenever `w₁ - d(·, y)²`
is locally maximal at `x` and `w₂ - d(x, ·)²` is locally maximal at `y` (smooth `w₁, w₂`),
for every `ε > 0`
`Δw₁(x) + Δw₂(y) ≤ (n - 1)π²/2 + 4 - 2d ∫₀^d Ric(σ', σ') + ε`.
This is the barrier form of `(Δ_x + Δ_y) d² ≤ (n - 1)π²/2 + 4 - 2d ∫ Ric(σ', σ')` from the second
variation with the test fields `sin(π s / 2d) e_i` and `cos(π s / 2d) e_i`. -/
theorem exists_minimizingGeodesic_twoPoint_barrier (g : SmoothRiemannianMetric I M) {x y : M}
    (hxy : x ≠ y) :
    ∃ σ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ σ ∧ σ 0 = x ∧
      σ (riemannianEDistOf (I := I) g x y).toReal = y ∧
      (∀ s, g.inner (σ s) (curveVelocity (I := I) σ s) (curveVelocity (I := I) σ s) = 1) ∧
      ∀ w₁ w₂ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ w₁ → ContMDiff I 𝓘(ℝ, ℝ) ∞ w₂ →
        IsLocalMax (fun z => w₁ z - (riemannianEDistOf (I := I) g z y).toReal ^ 2) x →
        IsLocalMax (fun z => w₂ z - (riemannianEDistOf (I := I) g x z).toReal ^ 2) y →
        ∀ ε : ℝ, 0 < ε →
          laplacian (LeviCivita g) g w₁ x + laplacian (LeviCivita g) g w₂ y ≤
            ((Module.finrank ℝ E : ℝ) - 1) * Real.pi ^ 2 / 2 + 4 -
              2 * (riemannianEDistOf (I := I) g x y).toReal *
                (∫ s in (0 : ℝ)..(riemannianEDistOf (I := I) g x y).toReal,
                  ricciTensor (I := I) g (σ s) (curveVelocity (I := I) σ s)
                    (curveVelocity (I := I) σ s)) + ε := by
  classical
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := (RiemannianMetricComplete.of_compact g).complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g := fun y v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  have hdist : ∀ p q : M, riemannianEDistOf (I := I) g p q = riemannianEDist I p q :=
    fun p q => riemannianEDistOf_eq_riemannianEDist g hEnorm p q
  set d : ℝ := (riemannianEDistOf (I := I) g x y).toReal with hddef
  have hfin : riemannianEDist I x y ≠ ⊤ := riemannianEDist_ne_top (I := I) x y
  have hd : 0 < d := by
    rw [hddef, hdist]
    refine ENNReal.toReal_pos (fun h0 => hxy ?_) hfin
    exact riemannianEDist_eq_zero_imp_eq (I := I) x y h0
  obtain ⟨v, hexp, hlen⟩ := minExp_of_ne_top (I := I) g hEnorm x y hfin
  rw [← hdist, ← hddef] at hlen
  have hvv : g.inner x v v = d ^ 2 := by
    have h0 := Real.sq_sqrt (gInner_self_nonneg (I := I) g x v)
    rw [hlen] at h0
    exact h0.symm
  set u : TangentSpace I x := d⁻¹ • v with hudef
  have hu : g.inner x u u = 1 := by
    rw [hudef, gInner_smul_self (I := I) g x, hvv]
    field_simp
  set σ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm x u with hσdef
  have hσs : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := intrinsicGeodesic_contMDiff (I := I) g hEnorm x u
  have hσ0 : σ 0 = x := intrinsicGeodesic_zero (I := I) g hEnorm x u
  have hσd : σ d = y := by
    rw [hσdef, hudef, intrinsicGeo_smul_apply (I := I) g hEnorm x v, inv_mul_cancel₀ hd.ne',
      ← hexp, expMapIntrinsic_def]
  have hunit (s : ℝ) :
      g.inner (σ s) (curveVelocity (I := I) σ s) (curveVelocity (I := I) σ s) = 1 :=
    (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm x u s).trans hu
  refine ⟨σ, hσs, hσ0, hσd, hunit, ?_⟩
  intro w₁ w₂ hw₁ hw₂ hmax₁ hmax₂ ε hε
  -- the reversed geodesic from `y`
  set ū : TangentSpace I (σ d) := (-1 : ℝ) • curveVelocity (I := I) σ d with hūdef
  set σ' : ℝ → M := intrinsicGeodesic (I := I) g hEnorm (σ d) ū with hσ'def
  have hσ' : σ' = fun s => σ ((-1) * s + d) := by
    funext s
    rw [hσ'def, hūdef, intrinsicGeo_smul_apply (I := I) g hEnorm (σ d)]
    exact (congrFun (intrinsicGeodesic_continuation (I := I) g hEnorm x u d) ((-1) * s)).symm
  have hū : g.inner (σ d) ū ū = 1 := by
    rw [hūdef, gInner_smul_self (I := I) g (σ d), hunit d]
    norm_num
  have hσ'd : σ' d = x := by rw [hσ']; simp only [neg_mul, one_mul, neg_add_cancel, hσ0]
  have hdE : riemannianEDist I x y = ENNReal.ofReal d := by
    rw [hddef, hdist, ENNReal.ofReal_toReal hfin]
  have hmin_y : riemannianEDist I x (σ d) = ENNReal.ofReal d := by rw [hσd, hdE]
  have hmin_x : riemannianEDist I (σ d) (σ' d) = ENNReal.ofReal d := by
    rw [hσ'd, hσd, Manifold.riemannianEDist_comm, hdE]
  -- the choice of the split and the test function
  set R : ℝ → ℝ := fun s => ricciTensor (I := I) g (σ s) (curveVelocity (I := I) σ s)
    (curveVelocity (I := I) σ s) with hRdef
  have hRc : Continuous R := continuous_ricciTensor_curveVelocity g (hσs.of_le (by simp))
  have hm : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Module.finrank ℝ E := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    linarith
  obtain ⟨a, ha, had, hA⟩ := Real.exists_split_sin_bound hRc hd hm hε
  set ℓ : ℝ := d - a with hℓdef
  have hℓ : 0 < ℓ := by rw [hℓdef]; linarith
  set φ : ℝ → ℝ := fun t => Real.sin (Real.pi / (2 * ℓ) * t) with hφdef
  have hφs : ContDiff ℝ ∞ φ := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hφ0 : φ 0 = 0 := by simp [hφdef]
  have hφ1 : φ (d - a) = 1 := by
    simp only [hφdef, ← hℓdef]
    rw [show Real.pi / (2 * ℓ) * ℓ = Real.pi / 2 by field_simp, Real.sin_pi_div_two]
  -- the `y`-side tail bound
  have hmax₂' : IsLocalMax (fun z => w₂ z - (riemannianEDist I x z).toReal ^ 2) (σ d) := by
    rw [hσd]
    simpa only [hdist] using hmax₂
  have hy := laplacian_le_of_isLocalMax_sub_sq_tail g hEnorm x u hu σ hσdef hd hmin_y ha had
    hw₂ hmax₂' hφs hφ0 hφ1
  -- the `x`-side tail bound, along the reversed geodesic
  have hmax₁' : IsLocalMax (fun z => w₁ z - (riemannianEDist I (σ d) z).toReal ^ 2) (σ' d) := by
    rw [hσ'd, hσd]
    have e : ∀ z, riemannianEDistOf (I := I) g z y = riemannianEDist I y z := fun z => by
      rw [hdist, Manifold.riemannianEDist_comm]
    simpa only [e] using hmax₁
  have hx := laplacian_le_of_isLocalMax_sub_sq_tail g hEnorm (σ d) ū hū σ' hσ'def hd hmin_x ha
    had hw₁ hmax₁' hφs hφ0 hφ1
  rw [hσ'd] at hx
  rw [hσd] at hy
  have hxint : (∫ t in (0 : ℝ)..(d - a), ((Module.finrank ℝ E : ℝ) - 1) * deriv φ t ^ 2 -
      φ t ^ 2 * ricciTensor (I := I) g (σ' (a + t)) (curveVelocity (I := I) σ' (a + t))
        (curveVelocity (I := I) σ' (a + t))) =
      ∫ t in (0 : ℝ)..(d - a), ((Module.finrank ℝ E : ℝ) - 1) * deriv φ t ^ 2 -
        φ t ^ 2 * R (d - (a + t)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hcv : curveVelocity (I := I) (fun s => σ ((-1) * s + d)) (a + t) =
        (-1 : ℝ) • curveVelocity (I := I) σ ((-1) * (a + t) + d) :=
      curveVelocity_comp_affine (I := I) σ (-1) d (a + t) ((hσs _).mdifferentiableAt (by simp))
    rw [hσ', hcv]
    have he : (-1 : ℝ) * (a + t) + d = d - (a + t) := by ring
    simp only [map_smul, smul_apply, smul_eq_mul, hRdef]
    rw [he]
    ring_nf
    rfl
  rw [hxint] at hx
  have hy' : laplacian (LeviCivita g) g w₂ y ≤
      2 * d * (∫ t in (0 : ℝ)..(d - a), ((Module.finrank ℝ E : ℝ) - 1) * deriv φ t ^ 2 -
        φ t ^ 2 * R (a + t)) + 2 := hy
  have key : 2 * d * ((∫ t in (0 : ℝ)..(d - a), ((Module.finrank ℝ E : ℝ) - 1) * deriv φ t ^ 2 -
        φ t ^ 2 * R (a + t)) + ∫ t in (0 : ℝ)..(d - a),
          ((Module.finrank ℝ E : ℝ) - 1) * deriv φ t ^ 2 - φ t ^ 2 * R (d - (a + t))) ≤
      ((Module.finrank ℝ E : ℝ) - 1) * Real.pi ^ 2 / 2 - 2 * d * (∫ s in (0 : ℝ)..d, R s) + ε :=
    hA
  linarith

end TwoPoint

end RicciFlow.Geometry

end

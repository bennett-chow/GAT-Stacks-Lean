/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.ChartBallCapture
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-! # Ball capture through an immersed coordinate ball, for Hausdorff targets

`ChartBallCaptureStatement'` is `ChartBallCaptureStatement` (`ChartBallCapture.lean`) with
`[T2Space M]` added, and `chartBallCapture'` proves it.

*Why the Hausdorff hypothesis.* The unprimed statement is false: let `M` be the line with two
origins `0₁, 0₂` (charts the two copies of `ℝ`, metric `dx²`), and `Φ : ℝ → M` the inclusion
of the first copy, so `Φ^* g = |·|²`. The path `t ↦ ε sin (π t)`, read in the first copy for
`t ≤ 1/2` and in the second for `t ≥ 1/2`, is a smooth path from `0₁` to `0₂` of length `2ε`,
so `d_g(Φ 0, 0₂) = 0 < 1`, but `0₂ ∉ range Φ`. The primed sibling is faithful to the source:
every manifold in the papers is Hausdorff.

*Proof* (path lifting by uniform steps; do Carmo, Riemannian Geometry, Ch. VII, Lemma 3.3).
Take a `C¹` path `γ` from `Φ z` to `p` of length `L < √λ r` and put `ρ = L / √λ < r`.
* By the inverse function theorem (`dΦ` is injective by `Φ^* g ≥ λ`, and the dimensions
  agree), `Φ` has a smooth local inverse `ψ` near each point of `B(z, r)`; along a `C¹` curve
  `c` in the domain of `ψ` whose lift stays in `B(z, r)`, `√λ |ψ(c b) - ψ(c a)|` is at most the
  `g`-length of `c` (`ofReal_mul_norm_sub_le_metricPathELength`).
* Compactness of `B̄(z, ρ)` and the Hausdorff property (small `g`-balls lie in open sets) give
  one `δ > 0` such that every curve of `g`-length `< δ` starting at `Φ y`, `y ∈ B̄(z, ρ)`,
  lifts to an endpoint `y'` with `√λ |y' - y| ≤` its length (`exists_uniform_lift_step`).
* Cutting `[0, 1]` into `n` pieces of `g`-length `< δ` (absolute continuity of the integral)
  and lifting piece by piece gives `y` with `Φ y = p` and `√λ |y - z| ≤ L < √λ r`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Bundle
open scoped ContDiff Manifold ENNReal Topology

namespace RicciFlow.Geometry

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

universe u uE

section Statement

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Ball capture through an immersed coordinate ball, Hausdorff target.** For a Hausdorff
manifold `M` and `Φ : ℝ^d → M` (`d = dim M`) smooth on an open `U ⊇ B̄(z, r)` with
`λ |v|² ≤ (Φ^* g)_y(v, v)` for `y ∈ B̄(z, r)` (`λ > 0`), every `p ∈ M` with
`d_g(Φ z, p) < √λ r` is `Φ y` for some `y ∈ B̄(z, r)`.

This is `ChartBallCaptureStatement` with `[T2Space M]`; without it the statement is false
(the line with two origins; see the module docstring). Every manifold in the papers is
Hausdorff, so this sibling is the faithful form. -/
def ChartBallCaptureStatement' : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (Φ : EuclideanSpace ℝ (Fin d) → M)
    (U : Set (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d)) (r lam : ℝ),
    d = Module.finrank ℝ E → IsOpen U → ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Φ U → 0 < lam →
    Metric.closedBall z r ⊆ U →
    (∀ y ∈ Metric.closedBall z r, ∀ v,
      lam * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients g Φ y v v) →
    ∀ p : M, riemannianEDistOf (I := 𝓘(ℝ, E)) g (Φ z) p <
        ENNReal.ofReal (Real.sqrt lam * r) →
      ∃ y ∈ Metric.closedBall z r, Φ y = p

end Statement

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Inverse function theorem through a positive pull-back metric: if `Φ^* g` is positive
definite on an open `U` and `dim F = dim E`, then `Φ` agrees near each point of `U` with a
partial diffeomorphism. -/
theorem exists_partialDiffeomorph_of_pullback_pos
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : F → M} {U : Set F} (hU : IsOpen U)
    (hΦ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ Φ U)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    (hpos : ∀ y ∈ U, ∀ v : F, v ≠ 0 → 0 < pullbackMetricCoefficients g Φ y v v)
    {y : F} (hy : y ∈ U) :
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) F M ∞, y ∈ Ψ.source ∧ EqOn Φ Ψ Ψ.source := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hinv : ∀ x ∈ U, (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Φ x).IsInvertible := by
    intro x hx
    have hi : Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Φ x) := by
      refine (injective_iff_map_eq_zero (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Φ x)).mpr fun v hv => ?_
      by_contra hne
      have h : 0 < g.inner (Φ x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Φ x v)
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Φ x v) := hpos x hx v hne
      rw [hv] at h
      simp only [map_zero, lt_self_iff_false] at h
    let A : F ≃L[ℝ] E := ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Φ x).toLinearMap.linearEquivOfInjective
      hi hdim).toContinuousLinearEquiv
    exact ⟨A, rfl⟩
  exact hΦ.isLocalDiffeomorphOn_of_isInvertible_mfderiv hU (by simp) hinv ⟨y, hy⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The differential of a partial diffeomorphism inverts that of its inverse. -/
theorem mfderiv_apply_mfderiv_symm_apply
    (Ψ : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) F M ∞) {q : M} (hq : q ∈ Ψ.target) (w : E) :
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Ψ (Ψ.symm q) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Ψ.symm q w) = w := by
  have hsrc : Ψ.symm q ∈ Ψ.source := Ψ.map_target' hq
  have hloc : (fun q' => Ψ (Ψ.symm q')) =ᶠ[𝓝 q] id :=
    Filter.eventuallyEq_of_mem (Ψ.open_target.mem_nhds hq) fun q' hq' => Ψ.right_inv' hq'
  have hcomp := mfderiv_comp q (Ψ.mdifferentiableAt (by decide) hsrc)
    (Ψ.symm.mdifferentiableAt (by decide) hq)
  have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q' => Ψ (Ψ.symm q')) q w =
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Ψ (Ψ.symm q) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Ψ.symm q w) :=
    DFunLike.congr_fun hcomp w
  rw [hloc.mfderiv_eq, mfderiv_id] at h1
  exact h1.symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **Euclidean displacement of a lift.** If `Φ = Ψ` on `Ψ.source`, `λ |v|² ≤ (Φ^* g)(v, v)` on
`S`, and a `C¹` curve `c` on `[a, b]` stays in `Ψ.target` with `Ψ⁻¹ ∘ c` in `S`, then
`√λ |Ψ⁻¹(c b) - Ψ⁻¹(c a)|` is at most the `g`-length of `c` on `[a, b]`. -/
theorem ofReal_mul_norm_sub_le_metricPathELength
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (Ψ : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) F M ∞)
    {Φ : F → M} (hΦΨ : EqOn Φ Ψ Ψ.source) {S : Set F} {lam : ℝ} (hlam : 0 ≤ lam)
    (hlow : ∀ y ∈ S, ∀ v : F, lam * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients g Φ y v v)
    {c : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 c (Icc a b))
    (hcT : ∀ s ∈ Icc a b, c s ∈ Ψ.target) (hcS : ∀ s ∈ Icc a b, Ψ.symm (c s) ∈ S) :
    ENNReal.ofReal (Real.sqrt lam * ‖Ψ.symm (c b) - Ψ.symm (c a)‖) ≤
      metricPathELength (I := 𝓘(ℝ, E)) g c a b := by
  set σ : ℝ → F := fun s => Ψ.symm (c s) with hσ
  have hσM : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 σ (Icc a b) :=
    (Ψ.symm.contMDiffOn_toFun.of_le (by simp)).comp hc fun s hs => hcT s hs
  have hσC : ContDiffOn ℝ 1 σ (Icc a b) := contMDiffOn_iff_contDiffOn.mp hσM
  have hE := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hσC hab
  have hpt : ∀ t ∈ Ioo a b, ENNReal.ofReal (Real.sqrt lam) * ‖derivWithin σ (Icc a b) t‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (g.inner (c t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t 1)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t 1))) := by
    intro t ht
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    have hts : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t :=
      (hc.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
    have hq := hcT t hts
    have hψd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) Ψ.symm (c t) :=
      Ψ.symm.mdifferentiableAt (by decide) hq
    set w : E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t 1 with hw
    set u : F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Ψ.symm (c t) w with hu
    have hder : deriv σ t = u := by
      have h1 := mfderiv_comp t hψd hcd
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) σ t = fderiv ℝ σ t := mfderiv_eq_fderiv
      rw [← fderiv_apply_one_eq_deriv, ← h2]
      exact DFunLike.congr_fun h1 1
    have hsrc : Ψ.symm (c t) ∈ Ψ.source := Ψ.map_target' hq
    have hev : Φ =ᶠ[𝓝 (Ψ.symm (c t))] Ψ :=
      Filter.eventuallyEq_of_mem (Ψ.open_source.mem_nhds hsrc) hΦΨ
    have hΦu : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Φ (Ψ.symm (c t)) u = w := by
      rw [hev.mfderiv_eq]
      exact mfderiv_apply_mfderiv_symm_apply Ψ hq w
    have hΦpt : Φ (Ψ.symm (c t)) = c t := (hΦΨ hsrc).trans (Ψ.right_inv' hq)
    have hl : lam * ‖u‖ ^ 2 ≤ g.inner (Φ (Ψ.symm (c t)))
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Φ (Ψ.symm (c t)) u)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Φ (Ψ.symm (c t)) u) := hlow _ (hcS t hts) u
    rw [hΦu, hΦpt] at hl
    rw [hder, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul hlam]
    exact Real.sqrt_le_sqrt hl
  have hint : ENNReal.ofReal (Real.sqrt lam) * ∫⁻ x in Icc a b, ‖derivWithin σ (Icc a b) x‖ₑ ≤
      metricPathELength (I := 𝓘(ℝ, E)) g c a b := by
    rw [metricPathELength_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← restrict_Ioo_eq_restrict_Icc]
    exact setLIntegral_mono' measurableSet_Ioo hpt
  calc ENNReal.ofReal (Real.sqrt lam * ‖σ b - σ a‖)
      = ENNReal.ofReal (Real.sqrt lam) * ‖σ b - σ a‖ₑ := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm]
    _ ≤ _ := mul_le_mul' le_rfl hE
    _ ≤ _ := hint

omit [FiniteDimensional ℝ E] in
/-- Additivity of the `g`-length of a curve over adjacent intervals. -/
theorem metricPathELength_add_adjacent (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : ℝ → M)
    {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b) :
    metricPathELength (I := 𝓘(ℝ, E)) g c a s + metricPathELength (I := 𝓘(ℝ, E)) g c s b =
      metricPathELength (I := 𝓘(ℝ, E)) g c a b := by
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  exact Manifold.pathELength_add has hsb

omit [FiniteDimensional ℝ E] in
/-- A curve of finite `g`-length on `[0, 1]` splits into `n` equal time pieces of `g`-length
`< δ` (absolute continuity of the integral). -/
theorem exists_partition_metricPathELength_lt (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {c : ℝ → M} (hfin : metricPathELength (I := 𝓘(ℝ, E)) g c 0 1 ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ ∀ i : ℕ, i < n →
      metricPathELength (I := 𝓘(ℝ, E)) g c ((i : ℝ) / n) (((i : ℝ) + 1) / n) <
        ENNReal.ofReal δ := by
  set f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.sqrt (g.inner (c t)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t 1))) with hf
  have hℓ : ∀ a b : ℝ, metricPathELength (I := 𝓘(ℝ, E)) g c a b = ∫⁻ t in Ioo a b, f t :=
    fun a b => metricPathELength_eq g c a b
  rw [hℓ] at hfin
  obtain ⟨η, hη, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) hfin (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hη.ne'
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hn
    · exact h
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  refine ⟨n, hn0, fun i hi => ?_⟩
  have hi0 : (0 : ℝ) ≤ (i : ℝ) / n := by positivity
  have hi1 : ((i : ℝ) + 1) / n ≤ 1 := by
    rw [div_le_one hnR]
    exact_mod_cast hi
  have hsub : Ioo ((i : ℝ) / n) (((i : ℝ) + 1) / n) ⊆ Ioo 0 1 := Ioo_subset_Ioo hi0 hi1
  rw [hℓ]
  have heq : ∫⁻ t in Ioo ((i : ℝ) / n) (((i : ℝ) + 1) / n), f t =
      ∫⁻ t in Ioo ((i : ℝ) / n) (((i : ℝ) + 1) / n), f t ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub]
  rw [heq]
  apply hsmall
  calc (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo ((i : ℝ) / n) (((i : ℝ) + 1) / n))
      ≤ volume (Ioo ((i : ℝ) / n) (((i : ℝ) + 1) / n)) := Measure.restrict_apply_le _ _
    _ = (n : ℝ≥0∞)⁻¹ := by
      rw [Real.volume_Ioo, show ((i : ℝ) + 1) / n - (i : ℝ) / n = (n : ℝ)⁻¹ by ring,
        ENNReal.ofReal_inv_of_pos hnR, ENNReal.ofReal_natCast]
    _ < η := hn

variable [T2Space M]

/-- **Local lifting step.** Near each point `x` of an open `B ⊆ U` on which
`λ |v|² ≤ (Φ^* g)(v, v)` there are `δ > 0` and a neighbourhood `N` of `x` such that every
`C¹` curve of `g`-length `< δ` from `Φ y`, `y ∈ N`, ends at some `Φ y'` with
`√λ |y' - y| ≤` its length. -/
theorem exists_local_lift_step (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : F → M}
    {U B : Set F} (hU : IsOpen U) (hB : IsOpen B) (hBU : B ⊆ U)
    (hΦ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ Φ U) (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    {lam : ℝ} (hlam : 0 < lam)
    (hlow : ∀ y ∈ B, ∀ v : F, lam * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients g Φ y v v)
    {x : F} (hx : x ∈ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ (c : ℝ → M) (a b : ℝ), a ≤ b →
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 c (Icc a b) → c a = Φ y →
      metricPathELength (I := 𝓘(ℝ, E)) g c a b < ENNReal.ofReal δ →
      ∃ y' : F, Φ y' = c b ∧
        ENNReal.ofReal (Real.sqrt lam * ‖y' - y‖) ≤
          metricPathELength (I := 𝓘(ℝ, E)) g c a b := by
  have hpos : ∀ y ∈ U ∩ B, ∀ v : F, v ≠ 0 → 0 < pullbackMetricCoefficients g Φ y v v :=
    fun y hy v hv => lt_of_lt_of_le (mul_pos hlam (pow_pos (norm_pos_iff.mpr hv) 2))
      (hlow y hy.2 v)
  obtain ⟨Ψ, hxs, hΦΨ⟩ := exists_partialDiffeomorph_of_pullback_pos g (hU.inter hB)
    (hΦ.mono inter_subset_left) hdim hpos ⟨hBU hx, hx⟩
  have hcont : ContinuousOn (Ψ.symm : M → F) Ψ.target :=
    Ψ.symm.contMDiffOn_toFun.continuousOn
  set W : Set M := Ψ.target ∩ (Ψ.symm : M → F) ⁻¹' B with hW
  have hWo : IsOpen W := hcont.isOpen_inter_preimage Ψ.open_target hB
  have hΦx : Φ x = Ψ x := hΦΨ hxs
  have hxx : Ψ.symm (Ψ x) = x := Ψ.left_inv' hxs
  have hxW : Φ x ∈ W := by
    refine ⟨?_, ?_⟩
    · rw [hΦx]
      exact Ψ.map_source' hxs
    · change Ψ.symm (Φ x) ∈ B
      rw [hΦx, hxx]
      exact hx
  obtain ⟨ε, hε, hεW⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_pos_riemannianClosedBallOf_subset_of_mem_nhds
      g (Φ x) (hWo.mem_nhds hxW)
  have hcontd : ContinuousAt (fun y => riemannianEDistOf (I := 𝓘(ℝ, E)) g (Φ x) (Φ y)) x := by
    have h1 : Continuous fun q : M => riemannianEDistOf (I := 𝓘(ℝ, E)) g (Φ x) q :=
      Riemannian.continuous_riemannianEDist g (Φ x)
    exact h1.continuousAt.comp (hΦ.continuousOn.continuousAt (hU.mem_nhds (hBU hx)))
  have h0 : riemannianEDistOf (I := 𝓘(ℝ, E)) g (Φ x) (Φ x) < ENNReal.ofReal (ε / 2) := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (half_pos hε)
  refine ⟨ε / 2, half_pos hε, Ψ.source ∩
    {y | riemannianEDistOf (I := 𝓘(ℝ, E)) g (Φ x) (Φ y) < ENNReal.ofReal (ε / 2)},
    inter_mem (Ψ.open_source.mem_nhds hxs) (hcontd (gt_mem_nhds h0)), ?_⟩
  rintro y ⟨hys, hyd⟩ c a b hab hc hca hlen
  have hstay : ∀ s ∈ Icc a b, c s ∈ W := by
    intro s hs
    apply hεW
    change riemannianEDistOf (I := 𝓘(ℝ, E)) g (Φ x) (c s) ≤ ENNReal.ofReal ε
    have h1 := riemannianEDistOf_triangle g (Φ x) (c a) (c s)
    have h2 : riemannianEDistOf (I := 𝓘(ℝ, E)) g (c a) (c s) ≤
        metricPathELength (I := 𝓘(ℝ, E)) g c a b :=
      (edistOf_le_metricPathELength g hs.1 (hc.mono (Icc_subset_Icc le_rfl hs.2))).trans
        (metricPathELength_mono g c le_rfl hs.2)
    rw [hca] at h1 h2
    calc _ ≤ _ := h1
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        add_le_add (le_of_lt hyd) (h2.trans hlen.le)
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  have hya : Ψ.symm (c a) = y := by
    rw [hca, hΦΨ hys]
    exact Ψ.left_inv' hys
  have hbound := ofReal_mul_norm_sub_le_metricPathELength g Ψ hΦΨ hlam.le hlow hab hc
    (fun s hs => (hstay s hs).1) (fun s hs => (hstay s hs).2)
  rw [hya] at hbound
  refine ⟨Ψ.symm (c b), ?_, hbound⟩
  have hb := (hstay b ⟨hab, le_rfl⟩).1
  have hm : Ψ.symm (c b) ∈ Ψ.source := Ψ.map_target' hb
  exact (hΦΨ hm).trans (Ψ.right_inv' hb)

/-- A positive lower bound of finitely many positive numbers. -/
theorem exists_pos_le_of_finset' {α : Type*} (t : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ t, 0 < f x) : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ t, η ≤ f x := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a t _ ih =>
    obtain ⟨η, h1, h2⟩ := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    refine ⟨min η (f a), lt_min h1 (hf a (Finset.mem_insert_self a t)), ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h2 x hx)

/-- **Uniform lifting step on a compact set.** Under the hypotheses of
`exists_local_lift_step`, for a compact `K ⊆ B` one `δ > 0` serves all points of `K`. -/
theorem exists_uniform_lift_step (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : F → M}
    {U B : Set F} (hU : IsOpen U) (hB : IsOpen B) (hBU : B ⊆ U)
    (hΦ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ Φ U) (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    {lam : ℝ} (hlam : 0 < lam)
    (hlow : ∀ y ∈ B, ∀ v : F, lam * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients g Φ y v v)
    {K : Set F} (hK : IsCompact K) (hKB : K ⊆ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, ∀ (c : ℝ → M) (a b : ℝ), a ≤ b →
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 c (Icc a b) → c a = Φ y →
      metricPathELength (I := 𝓘(ℝ, E)) g c a b < ENNReal.ofReal δ →
      ∃ y' : F, Φ y' = c b ∧
        ENNReal.ofReal (Real.sqrt lam * ‖y' - y‖) ≤
          metricPathELength (I := 𝓘(ℝ, E)) g c a b := by
  classical
  have hloc := fun x (hx : x ∈ K) =>
    exists_local_lift_step g hU hB hBU hΦ hdim hlam hlow (hKB hx)
  choose δ hδ N hN hP using hloc
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' N hN
  obtain ⟨η, hη, hηle⟩ := exists_pos_le_of_finset' t (fun x => δ x x.2) fun x _ => hδ x x.2
  refine ⟨η, hη, ?_⟩
  intro y hy c a b hab hc hca hlen
  obtain ⟨x, hxt, hyN⟩ := mem_iUnion₂.mp (ht hy)
  exact hP x x.2 y hyN c a b hab hc hca
    (hlen.trans_le (ENNReal.ofReal_le_ofReal (hηle x hxt)))

end Generic

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Ball capture through an immersed coordinate ball, Hausdorff target**
(`ChartBallCaptureStatement'`; see the module docstring). -/
theorem chartBallCapture' : ChartBallCaptureStatement'.{u} E := by
  intro d M _ _ _ _ g Φ U z r lam hd hU hΦ hlam hball hlow p hp
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_edistOf_lt (I := 𝓘(ℝ, E)) g hp
  have hfin : metricPathELength (I := 𝓘(ℝ, E)) g γ 0 1 ≠ ⊤ := ne_top_of_lt hlen
  set L := (metricPathELength (I := 𝓘(ℝ, E)) g γ 0 1).toReal with hL
  have hLeq : ENNReal.ofReal L = metricPathELength (I := 𝓘(ℝ, E)) g γ 0 1 :=
    ENNReal.ofReal_toReal hfin
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hLr : L < Real.sqrt lam * r := by
    have h := hlen
    rw [← hLeq] at h
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp h).1
  set ρ := L / Real.sqrt lam with hρ
  have hρr : ρ < r := by
    rw [hρ, div_lt_iff₀ hsl, mul_comm]
    exact hLr
  have hKB : Metric.closedBall z ρ ⊆ Metric.ball z r := Metric.closedBall_subset_ball hρr
  have hBU : Metric.ball z r ⊆ U := Metric.ball_subset_closedBall.trans hball
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    exact hd
  obtain ⟨δ, hδ, hstep⟩ := exists_uniform_lift_step g hU Metric.isOpen_ball hBU hΦ hdim hlam
    (fun y hy v => hlow y (Metric.ball_subset_closedBall hy) v) (isCompact_closedBall z ρ) hKB
  obtain ⟨n, hn, hpart⟩ := exists_partition_metricPathELength_lt g hfin hδ
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have key : ∀ i : ℕ, i ≤ n → ∃ y, Φ y = γ ((i : ℝ) / n) ∧
      ENNReal.ofReal (Real.sqrt lam * ‖y - z‖) ≤
        metricPathELength (I := 𝓘(ℝ, E)) g γ 0 ((i : ℝ) / n) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨z, by simp [hγ0], by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨y, hy, hyb⟩ := ih (Nat.le_of_succ_le hi)
      have hi0 : (0 : ℝ) ≤ (i : ℝ) / n := by positivity
      have hi1 : ((i : ℝ) + 1) / n ≤ 1 := by
        rw [div_le_one hnR]
        exact_mod_cast hi
      have hii : (i : ℝ) / n ≤ ((i : ℝ) + 1) / n := by
        apply div_le_div_of_nonneg_right _ hnR.le
        linarith
      have hyK : y ∈ Metric.closedBall z ρ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 : ENNReal.ofReal (Real.sqrt lam * ‖y - z‖) ≤ ENNReal.ofReal L :=
          hyb.trans ((metricPathELength_mono g γ le_rfl (hii.trans hi1)).trans hLeq.ge)
        rw [ENNReal.ofReal_le_ofReal_iff hL0] at h1
        rw [hρ, le_div_iff₀ hsl]
        linarith [mul_comm (Real.sqrt lam) ‖y - z‖]
      obtain ⟨y', hy', hy'b⟩ := hstep y hyK γ _ _ hii (hγ.mono (Icc_subset_Icc hi0 hi1))
        hy.symm (hpart i (Nat.lt_of_succ_le hi))
      rw [Nat.cast_succ]
      refine ⟨y', hy', ?_⟩
      calc ENNReal.ofReal (Real.sqrt lam * ‖y' - z‖)
          ≤ ENNReal.ofReal (Real.sqrt lam * ‖y' - y‖) +
              ENNReal.ofReal (Real.sqrt lam * ‖y - z‖) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub y' y z) hsl.le
        _ ≤ metricPathELength (I := 𝓘(ℝ, E)) g γ ((i : ℝ) / n) (((i : ℝ) + 1) / n) +
              metricPathELength (I := 𝓘(ℝ, E)) g γ 0 ((i : ℝ) / n) := add_le_add hy'b hyb
        _ = _ := by
          rw [add_comm]
          exact metricPathELength_add_adjacent g γ hi0 hii
  obtain ⟨y, hy, hyb⟩ := key n le_rfl
  rw [div_self hnR.ne'] at hy hyb
  rw [hγ1] at hy
  refine ⟨y, ?_, hy⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h1 : ENNReal.ofReal (Real.sqrt lam * ‖y - z‖) ≤ ENNReal.ofReal L := hyb.trans hLeq.ge
  rw [ENNReal.ofReal_le_ofReal_iff hL0] at h1
  exact (lt_of_mul_lt_mul_left (h1.trans_lt hLr) hsl.le).le

end RicciFlow.Geometry

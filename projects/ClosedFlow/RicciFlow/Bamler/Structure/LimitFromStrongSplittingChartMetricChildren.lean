/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartMetricBound
import DifferentialGeometry.Geometry.Comparison.OpenEmbeddingBallCapture
import DifferentialGeometry.Geometry.Comparison.OpenEmbeddingBallCompactness
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
import DifferentialGeometry.Topology.Manifold.OpenSubtype
import DifferentialGeometry.Topology.Manifold.InverseFunction
import DifferentialGeometry.Geometry.Metric.Euclidean

/-! # The children of the chart metric family bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem
`Thm_limit_from_strong_splitting` (line 5331), "by standard local derivative estimates".
We treat the two children of `ricciFlowChartMetricFamilyBound_of_children`
(`LimitFromStrongSplittingChartMetricBound.lean`).

## Main results

* `exp_mul_le_of_abs_derivWithin_le`: the exponential comparison on a closed interval, with
  one-sided derivatives at the ends.
* `chartMetric_eventually_lower`: eventual uniform ellipticity
  `λ ‖v‖² ≤ gᵢ(b)(dΦᵢ v, dΦᵢ v)` on `closure U` and the closed window
  `[sᵢ - ρ², sᵢ + ρ²]`, from the `C⁰` convergence at `sᵢ` and the curvature bound.
* `chartMetricUniformBall`: `ChartMetricUniformBallStatement E`, proved. Eventually `Φᵢ` is
  an injective local diffeomorphism on `U` (inverse function theorem, `d = dim`); the ball
  capture through it (`ball_subset_image_of_metric_lower_on_opens`) with the Euclidean metric
  on the source gives the inclusion, and
  `isCompact_riemannianClosedBallOf_of_metric_lower_on_opens` gives compactness.
* `hamiltonChartMetricDerivative_of_tensor`: `HamiltonChartMetricDerivativeStatement E` over
  the named child `HamiltonChartMetricTensorStatement E`, Hamilton's lemma for the
  bilinear-form valued family `chartMetricTensorFamily` of `(σ, z)` alone. The vector slots
  are removed by two Leibniz bounds (`norm_iteratedFDeriv_apply_le`) and the composition
  with the projection `(σ, z, v, w) ↦ (σ, z)` (`chartMetric_norm_iteratedFDeriv_comp_clm_le`).
* `ricciFlowChartMetricFamilyBound_of_tensor`: `RicciFlowChartMetricFamilyBoundStatement E`
  over `HamiltonChartMetricTensorStatement E` alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.ParabolicInterior
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Exponential comparison on a closed interval -/

/-- **Exponential two-sided comparison on a closed interval.** If `f` has derivative `f'`
within `[a, b]` at every point of `[a, b]` and `|f'| ≤ c f` there, then
`f t ≥ e^{-c |t - t₀|} f t₀` for any two points of `[a, b]`. -/
theorem exp_mul_le_of_abs_derivWithin_le {f f' : ℝ → ℝ} {a b c t₀ t : ℝ}
    (hf : ∀ τ ∈ Icc a b, HasDerivWithinAt f (f' τ) (Icc a b) τ)
    (hb : ∀ τ ∈ Icc a b, |f' τ| ≤ c * f τ)
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) :
    Real.exp (-(c * |t - t₀|)) * f t₀ ≤ f t := by
  have hcf : ContinuousOn f (Icc a b) := fun τ hτ => (hf τ hτ).continuousWithinAt
  have hint : ∀ τ ∈ Ioo a b, HasDerivAt f (f' τ) τ := fun τ hτ =>
    (hf τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
  rcases le_total t₀ t with h | h
  · have hsub : Icc t₀ t ⊆ Icc a b := Icc_subset_Icc ht₀.1 ht.2
    have hsub' : interior (Icc t₀ t) ⊆ Ioo a b := by
      rw [interior_Icc]; exact Ioo_subset_Ioo ht₀.1 ht.2
    have hmono : MonotoneOn (fun τ => Real.exp (c * τ) * f τ) (Icc t₀ t) := by
      have hd : ∀ τ ∈ interior (Icc t₀ t), HasDerivAt (fun τ => Real.exp (c * τ) * f τ)
          (Real.exp (c * τ) * c * f τ + Real.exp (c * τ) * f' τ) τ := by
        intro τ hτ
        have h1 := ((hasDerivAt_id τ).const_mul c).exp
        simp only [id, mul_one] at h1
        exact h1.mul (hint τ (hsub' hτ))
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          (hcf.mono hsub))
        (fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ => ?_)
      rw [(hd τ hτ).deriv]
      have h2 := hb τ (Ioo_subset_Icc_self (hsub' hτ))
      have h3 : -(c * f τ) ≤ f' τ := (neg_le_neg h2).trans (neg_abs_le _)
      have h4 := Real.exp_pos (c * τ)
      nlinarith
    have hm := hmono ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    simp only at hm
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    calc Real.exp (-(c * (t - t₀))) * f t₀
        = Real.exp (-(c * t)) * (Real.exp (c * t₀) * f t₀) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(c * t)) * (Real.exp (c * t) * f t) :=
          mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
      _ = f t := by rw [← mul_assoc, ← Real.exp_add]; simp
  · have hsub : Icc t t₀ ⊆ Icc a b := Icc_subset_Icc ht.1 ht₀.2
    have hsub' : interior (Icc t t₀) ⊆ Ioo a b := by
      rw [interior_Icc]; exact Ioo_subset_Ioo ht.1 ht₀.2
    have hanti : AntitoneOn (fun τ => Real.exp (-(c * τ)) * f τ) (Icc t t₀) := by
      have hd : ∀ τ ∈ interior (Icc t t₀), HasDerivAt (fun τ => Real.exp (-(c * τ)) * f τ)
          (Real.exp (-(c * τ)) * (-c) * f τ + Real.exp (-(c * τ)) * f' τ) τ := by
        intro τ hτ
        have h1 := (((hasDerivAt_id τ).const_mul c).neg).exp
        simp only [id, mul_one] at h1
        exact h1.mul (hint τ (hsub' hτ))
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).mul
          (hcf.mono hsub))
        (fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ => ?_)
      rw [(hd τ hτ).deriv]
      have h2 := hb τ (Ioo_subset_Icc_self (hsub' hτ))
      have h3 : f' τ ≤ c * f τ := (le_abs_self _).trans h2
      have h4 := Real.exp_pos (-(c * τ))
      nlinarith
    have hm := hanti ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    simp only at hm
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    calc Real.exp (-(c * -(t - t₀))) * f t₀
        = Real.exp (c * t) * (Real.exp (-(c * t₀)) * f t₀) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (c * t) * (Real.exp (-(c * t)) * f t) :=
          mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
      _ = f t := by rw [← mul_assoc, ← Real.exp_add]; simp


/-! ## Generic derivative bounds -/

/-- A finite family of reals has a common nonnegative upper bound on `{0, …, m}`. -/
theorem exists_nonneg_bound_le (m : ℕ) (C : ℕ → ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ j ≤ m, C j ≤ C' :=
  ⟨∑ j ∈ Finset.range (m + 1), |C j|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun _ hj => (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))⟩

/-- **Leibniz bound for `y ↦ f y (v y)`** on a subset `Q` of an open set where `f` and `v`
are smooth: derivative bounds of order `≤ m` for `f` and `v` on `Q` give derivative bounds
of order `≤ m` for `y ↦ f y (v y)` on `Q`. -/
theorem norm_iteratedFDeriv_apply_le {D X Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set D} (hS : IsOpen S) {f : D → X →L[ℝ] Y} {v : D → X} (hf : ContDiffOn ℝ ∞ f S)
    (hv : ContDiffOn ℝ ∞ v S) {Q : Set D} (hQ : Q ⊆ S) {m : ℕ} {Cf Cv : ℝ}
    (hCf : ∀ j ≤ m, ∀ x ∈ Q, ‖iteratedFDeriv ℝ j f x‖ ≤ Cf)
    (hCv : ∀ j ≤ m, ∀ x ∈ Q, ‖iteratedFDeriv ℝ j v x‖ ≤ Cv) (hCf0 : 0 ≤ Cf) (hCv0 : 0 ≤ Cv) :
    ∀ j ≤ m, ∀ x ∈ Q, ‖iteratedFDeriv ℝ j (fun y => f y (v y)) x‖ ≤
      ‖ContinuousLinearMap.id ℝ (X →L[ℝ] Y)‖ * (2 ^ m * (Cf * Cv)) := by
  intro j hj x hx
  have hxS := hQ hx
  have h := (ContinuousLinearMap.id ℝ (X →L[ℝ] Y)).norm_iteratedFDerivWithin_le_of_bilinear
    hf hv hS.uniqueDiffOn hxS (n := j) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen j hS hxS] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f S x‖ *
        ‖iteratedFDerivWithin ℝ (j - i) v S x‖
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (Cf * Cv) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [iteratedFDerivWithin_of_isOpen i hS hxS,
          iteratedFDerivWithin_of_isOpen (j - i) hS hxS, ← mul_assoc]
        gcongr
        · exact hCf i (hij.trans hj) x hx
        · exact hCv (j - i) ((Nat.sub_le j i).trans hj) x hx
    _ = 2 ^ j * (Cf * Cv) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose j
    _ ≤ 2 ^ m * (Cf * Cv) := by
        gcongr
        · norm_num

/-- **Derivatives of a composition with a continuous linear map on the right**, at a point
mapped into an open set where the outer function is smooth. -/
theorem chartMetric_norm_iteratedFDeriv_comp_clm_le {D P Z : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {S : Set P} (hS : IsOpen S) {H : P → Z} (hH : ContDiffOn ℝ ∞ H S)
    (pr : D →L[ℝ] P) {x : D} (hx : pr x ∈ S) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (H ∘ pr) x‖ ≤ ‖iteratedFDeriv ℝ j H (pr x)‖ * ‖pr‖ ^ j := by
  have hW : IsOpen (pr ⁻¹' S) := hS.preimage pr.continuous
  rw [← iteratedFDerivWithin_of_isOpen j hW hx,
    pr.iteratedFDerivWithin_comp_right hH hS.uniqueDiffOn hW.uniqueDiffOn hx
      (by exact_mod_cast le_top),
    ← iteratedFDerivWithin_of_isOpen j hS hx]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp [Finset.prod_const]

/-! ## The chart metric tensor family -/

section ChartTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The chart metric tensor family `(σ, z) ↦ Φ^* g(s + σ)_z`, the bilinear form on `ℝ^d`
whose matrix is Hamilton's `g_{ab}(σ, z)` in the coordinates `Φ`. Its values on `(v, w)` are
`chartMetricFamily g s Φ (σ, z, v, w)`. -/
def chartMetricTensorFamily (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (s : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → M) :
    ℝ × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
  fun p => ((g (s + p.1)).inner (Φ p.2) : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp
    (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ p.2 : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
    (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ p.2 : EuclideanSpace ℝ (Fin d) →L[ℝ] E)

/-- **Smoothness of the chart metric tensor family** at a point where the metric family is
jointly smooth and `Φ` is smooth (the first half of `chartMetricFamily_contDiffAt`). -/
theorem chartMetricTensorFamily_contDiffAt (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (s : ℝ) (Φ : EuclideanSpace ℝ (Fin d) → M) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (hg : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (s + p.1, Φ p.2))
    (hΦ : ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ Φ p.2) :
    ContDiffAt ℝ ∞ (chartMetricTensorFamily g s Φ) p := by
  have hD : ContMDiffAt (𝓡 d) (𝓘(ℝ, E).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] E)) ∞
      (fun y => (⟨Φ y, mfderiv (𝓡 d) 𝓘(ℝ, E) Φ y⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin d) →L[ℝ] E)
          (fun m => Bundle.Trivial M (EuclideanSpace ℝ (Fin d)) m →L[ℝ]
            TangentSpace 𝓘(ℝ, E) m))) p.2 := by
    rw [contMDiffAt_hom_bundle]
    refine ⟨hΦ, ?_⟩
    have hd := hΦ.mfderiv_const (m := ∞) (by simp)
    apply hd.congr_of_eventuallyEq
    filter_upwards [] with y
    ext v
    simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_def]
    rfl
  have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) (𝓡 d) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p.2) p :=
    (contDiff_snd.contMDiff (n := ∞)).contMDiffAt
  have hDp := ContMDiffAt.comp (x := p) hD hsnd
  have hmap : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (s + p.1, Φ p.2)) p :=
    ContMDiffAt.prodMk ((contDiff_const.add contDiff_fst).contMDiff.contMDiffAt)
      (ContMDiffAt.comp (x := p) hΦ hsnd)
  have hG := ContMDiffAt.comp (x := p) hg hmap
  have hB := hG.clm_bundle_bilinearComp
    (U₁ := TangentSpace 𝓘(ℝ, E)) (U₂ := TangentSpace 𝓘(ℝ, E)) (U₃ := Bundle.Trivial M ℝ)
    (U₄ := Bundle.Trivial M (EuclideanSpace ℝ (Fin d)))
    (U₅ := Bundle.Trivial M (EuclideanSpace ℝ (Fin d))) hDp hDp
  have h := (contMDiffAt_totalSpace.mp hB).2.contDiffAt
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [] with y
  ext v w
  simp [chartMetricTensorFamily, hom_trivializationAt_apply,
    ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_apply]

end ChartTensor

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Uniform ellipticity on the closed window -/

/-- **Eventual uniform ellipticity on `closure U` and the closed window.** The `C⁰`
convergence at `sᵢ` to the positive definite `G∞` gives `gᵢ(sᵢ)(dΦᵢ v, dΦᵢ v) ≥ (m/2)‖v‖²`
on `closure U`; along the flow `|∂_t g(u, u)| ≤ 2|n - 1| A g(u, u)` on `Φᵢ(closure U)`, so
`gᵢ(b) ≥ e^{-2|n-1|Aρ²} gᵢ(sᵢ)` for every `b ∈ [sᵢ - ρ², sᵢ + ρ²]`. -/
theorem chartMetric_eventually_lower (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (s : ℕ → ℝ) (ρ : ℝ) (d : ℕ)
    (Φ : ∀ i, EuclideanSpace ℝ (Fin d) → M i) (U V : Set (EuclideanSpace ℝ (Fin d)))
    (Ginf : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      ℝ)
    (hUc : IsCompact (closure U)) (hUV : closure U ⊆ V)
    (hflow : ∀ᶠ i in atTop, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i)
      (Icc (s i - ρ ^ 2) (s i + ρ ^ 2)))
    (hG : ContDiffOn ℝ ∞ Ginf (V ×ˢ univ))
    (hGpos : ∀ z ∈ V, ∀ v, v ≠ 0 → 0 < Ginf (z, v, v))
    (hconv : MapCPConvergenceOn
      (closure U ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) 0
      (fun i q => (g i (s i)).inner (Φ i q.1)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.1) (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.2))
      Ginf)
    (hcurv : ∃ A : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closure U, ∀ σ ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2),
      Real.sqrt (normSq0S (g i σ) (Φ i z) 4 (metricRm04At (g i σ) (Φ i z))) ≤ A) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop, ∀ z ∈ closure U,
      ∀ b ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2), ∀ v : EuclideanSpace ℝ (Fin d),
        lam * ‖v‖ ^ 2 ≤ (g i b).inner (Φ i z) (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) z v)
          (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) z v) := by
  obtain ⟨A, hA⟩ := hcurv
  set c : ℝ := 2 * (|(Module.finrank ℝ E : ℝ) - 1| * max A 0) with hc
  have hc0 : 0 ≤ c := by positivity
  have hcont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => Ginf (p.1, p.2, p.2))
      (closure U ×ˢ Metric.sphere 0 1) :=
    hG.continuousOn.comp (Continuous.continuousOn (by fun_prop))
      (fun p hp => ⟨hUV hp.1, mem_univ _⟩)
  obtain ⟨m, hm0, hm⟩ := (hUc.prod (isCompact_sphere 0 1)).exists_forall_le' hcont
    (a := 0) (fun p hp => hGpos p.1 (hUV hp.1) p.2 (by
      intro h0
      have h1 := hp.2
      simp [h0] at h1))
  obtain ⟨k0, hk0⟩ := hconv (m / 2) (half_pos hm0)
  refine ⟨Real.exp (-(c * ρ ^ 2)) * (m / 2), by positivity, ?_⟩
  filter_upwards [hflow, hA, eventually_ge_atTop k0] with i hfi hAi hik z hz b hb v
  set u := mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) z v with hu
  set f : ℝ → ℝ := fun τ => (g i τ).inner (Φ i z) u u with hf
  have hnn : ∀ τ, 0 ≤ f τ := fun τ => by
    rcases eq_or_ne u 0 with h0 | h0
    · simp [hf, h0]
    · exact ((g i τ).pos _ u h0).le
  have hderiv : ∀ τ ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2),
      HasDerivWithinAt f (-2 * ricciTensor (g i τ) (Φ i z) u u)
        (Icc (s i - ρ ^ 2) (s i + ρ ^ 2)) τ :=
    fun τ hτ => hfi.equation τ hτ (Φ i z) u u
  have hbd : ∀ τ ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2),
      |-2 * ricciTensor (g i τ) (Φ i z) u u| ≤ c * f τ := by
    intro τ hτ
    have hR := RicciFlow.Geometry.Curvature.abs_ricciTensor_le_pred_mul_rmNorm
      (g i τ) (Φ i z) u
    have hS := (hAi z hz τ hτ).trans (le_max_left A 0)
    have h1 := hR.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_abs_self _) hS (Real.sqrt_nonneg _) (abs_nonneg _)) (hnn τ))
    calc |-2 * ricciTensor (g i τ) (Φ i z) u u|
        = 2 * |ricciTensor (g i τ) (Φ i z) u u| := by rw [abs_mul]; norm_num
      _ ≤ 2 * (|(Module.finrank ℝ E : ℝ) - 1| * max A 0 * f τ) := by gcongr
      _ = c * f τ := by rw [hc]; ring
  have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hs' : s i ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2) := ⟨by linarith, by linarith⟩
  have hcmp := exp_mul_le_of_abs_derivWithin_le hderiv hbd hs' hb
  have habs : |b - s i| ≤ ρ ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2]
  have hexp : Real.exp (-(c * ρ ^ 2)) ≤ Real.exp (-(c * |b - s i|)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left habs hc0))
  have h0 : m / 2 * ‖v‖ ^ 2 ≤ f (s i) := by
    rcases eq_or_ne v 0 with h0 | hv
    · simp only [h0, norm_zero]
      simpa using hnn (s i)
    · set w := ‖v‖⁻¹ • v with hwdef
      have hw : ‖w‖ = 1 := norm_smul_inv_norm hv
      have hvw : v = ‖v‖ • w := by
        rw [hwdef, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
      have hkey := hk0 i hik 0 le_rfl (z, w, w) ⟨hz, by simp [hw], by simp [hw]⟩
      simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hkey
      have hmw := hm (z, w) ⟨hz, by simpa using hw⟩
      have hfs : f (s i) = ‖v‖ * ‖v‖ * chartMetricFamily (g i) (s i) (Φ i) (0, z, w, w) := by
        rw [← chartMetricFamily_smul_smul, ← hvw]
        simp [hf, hu, chartMetricFamily]
      have hF : m / 2 ≤ chartMetricFamily (g i) (s i) (Φ i) (0, z, w, w) := by
        have h2 := (abs_le.mp hkey).1
        simp only [chartMetricFamily, add_zero]
        simp only at hmw
        linarith
      rw [hfs]
      nlinarith [norm_nonneg v]
  calc Real.exp (-(c * ρ ^ 2)) * (m / 2) * ‖v‖ ^ 2
      = Real.exp (-(c * ρ ^ 2)) * (m / 2 * ‖v‖ ^ 2) := by ring
    _ ≤ Real.exp (-(c * |b - s i|)) * f (s i) :=
        mul_le_mul hexp h0 (by positivity) (Real.exp_pos _).le
    _ ≤ f b := hcmp

/-! ## Child (ii): uniform balls -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Closed balls of the Euclidean metric on `ℝ^d` are the metric closed balls. -/
theorem riemannianClosedBallOf_euclideanMetric {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 ≤ R) :
    riemannianClosedBallOf (euclideanMetric (E := EuclideanSpace ℝ (Fin d))) z R =
      Metric.closedBall z R := by
  ext y
  have h : riemannianEDistOf (euclideanMetric (E := EuclideanSpace ℝ (Fin d))) z y =
      edist z y :=
    (IsRiemannianManifold.out (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) z y).symm
  change riemannianEDistOf _ z y ≤ ENNReal.ofReal R ↔ _
  rw [h, Metric.mem_closedBall, dist_comm, edist_dist, ENNReal.ofReal_le_ofReal_iff hR]

/-- **`ChartMetricUniformBallStatement`.** Take `δ > 0` with `cthickening δ K ⊆ U`, and the
eventual ellipticity constant `λ` of `chartMetric_eventually_lower`, `L = λ^{-1/2}`, so that
`‖v‖² ≤ L² gᵢ(b)(dΦᵢ v, dΦᵢ v)` on `closure U`. Eventually `Φᵢ` restricted to `U` is an
injective local diffeomorphism (`dΦᵢ` injective, `d = dim`); the ball capture through it
from the Euclidean ball `B̄(z, δ) ⊆ U` gives `B_{gᵢ(b)}(Φᵢ z, δ/L) ⊆ Φᵢ(B̄(z, δ))`, and
the radius is `R = δ/(2L)`. -/
theorem chartMetricUniformBall : ChartMetricUniformBallStatement.{u} E := by
  intro M _ _ _ _ _ g s ρ d Φ U V Ginf hd hρ hUo hUc hVo hUV hflow hsm hinj hG hGpos hconv
    hcurv K hKU hK
  obtain ⟨lam, hlam, hev⟩ := chartMetric_eventually_lower E M g s ρ d Φ U V Ginf hUc hUV
    hflow hG hGpos (hconv 0) hcurv
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hUo hKU
  set L : ℝ := (Real.sqrt lam)⁻¹ with hLdef
  have hL : 0 < L := inv_pos.mpr (Real.sqrt_pos.mpr hlam)
  have hL2 : L ^ 2 = lam⁻¹ := by rw [hLdef, inv_pow, Real.sq_sqrt hlam.le]
  refine ⟨δ / (2 * L), by positivity, ?_⟩
  filter_upwards [hev, hsm, hinj] with i hi hsi hii z hz b hb
  let U' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hUo⟩
  let f : U' → M i := fun x => Φ i x
  have hloc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) x := by
    intro x hx
    have hinjd : Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) x) := by
      intro u₁ u₂ h12
      by_contra hne
      have hc := hi x (subset_closure hx) b hb (u₁ - u₂)
      have h0 : mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) x (u₁ - u₂) = 0 := by
        rw [map_sub, h12, sub_self]
      rw [h0] at hc
      simp only [map_zero] at hc
      have hne' : (u₁ - u₂ : EuclideanSpace ℝ (Fin d)) ≠ 0 := sub_ne_zero.mpr hne
      exact absurd hc (not_le.mpr (mul_pos hlam (pow_pos (norm_pos_iff.mpr hne') 2)))
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 d) x) =
        Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (Φ i x)) := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E
      rw [finrank_euclideanSpace_fin, hd]
    refine
      DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      hUo hx (fun y hy => (hsi y (subset_closure hy)).contMDiffWithinAt)
      ⟨((mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) x : TangentSpace (𝓡 d) x →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, E) (Φ i x)).linearEquivOfInjective hinjd
          hdim).toContinuousLinearEquiv, ?_⟩
    ext v
    rfl
  have hf : IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ f :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open U' (fun x => hloc x.val x.2)
  have hfinj : Function.Injective f := fun x y hxy =>
    Subtype.ext (hii (subset_closure x.2) (subset_closure y.2) hxy)
  have hzU : z ∈ U := hKU hz
  have hball := riemannianClosedBallOf_euclideanMetric z hδ.le
  have hsrc : riemannianClosedBallOf (euclideanMetric (E := EuclideanSpace ℝ (Fin d))) z δ ⊆
      (U' : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hball]
    exact (Metric.closedBall_subset_cthickening hz δ).trans hδU
  have hcpt : IsCompact
      (riemannianClosedBallOf (euclideanMetric (E := EuclideanSpace ℝ (Fin d))) z δ) := by
    rw [hball]
    exact isCompact_closedBall z δ
  have hlow : ∀ x : U', x.val ∈
      riemannianClosedBallOf (euclideanMetric (E := EuclideanSpace ℝ (Fin d))) z δ →
      ∀ v : TangentSpace (𝓡 d) x,
        (euclideanMetric (E := EuclideanSpace ℝ (Fin d))).inner x.val v v ≤
          L ^ 2 * (g i b).inner (f x) (mfderiv (𝓡 d) 𝓘(ℝ, E) f x v)
            (mfderiv (𝓡 d) 𝓘(ℝ, E) f x v) := by
    intro x _ v
    rw [DifferentialGeometry.mfderiv_restrict_open (Φ i) U' x]
    have h1 := hi x.val (subset_closure x.2) b hb v
    have key : ∀ w : EuclideanSpace ℝ (Fin d),
        (euclideanMetric (E := EuclideanSpace ℝ (Fin d))).inner x.val w w = ‖w‖ ^ 2 :=
      fun w => real_inner_self_eq_norm_sq w
    refine le_trans (le_of_eq (key v)) ?_
    rw [hL2, le_inv_mul_iff₀ hlam]
    exact h1
  have hr : δ / (2 * L) < δ / L := by
    rw [div_lt_div_iff_of_pos_left hδ (by positivity) hL]
    linarith
  constructor
  · exact
      DifferentialGeometry.Geometry.Metric.isCompact_riemannianClosedBallOf_of_metric_lower_on_opens
      (g i b) euclideanMetric U' f hf hfinj ⟨z, hzU⟩ hδ hL hr hcpt hsrc hlow
  · intro y hy
    have h := DifferentialGeometry.Geometry.Metric.ball_subset_image_of_metric_lower_on_opens
      (g i b) euclideanMetric U' f hf hfinj ⟨z, hzU⟩ hδ hL hcpt hsrc hlow
    obtain ⟨x, _, hxy⟩ := h (lt_of_le_of_lt hy
      ((ENNReal.ofReal_lt_ofReal_iff (div_pos hδ hL)).mpr hr))
    exact ⟨x.val, subset_closure x.2, hxy⟩

/-! ## Child (iii): Hamilton's lemma, reduced to the tensor family -/

/-- **Hamilton's coordinate lemma for the chart metric tensor family.** Same setting and
hypotheses as `HamiltonChartMetricDerivativeStatement` (including the eventual bounds of
every `|∇^m Rm|(gᵢ(sᵢ + σ))` at `Φᵢ z`, `z ∈ K`, `σ ∈ [-ρ² + δ, ρ²]`). Conclusion: every
derivative of the bilinear-form valued family `(σ, z) ↦ Φᵢ^* gᵢ(sᵢ + σ)_z`
(`chartMetricTensorFamily`, Hamilton's `g_{ab}(σ, z)`) is eventually bounded on every compact
subset of `(-ρ², ρ²) × U`.

Source: Hamilton, A compactness property for solutions of the Ricci flow, Amer. J. Math. 117
(1995), Lemma 2.4; Chow et al., The Ricci flow: techniques and applications I, Ch. 3,
Lemma 3.11. True: this is the content of `HamiltonChartMetricDerivativeStatement` without the
two vector slots (on which `chartMetricFamily` is bilinear), and the proof sketched there
applies verbatim. A compact `P ⊆ (-ρ², ρ²) × U` has times in some `[-ρ² + δ, ρ² - δ]` and
points in a compact `K ⊆ U`. At `σ = 0`, `chartMetricTensorFamily … (0, z) (v, w)` is the
function of `MapCPConvergenceOn` on `closure U × B̄ × B̄`, so all `z`-derivatives of the
`g_{ab}(0, ·)` are eventually bounded on `K` (`G∞` is smooth on `V ⊇ closure U`). The metrics
are uniformly equivalent on the window (`chartMetric_eventually_lower` and the curvature
bound); `∂_σ g_{ab} = -2 R_{ab}` and `∂^α R_{ab}` is a polynomial in `∇^j Rm`, `g^{ab}` and
`∂^β g` (`|β| ≤ |α|`), linear in the top order, so Grönwall from `σ = 0` bounds `∂^α g`
inductively; `σ`-derivatives reduce to `z`-derivatives by the flow equation. Refutation
check: the hypotheses bound `curvDerivNorm` at the base points `Φᵢ z` over the windows
`[-ρ² + δ, ρ²]` for every compact `K ⊆ U`, which covers every `P`; `d = dim` is a
hypothesis, so `Φᵢ` is a local diffeomorphism on `U` eventually and `Φᵢ^* gᵢ` is a metric
there. -/
def HamiltonChartMetricTensorStatement : Prop :=
  ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (s : ℕ → ℝ) (ρ : ℝ) (d : ℕ)
    (Φ : ∀ i, EuclideanSpace ℝ (Fin d) → M i) (U V : Set (EuclideanSpace ℝ (Fin d)))
    (Ginf : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      ℝ),
    d = Module.finrank ℝ E → 0 < ρ → IsOpen U → IsCompact (closure U) → IsOpen V →
    closure U ⊆ V →
    (∀ᶠ i in atTop, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i)
      (Icc (s i - ρ ^ 2) (s i + ρ ^ 2))) →
    (∀ᶠ i in atTop, ∀ z ∈ closure U, ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) z) →
    (∀ᶠ i in atTop, InjOn (Φ i) (closure U)) →
    ContDiffOn ℝ ∞ Ginf (V ×ˢ univ) →
    (∀ z ∈ V, ∀ v, v ≠ 0 → 0 < Ginf (z, v, v)) →
    (∀ p : ℕ, MapCPConvergenceOn
      (closure U ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) p
      (fun i q => (g i (s i)).inner (Φ i q.1)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.1) (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.2))
      Ginf) →
    (∃ A : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closure U, ∀ σ ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2),
      Real.sqrt (normSq0S (g i σ) (Φ i z) 4 (metricRm04At (g i σ) (Φ i z))) ≤ A) →
    (∀ K ⊆ U, IsCompact K → ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
      ∀ σ ∈ Icc (-ρ ^ 2 + δ) (ρ ^ 2), curvDerivNorm m (g i (s i + σ)) (Φ i z) ≤ C) →
    ∀ P, IsCompact P → P ⊆ Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U → ∀ m : ℕ, ∃ C : ℝ,
      ∀ᶠ i in atTop, ∀ p ∈ P,
        ‖iteratedFDeriv ℝ m (chartMetricTensorFamily (g i) (s i) (Φ i)) p‖ ≤ C

/-- **`HamiltonChartMetricDerivativeStatement` from the tensor version.** Write
`chartMetricFamily (σ, z, v, w) = H(σ, z) v w` with `H = chartMetricTensorFamily` and apply
the Leibniz bound twice, with the bounds of `H ∘ pr` (`pr (σ, z, v, w) = (σ, z)`) from the
child on the compact `pr Q`, and the bounds of the linear slot projections on `Q`. -/
theorem hamiltonChartMetricDerivative_of_tensor
    (htensor : HamiltonChartMetricTensorStatement.{u} E) :
    HamiltonChartMetricDerivativeStatement.{u} E := by
  intro M _ _ _ _ _ g s ρ d Φ U V Ginf hd hρ hUo hUc hVo hUV hflow hsm hinj hG hGpos hconv
    hcurv hcd Q hQ hQsub m
  set S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U with hSdef
  have hS : IsOpen S := isOpen_Ioo.prod hUo
  let pr : (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _))
  let p3 : (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _))
  let p4 : (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _))
  have hQW : ∀ x ∈ Q, pr x ∈ S := fun x hx => ⟨(hQsub hx).1, (hQsub hx).2.1⟩
  have hPc : IsCompact (pr '' Q) := hQ.image pr.continuous
  have hPS : pr '' Q ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact hQW x hx
  choose C hC using fun j => htensor M g s ρ d Φ U V Ginf hd hρ hUo hUc hVo hUV hflow hsm
    hinj hG hGpos hconv hcurv hcd (pr '' Q) hPc hPS j
  obtain ⟨Cm, hCm0, hCm⟩ := exists_nonneg_bound_le m C
  choose D3 hD3 using fun j : ℕ => hQ.exists_bound_of_continuousOn
    ((p3.contDiff (n := ∞)).continuous_iteratedFDeriv (m := j)
      (by exact_mod_cast le_top)).continuousOn
  choose D4 hD4 using fun j : ℕ => hQ.exists_bound_of_continuousOn
    ((p4.contDiff (n := ∞)).continuous_iteratedFDeriv (m := j)
      (by exact_mod_cast le_top)).continuousOn
  obtain ⟨D3m, hD3m0, hD3m⟩ := exists_nonneg_bound_le m D3
  obtain ⟨D4m, hD4m0, hD4m⟩ := exists_nonneg_bound_le m D4
  set Kpr : ℝ := max 1 ‖pr‖ ^ m with hKpr
  have hK0 : 0 ≤ Kpr := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hev : ∀ᶠ i in atTop, ∀ j ∈ Finset.range (m + 1), ∀ p ∈ pr '' Q,
      ‖iteratedFDeriv ℝ j (chartMetricTensorFamily (g i) (s i) (Φ i)) p‖ ≤ C j :=
    (Filter.eventually_all_finset _).2 fun j _ => hC j
  set C1 : ℝ := Cm * Kpr with hC1
  have hC10 : 0 ≤ C1 := mul_nonneg hCm0 hK0
  set C2 : ℝ := ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ * (2 ^ m * (C1 * D3m)) with hC2
  have hC20 : 0 ≤ C2 :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg hC10 hD3m0))
  refine ⟨‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ *
    (2 ^ m * (C2 * D4m)), ?_⟩
  filter_upwards [hev, hflow, hsm] with i hi hfi hsi x hx
  have hHS : ContDiffOn ℝ ∞ (chartMetricTensorFamily (g i) (s i) (Φ i)) S := by
    intro p hp
    have hJ : Icc (s i - ρ ^ 2) (s i + ρ ^ 2) ×ˢ (univ : Set (M i)) ∈
        𝓝 (s i + p.1, Φ i p.2) :=
      prod_mem_nhds (Icc_mem_nhds (by linarith [hp.1.1]) (by linarith [hp.1.2])) univ_mem
    exact (chartMetricTensorFamily_contDiffAt (g i) (s i) (Φ i) p
      (hfi.metric_local_extension.contMDiffOn.contMDiffAt hJ)
      (hsi _ (subset_closure hp.2))).contDiffWithinAt
  have hW : IsOpen (pr ⁻¹' S) := hS.preimage pr.continuous
  have hQW' : Q ⊆ pr ⁻¹' S := fun x hx => hQW x hx
  have hHpr : ContDiffOn ℝ ∞ (chartMetricTensorFamily (g i) (s i) (Φ i) ∘ pr) (pr ⁻¹' S) :=
    hHS.comp pr.contDiff.contDiffOn (fun y hy => hy)
  have hb1 : ∀ j ≤ m, ∀ x ∈ Q,
      ‖iteratedFDeriv ℝ j (chartMetricTensorFamily (g i) (s i) (Φ i) ∘ pr) x‖ ≤ C1 := by
    intro j hj x hx
    refine (chartMetric_norm_iteratedFDeriv_comp_clm_le hS hHS pr (hQW x hx) j).trans ?_
    refine mul_le_mul ?_ ?_ (pow_nonneg (norm_nonneg _) _) hCm0
    · exact (hi j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) (pr x) ⟨x, hx, rfl⟩).trans
        (hCm j hj)
    · exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j).trans
        (pow_le_pow_right₀ (le_max_left _ _) hj)
  have hb3 : ∀ j ≤ m, ∀ x ∈ Q, ‖iteratedFDeriv ℝ j p3 x‖ ≤ D3m :=
    fun j hj x hx => (hD3 j x hx).trans (hD3m j hj)
  have hb4 : ∀ j ≤ m, ∀ x ∈ Q, ‖iteratedFDeriv ℝ j p4 x‖ ≤ D4m :=
    fun j hj x hx => (hD4 j x hx).trans (hD4m j hj)
  have hA := norm_iteratedFDeriv_apply_le hW hHpr p3.contDiff.contDiffOn hQW' hb1 hb3 hC10
    hD3m0
  have hAs : ContDiffOn ℝ ∞
      (fun y => (chartMetricTensorFamily (g i) (s i) (Φ i) ∘ pr) y (p3 y)) (pr ⁻¹' S) :=
    hHpr.clm_apply p3.contDiff.contDiffOn
  have hF := norm_iteratedFDeriv_apply_le hW hAs p4.contDiff.contDiffOn hQW' hA hb4 hC20
    hD4m0
  have hfun : chartMetricFamily (g i) (s i) (Φ i) =
      fun y => (chartMetricTensorFamily (g i) (s i) (Φ i) ∘ pr) y (p3 y) (p4 y) := rfl
  rw [hfun]
  exact hF m le_rfl x hx

/-- **`RicciFlowChartMetricFamilyBoundStatement`, over the tensor form of Hamilton's lemma
only**: child (ii) is `chartMetricUniformBall`. -/
theorem ricciFlowChartMetricFamilyBound_of_tensor
    (htensor : HamiltonChartMetricTensorStatement.{u} E) :
    RicciFlowChartMetricFamilyBoundStatement.{u} E :=
  ricciFlowChartMetricFamilyBound_of_children E (chartMetricUniformBall E)
    (hamiltonChartMetricDerivative_of_tensor E htensor)

end RicciFlow.Bamler.Structure

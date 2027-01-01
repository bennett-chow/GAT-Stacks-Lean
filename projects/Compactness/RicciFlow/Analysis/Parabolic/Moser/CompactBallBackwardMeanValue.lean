/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.CompactBallMeanValue
import RicciFlow.Analysis.Parabolic.Moser.GeometricConstant
import RicciFlow.Analysis.Sobolev.LocalGeometry.CompactBallStandardScale
import RicciFlow.Geometry.Metric.Family.AffineTimeChange
import DifferentialGeometry.Geometry.Metric.ParameterDerivative

/-!
# The local backward mean value on a compact ball

A local `L¹ → L^∞` mean-value estimate for nonnegative subsolutions of the **backward** heat
inequality `-∂_t u ≤ Δ_{g_t} u + Q u` along an evolving metric, on a cylinder
`[a, a + 4r²] × B_q(o, 2r)` measured in a fixed reference metric `q`. The value at the bottom
time `a` is controlled by the space-time integral over the cylinder. This is the form needed for
the conjugate heat equation `□* v = 0` in Bamler's Lemma 9.15(a).

All hypotheses are local to the cylinder. Neither completeness, nor compactness of the manifold,
nor connectedness is assumed; the only global geometric input is compactness of the closed
reference ball `B̄_q(o, 4r)`.

* `local_standard_scale_backward_mean_value`: the backward form of
  `RicciFlow.Analysis.Parabolic.CompactBall.local_standard_scale_nonnegative_mean_value` (the
  connectedness-free copy of Peng Lu's local mean value), by exact time reflection
  `t ↦ -t`, following `RicciFlow.Analysis.Parabolic.standard_scale_backward_mean_value` (which
  needs regularity on the whole manifold).
* `geometric_local_backward_mean_value`: the same with the Sobolev input produced from a Ricci
  lower bound on `B_q(o, 4r)` and compactness of `B̄_q(o, 4r)`
  (`RicciFlow.Analysis.Sobolev.local_sobolev_standard_scale_of_isCompact`), with the
  dimensionless constant `geometricMeanValueConstant n Λ (κH₀) (θH₀) (QH₀)` of
  `RicciFlow.Analysis.Parabolic.geometric_local_mean_value`, for `n ≥ 2`.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.Energy
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Analysis.Parabolic.CompactBall

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Reflecting the time variable of a set lintegral over a closed interval. -/
theorem setLIntegral_Icc_comp_neg (F : ℝ → ℝ≥0∞) (a b : ℝ) :
    ∫⁻ t in Icc (-b) (-a), F (-t) = ∫⁻ t in Icc a b, F t := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_neg) F (Icc a b)
  have hpre : (Neg.neg ⁻¹' Icc a b : Set ℝ) = Icc (-b) (-a) := by
    ext t
    simp only [mem_preimage, mem_Icc]
    constructor <;> intro ht <;> constructor <;> linarith [ht.1, ht.2]
  rw [hpre] at h
  exact h

/-- **Local backward mean value.** A nonnegative smooth `u` on `[a, a + 4r²] × B_q(o, 2r)` with
`-∂_t u ≤ Δ_{g_t} u + Q u` and `-θ ≤ ½ tr_{g_t} ∂_t g_t` there, whose metrics are `Λ`-comparable
to the reference `q` on the ball, satisfies the standard-scale mean-value bound at the bottom
point `(a, o)`, given the scaled Sobolev inequality `hsob` on `B_q(o, 2r)` and compactness of
`B̄_q(o, 2r)`. No completeness, compactness of `M` or connectedness is assumed.

This is the time reflection of `local_standard_scale_nonnegative_mean_value`. -/
theorem local_standard_scale_backward_mean_value
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (n : ℕ) (hn : 2 < n) (o : M) {r a Λ θ Q S H₀ : ℝ}
    (hr : 0 < r) (hscale : r ^ 2 ≤ H₀) (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ) (hQ : 0 ≤ Q)
    (hS : 0 ≤ S) (hg : LocallySmoothOn g (Icc a (a + 4 * r ^ 2)))
    (hK : IsCompact (riemannianClosedBallOf q o (2 * r)))
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ riemannianBallOf q o (2 * r) →
      (∫ x, |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂riemannianVolumeMeasure I M q) ^
        (((n : ℝ) - 2) / (n : ℝ)) ≤
      (S * r ^ 2 /
        ((riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) ^ (2 / (n : ℝ))) *
        ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x)
          ∂riemannianVolumeMeasure I M q) +
          (r ^ 2)⁻¹ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (u du : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a (a + 4 * r ^ 2) ×ˢ riemannianBallOf q o (2 * r)))
    (hdu : ContinuousOn (Function.uncurry du)
      (Ioo a (a + 4 * r ^ 2) ×ˢ riemannianBallOf q o (2 * r)))
    (hd : ∀ t ∈ Ioo a (a + 4 * r ^ 2), ∀ x ∈ riemannianBallOf q o (2 * r),
      HasDerivAt (fun s => u s x) (du t x) t)
    (hu0 : ∀ t ∈ Icc a (a + 4 * r ^ 2), ∀ x ∈ riemannianBallOf q o (2 * r), 0 ≤ u t x)
    (hlower : ∀ t ∈ Icc a (a + 4 * r ^ 2), ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ v : TangentSpace I x, q.inner x v v ≤ Λ * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a (a + 4 * r ^ 2), ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ v : TangentSpace I x, (g t).inner x v v ≤ Λ * q.inner x v v)
    (hback : ∀ t ∈ Ioo a (a + 4 * r ^ 2), ∀ x ∈ riemannianBallOf q o (2 * r),
      -du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x + Q * u t x)
    (hvol : ∀ t ∈ Ioo a (a + 4 * r ^ 2), ∀ x ∈ riemannianBallOf q o (2 * r),
      -θ ≤ (1 / 2) * traceTimeDerivMetric I g t x) :
    let A := max 1 ((Real.sqrt (Λ ^ Module.finrank ℝ E) * Λ) *
      (2 * (256 * Λ + 4 * timeCutoffDerivConstant / 3)) * Real.sqrt (Λ ^ Module.finrank ℝ E))
    let B := max 1 ((9 / 2 : ℝ) * S)
    let D := B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
      (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)
    let F := (16 : ℝ) ^ (((n : ℝ) + 2) / 4)
    ENNReal.ofReal (u a o) ≤ ENNReal.ofReal ((Real.exp (4 * (Q + θ) * H₀) * D ^ 2 * F ^ 2 *
      Real.sqrt (Λ ^ Module.finrank ℝ E)) /
      (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r))) *
        (∫⁻ t in Icc a (a + 4 * r ^ 2), ∫⁻ x in riemannianBallOf q o (2 * r),
          ENNReal.ofReal (u t x) ∂riemannianVolumeMeasure I M (g t)) := by
  dsimp only
  let g' := fun t => g (-t)
  let v := fun t x => u (-t) x
  let dv := fun t x => -du (-t) x
  let Φ : ℝ × M → ℝ × M := fun z => (-z.1, z.2)
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ Φ :=
    contMDiff_fst.neg.prodMk contMDiff_snd
  have hcc {t : ℝ} (ht : t ∈ Icc (-a - 4 * r ^ 2) (-a)) :
      -t ∈ Icc a (a + 4 * r ^ 2) := by constructor <;> linarith [ht.1, ht.2]
  have hoo {t : ℝ} (ht : t ∈ Ioo (-a - 4 * r ^ 2) (-a)) :
      -t ∈ Ioo a (a + 4 * r ^ 2) := by constructor <;> linarith [ht.1, ht.2]
  have hg' : LocallySmoothOn g' (Icc (-a - 4 * r ^ 2) (-a)) := by
    have h := (hg.comp_affine (-1) 0).mono (show Icc (-a - 4 * r ^ 2) (-a) ⊆
      {t | (-1 : ℝ) * t + 0 ∈ Icc a (a + 4 * r ^ 2)} from fun t ht => by
        simpa only [neg_one_mul, add_zero, mem_ofPred_eq] using hcc ht)
    simpa only [g', neg_one_mul, add_zero] using h
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry v) (Icc (-a - 4 * r ^ 2) (-a) ×ˢ riemannianBallOf q o (2 * r)) :=
    hu.comp hΦ.contMDiffOn (fun z hz => ⟨hcc hz.1, hz.2⟩)
  have hdv : ContinuousOn (Function.uncurry dv)
      (Ioo (-a - 4 * r ^ 2) (-a) ×ˢ riemannianBallOf q o (2 * r)) :=
    hdu.neg.comp hΦ.continuous.continuousOn (fun z hz => ⟨hoo hz.1, hz.2⟩)
  have hdv' (t : ℝ) (ht : t ∈ Ioo (-a - 4 * r ^ 2) (-a)) (x : M)
      (hx : x ∈ riemannianBallOf q o (2 * r)) :
      HasDerivAt (fun s => v s x) (dv t x) t := by
    simpa only [v, dv, mul_neg_one, Function.comp_def] using
      (hd (-t) (hoo ht) x hx).comp t (hasDerivAt_neg t)
  have hvol' (t : ℝ) (ht : t ∈ Ioo (-a - 4 * r ^ 2) (-a)) (x : M)
      (hx : x ∈ riemannianBallOf q o (2 * r)) :
      (1 / 2) * traceTimeDerivMetric I g' t x ≤ θ := by
    have he := traceTimeDerivMetric_reflect g 0 t x
    simp only [zero_sub] at he
    change (1 / 2) * traceTimeDerivMetric I (fun s => g (-s)) t x ≤ θ
    rw [he]
    linarith [hvol (-t) (hoo ht) x hx]
  have hp := local_standard_scale_nonnegative_mean_value q g' n hn o (b := -a) hr hscale hΛ hθ
    hQ hS hg' hK hsob v dv hv hdv hdv' (fun t ht x hx => hu0 (-t) (hcc ht) x hx)
    (fun t ht x hx => hlower (-t) (hcc ht) x hx)
    (fun t ht x hx => hupper (-t) (hcc ht) x hx)
    (fun t ht x hx => hback (-t) (hoo ht) x hx) hvol'
  dsimp only [v, g'] at hp
  rw [neg_neg] at hp
  have he := setLIntegral_Icc_comp_neg (fun t => ∫⁻ x in riemannianBallOf q o (2 * r),
    ENNReal.ofReal (u t x) ∂riemannianVolumeMeasure I M (g t)) a (a + 4 * r ^ 2)
  rw [show -(a + 4 * r ^ 2) = -a - 4 * r ^ 2 by ring] at he
  rw [he] at hp
  exact hp

/-- **Local backward mean value from a compact ball and a Ricci lower bound.** Let
`n = dim M ≥ 2`. A nonnegative smooth `u` on `[a, a + 4r²] × B_q(o, 2r)` with
`-∂_t u ≤ Δ_{g_t} u + Q u` and `-θ ≤ ½ tr_{g_t} ∂_t g_t` there, whose metrics are `Λ`-comparable
to `q` on the ball, satisfies
`u(a, o) ≤ C / (r² |B_q(o, r)|_q) · ∫_a^{a+4r²} ∫_{B_q(o, 2r)} u dg_t dt`
with `C = geometricMeanValueConstant n Λ (κ H₀) (θ H₀) (Q H₀)`, when `Ric_q ≥ -κ` on
`B_q(o, 4r)`, `B̄_q(o, 4r)` is compact and `r² ≤ H₀`. No completeness, compactness of `M` or
connectedness is assumed. This is the backward, compact-ball, connectedness-free form of
`RicciFlow.Analysis.Parabolic.geometric_local_mean_value`. -/
theorem geometric_local_backward_mean_value
    (q : SmoothRiemannianMetric I M) (hn : 2 ≤ Module.finrank ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (o : M) {r a Λ κ θ Q H₀ : ℝ}
    (hr : 0 < r) (hscale : r ^ 2 ≤ H₀) (hΛ : 1 ≤ Λ)
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hQ : 0 ≤ Q)
    (hK : IsCompact (riemannianClosedBallOf q o (4 * r)))
    (hRic : ricciBoundedBelowOn q (riemannianBallOf q o (4 * r)) (-κ))
    (hg : LocallySmoothOn g (Icc a (a + 4 * r ^ 2)))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a (a + 4 * r ^ 2) ×ˢ riemannianBallOf q o (2 * r)))
    (hu0 : ∀ t ∈ Icc a (a + 4 * r ^ 2), ∀ x ∈ riemannianBallOf q o (2 * r), 0 ≤ u t x)
    (hlower : ∀ t ∈ Icc a (a + 4 * r ^ 2), ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I x, q.inner x w w ≤ Λ * (g t).inner x w w)
    (hupper : ∀ t ∈ Icc a (a + 4 * r ^ 2), ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I x, (g t).inner x w w ≤ Λ * q.inner x w w)
    (hback : ∀ t ∈ Ioo a (a + 4 * r ^ 2), ∀ x ∈ riemannianBallOf q o (2 * r),
      -deriv (fun s => u s x) t ≤ laplacian (LeviCivita (g t)) (g t) (u t) x + Q * u t x)
    (hvol : ∀ t ∈ Ioo a (a + 4 * r ^ 2), ∀ x ∈ riemannianBallOf q o (2 * r),
      -θ ≤ (1 / 2) * traceTimeDerivMetric I g t x) :
    ENNReal.ofReal (u a o) ≤
      ENNReal.ofReal (geometricMeanValueConstant (Module.finrank ℝ E) Λ
        (κ * H₀) (θ * H₀) (Q * H₀) /
          (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r))) *
        (∫⁻ t in Icc a (a + 4 * r ^ 2), ∫⁻ x in riemannianBallOf q o (2 * r),
          ENNReal.ofReal (u t x) ∂riemannianVolumeMeasure I M (g t)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hd := localSobolevDimension_bounds hn
  have hU : IsOpen (riemannianBallOf q o (2 * r)) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist q o)
      continuous_const
  have hreg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioo a (a + 4 * r ^ 2) ×ˢ riemannianBallOf q o (2 * r)) :=
    hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hat (t : ℝ) (ht : t ∈ Ioo a (a + 4 * r ^ 2))
      (x : M) (hx : x ∈ riemannianBallOf q o (2 * r)) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (t, x) :=
    hreg.contMDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨ht, hx⟩)
  have hdu : ContinuousOn (fun p : ℝ × M => deriv (fun s => u s p.2) p.1)
      (Ioo a (a + 4 * r ^ 2) ×ˢ riemannianBallOf q o (2 * r)) := by
    intro p hp
    exact (DifferentialGeometry.Geometry.contMDiffAt_deriv_fst
      (hat p.1 hp.1 p.2 hp.2)).continuousAt.continuousWithinAt
  have hderiv (t : ℝ) (ht : t ∈ Ioo a (a + 4 * r ^ 2))
      (x : M) (hx : x ∈ riemannianBallOf q o (2 * r)) :
      HasDerivAt (fun s => u s x) (deriv (fun s => u s x) t) t := by
    have hs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => u s x) t :=
      (hat t ht x hx).comp t (contMDiffAt_id.prodMk contMDiffAt_const)
    exact (hs.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hK2 : IsCompact (riemannianClosedBallOf q o (2 * r)) :=
    hK.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o (2 * r))
      (riemannianClosedBallOf_mono q o (by linarith))
  rw [geometricMeanValueConstant_eq]
  exact local_standard_scale_backward_mean_value q g (localSobolevDimension _) hd.1
    o hr hscale hΛ hθ hQ (uniformLocalSobolevCoefficient_pos _ _).le hg hK2
    (fun f hf hfc hfs =>
      local_sobolev_standard_scale_of_isCompact q hn hκ hr hscale o hK hRic hf hfc hfs)
    u (fun t x => deriv (fun s => u s x) t) hu hdu hderiv hu0 hlower hupper hback hvol

end RicciFlow.Analysis.Parabolic.CompactBall

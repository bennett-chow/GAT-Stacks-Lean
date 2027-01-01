/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevKernelSeparationSlabPassageProof

/-! # (P3): `W₁` passage of row separation failures at a fixed time (job J634)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7244–7277; Bamler II, convergence within a correspondence.

Target: (P3) `WeakBckwdsDevKernelSeparationFixedTimePassageStatement`
(`WeakBckwdsDevKernelSeparationSlabPassageProof.lean`).

**Argument.** Suppose the limit separates at `(q∞, s)` with constant `m̄ - B`: some `1`-Lipschitz
`f` on `𝒳_s`, integrable for both limit measures, has `∫ f dν_{q∞; s} - ∫ f dν_s = m̄ - B + δ`
with `δ > 0`. The test-approximation child (P3-a) gives, eventually, `1`-Lipschitz row tests
`gₖ` for `d_{Tₖ + s}` whose two integrals are `δ/4`-close to those of `f`. The row failure at
`Tₖ + s`, tested on `gₖ`, and `mₖ → m̄` then give `m̄ - B + δ < m̄ - B + 3δ/4`: a contradiction.

**Split.**
* (P3-a) `WeakBckwdsDevKernelSeparationFixedTimeTestApproxStatement`: row tests approximating a
  `1`-Lipschitz limit test at the fixed time `s` (McShane through the correspondence + easy
  Kantorovich–Rubinstein + fixed-time `W₁` convergence).
* (P3-a) ⇐ (P3-a1) `WeakBckwdsDevKernelSeparationFixedTimeWeakConvergenceStatement` (OPEN:
  fixed-time weak convergence through a common metric space) + (P3-a2) generic
  `LipschitzTestApproxOfEmbeddedConvergenceStatement` (PROVED,
  `lipschitzTestApproxOfEmbeddedConvergence`).
* Glue (proved): `weakBckwdsDevKernelSeparationFixedTimePassage_of_testApprox`,
  `weakBckwdsDevKernelSeparationFixedTimeTestApprox_of_children`, and (P3) over (P3-a1) alone:
  `weakBckwdsDevKernelSeparationFixedTimePassage_of_weakConvergence`.

No proof here uses `LemWeakBckwdsPseudoStatement`, (B3-c), (SC), (SC-a), (FX), (WC1), (WC2),
(PW-*), (K′), (D), (D-K), (K1)/(K1-a), CurvBall lemmas, `hstar`, `NashRowOriginalRadius*`,
`hDevWA`, hLim-Gen, CSR, Prop 17.1, Thm 2.5 or any spine box. No statement uses `d_s|ℛ = d_g`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange RicciFlow.Bamler.Transport
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The child -/

variable (E) in
/-- **Child (P3-a): row tests approximating a limit test at a fixed time.** Data of (P3) (without
the moments and the failure). For every `1`-Lipschitz `f` on the limit slice `𝒳_s` (for `d_s`),
integrable for `ν_{q∞; s}` and for the distinguished `ν_s`, and every `η > 0`, eventually there
is a `1`-Lipschitz test `g` for `d_{Tₖ + s}` on the row whose integrals against
`ν_{qₖ, tₖ; Tₖ + s}` and `ν_{xₖ, Tₖ; Tₖ + s}` are `η`-close to `∫ f dν_{q∞; s}` and `∫ f dν_s`.

*Why true.* (i) Fixed-time convergence: eventually `s` is an embedded time of the rows in `Cr`
and the embedded kernels converge in ambient `W₁` in `Cr.Space s`: `ν_{qₖ; s} → ν_{q∞; s}` (the
point convergence, `pointConvergesWithin_iff`, `s < t∞`) and `ν_{xₖ; s} → ν_s` (convergence
within `Cr` on compacts). CAVEAT: both are stated with `J = ∅` and exceptional time sets `Eₙ`,
`|Eₙ| → 0`, which may contain the fixed `s`; convergence AT `s` is Bamler II's time-wise
convergence at a time where the limit is future continuous (`IsFutureContinuous` is a field of
`IsLimitRowSlabLimit`). (ii) McShane: extend `f ∘ ι∞⁻¹` from the closed image of the limit
embedding `ι∞` to a `1`-Lipschitz `F` on `Cr.Space s` (`LipschitzOnWith.extend_real`); put
`g = F ∘ ιₖ` (the row slice metric of the slab flow at `s` is `d_{Tₖ + s}`, the slab kernels are
the conjugate kernels, and the slab pair's support is the whole compact row). `F` is integrable
for the embedded limit measures since `F ∘ ι∞ = f`. (iii) Easy Kantorovich–Rubinstein
(`abs_integral_comp_sub_le_mul_wassersteinOnePrimal` after truncating `F` to bounded tests, or
the first-moment form) bounds both integral differences by the ambient `W₁` distances, which
tend to `0`. *Size:* 200–350; split (i) / (ii)+(iii).

*Refute note.* Flat tori of growing size with the identity correspondence: the kernels are
Gaussians converging in `W₁`, and `g = f` restricted works. -/
def WeakBckwdsDevKernelSeparationFixedTimeTestApproxStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ κ : ℕ → ℕ, StrictMono κ →
  ∀ (q : ∀ k, (X (L.subsequence (ξ (κ₀ (κ k))))).data.M) (qlim : Rl.flow.SpaceTime),
    (qlim.time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
    Tendsto (fun k => t (L.subsequence (ξ (κ₀ (κ k)))) -
      (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop (𝓝 (qlim.time : ℝ)) →
    CentredLimitPointsConverge Cr κ
      (fun k => t (L.subsequence (ξ (κ₀ (κ k)))) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
      q qlim →
  ∀ (s : Rl.times) (hs : s ≤ qlim.time), (s : ℝ) < qlim.time → -132 ≤ (s : ℝ) →
  ∀ f : Rl.flow.Slice s → ℝ, LipschitzWith 1 f →
    Integrable f (Rl.flow.kernel s qlim.time hs qlim.point) →
    Integrable f (Rl.conjugate.probability s : Measure (Rl.flow.Slice s)) →
  ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
    ∃ g : (X (L.subsequence (ξ (κ₀ (κ k))))).data.M → ℝ,
      (∀ a b, |g a - g b| ≤ weakBckwdsDevDist (X (L.subsequence (ξ (κ₀ (κ k)))))
        ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s) a b) ∧
      |(∫ w, g w ∂(conjugateKernelMeasure
          (X (L.subsequence (ξ (κ₀ (κ k))))).data.S.base.metric
          (X (L.subsequence (ξ (κ₀ (κ k))))).kernel (t (L.subsequence (ξ (κ₀ (κ k)))))
          (q k) ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s))) -
        ∫ w, f w ∂(Rl.flow.kernel s qlim.time hs qlim.point)| ≤ η ∧
      |(∫ w, g w ∂(conjugateKernelMeasure
          (X (L.subsequence (ξ (κ₀ (κ k))))).data.S.base.metric
          (X (L.subsequence (ξ (κ₀ (κ k))))).kernel (X (L.subsequence (ξ (κ₀ (κ k))))).time
          (X (L.subsequence (ξ (κ₀ (κ k))))).data.basepoint
          ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s))) -
        ∫ w, f w ∂(Rl.conjugate.probability s : Measure (Rl.flow.Slice s))| ≤ η

/-! ## Second-level split of (P3-a) -/

/-- **Child (P3-a2), generic: McShane and truncation.** A metric space `S` embedded isometrically
by `ι` in a metric space `Z`, spaces `M k` with "distances" `d k` mapped by `ιk k` into `Z`,
eventually distance-preserving, and measures `μ, ν` on `S`, `μk k, νk k` on `M k` such that every
bounded `1`-Lipschitz `F` on `Z` has `∫ F ∘ ιk k dμk k → ∫ F ∘ ι dμ` and the same for `ν`. Then
every `1`-Lipschitz `f` on `S`, integrable for `μ` and `ν`, is approximated within any `η > 0`,
eventually, by `1`-Lipschitz tests `g` for `d k`.

*Why true.* Extend `f ∘ ι⁻¹` from `range ι` (where it is `1`-Lipschitz since `ι` is an isometry)
to a `1`-Lipschitz `F` on `Z` (`LipschitzOnWith.extend_real`). Its truncation
`F_R = max (-R) (min R F)` is bounded and `1`-Lipschitz, with `F_R ∘ ι = max (-R) (min R f)`;
by dominated convergence (`|F_R ∘ ι| ≤ |f|`) fix `R` with both limit integrals of `F_R ∘ ι`
within `η/2` of those of `f`. Put `g = F_R ∘ ιk k`: `1`-Lipschitz for `d k` once `ιk k`
preserves distances, and its integrals are eventually within `η/2` of the limit integrals of
`F_R ∘ ι` by the hypothesis. No probability or measurability of `ιk` is needed.
*Size:* 60–100. -/
def LipschitzTestApproxOfEmbeddedConvergenceStatement : Prop :=
  ∀ (S Z : Type u) [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [MetricSpace Z]
    (M : ℕ → Type u) [∀ k, MeasurableSpace (M k)] (d : ∀ k, M k → M k → ℝ)
    (ι : S → Z) (ιk : ∀ k, M k → Z) (μ ν : Measure S) (μk νk : ∀ k, Measure (M k)),
    Isometry ι → (∀ᶠ k in atTop, ∀ a b, dist (ιk k a) (ιk k b) = d k a b) →
    (∀ F : Z → ℝ, LipschitzWith 1 F → (∃ C, ∀ z, |F z| ≤ C) →
      Tendsto (fun k => ∫ x, F (ιk k x) ∂(μk k)) atTop (𝓝 (∫ x, F (ι x) ∂μ)) ∧
      Tendsto (fun k => ∫ x, F (ιk k x) ∂(νk k)) atTop (𝓝 (∫ x, F (ι x) ∂ν))) →
  ∀ f : S → ℝ, LipschitzWith 1 f → Integrable f μ → Integrable f ν →
  ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∃ g : M k → ℝ, (∀ a b, |g a - g b| ≤ d k a b) ∧
    |(∫ x, g x ∂(μk k)) - ∫ x, f x ∂μ| ≤ η ∧ |(∫ x, g x ∂(νk k)) - ∫ x, f x ∂ν| ≤ η

/-- The truncation `max (-N) (min N x)` is at most `|x|` in absolute value. -/
private theorem abs_trunc_le (N x : ℝ) (hN : 0 ≤ N) : |max (-N) (min N x)| ≤ |x| := by
  rw [abs_le]
  constructor
  · exact le_max_of_le_right (le_min (by linarith [abs_nonneg x]) (neg_abs_le x))
  · exact max_le (by linarith [abs_nonneg x]) ((min_le_right _ _).trans (le_abs_self x))

/-- **(P3-a2) proved**: McShane extension, truncation and dominated convergence. -/
theorem lipschitzTestApproxOfEmbeddedConvergence :
    LipschitzTestApproxOfEmbeddedConvergenceStatement.{u} := by
  intro S Z _ _ _ _ M _ d ι ιk μ ν μk νk hι hιk hconv f hf hfμ hfν η hη
  have hext : ∃ F : Z → ℝ, LipschitzWith 1 F ∧ ∀ x, F (ι x) = f x := by
    rcases isEmpty_or_nonempty S with hS | hS
    · exact ⟨fun _ => 0, (LipschitzWith.const (0 : ℝ)).weaken zero_le_one,
        fun x => (IsEmpty.false x).elim⟩
    have hon : LipschitzOnWith 1 (fun z => f (Function.invFun ι z)) (range ι) := by
      refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ => ?_
      obtain ⟨a, rfl⟩ := hz₁
      obtain ⟨b, rfl⟩ := hz₂
      simp only [Function.leftInverse_invFun hι.injective _, hι.dist_eq]
      exact (hf.dist_le_mul a b).trans_eq (by simp)
    obtain ⟨F, hF, hEq⟩ := hon.extend_real
    refine ⟨F, hF, fun x => ?_⟩
    rw [← hEq (mem_range_self x)]
    exact congrArg f (Function.leftInverse_invFun hι.injective x)
  obtain ⟨F, hF, hFι⟩ := hext
  have hdom (m : Measure S) (hm : Integrable f m) : Tendsto
      (fun N : ℕ => ∫ x, max (-(N : ℝ)) (min (N : ℝ) (f x)) ∂m) atTop (𝓝 (∫ x, f x ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |f x|) (fun N => ?_) hm.abs
      (fun N => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact (continuous_const.max (continuous_const.min hf.continuous)).measurable
        |>.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_trunc_le _ _ (Nat.cast_nonneg N)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈|f x|⌉₊] with N hN
      have hle : |f x| ≤ N := Nat.ceil_le.1 hN
      rw [min_eq_right ((le_abs_self _).trans hle),
        max_eq_right (by linarith [neg_abs_le (f x)])]
  have hη2 : 0 < η / 2 := by positivity
  obtain ⟨N, hNμ, hNν⟩ := ((hdom μ hfμ).eventually (Metric.ball_mem_nhds _ hη2)).and
    ((hdom ν hfν).eventually (Metric.ball_mem_nhds _ hη2)) |>.exists
  set FN : Z → ℝ := fun z => max (-(N : ℝ)) (min (N : ℝ) (F z)) with hFN
  have hFNlip : LipschitzWith 1 FN := (hF.const_min _).const_max _
  have hFNι : (fun x => FN (ι x)) = fun x => max (-(N : ℝ)) (min (N : ℝ) (f x)) := by
    funext x
    simp only [hFN, hFι]
  have hFNb : ∃ C, ∀ z, |FN z| ≤ C := ⟨N, fun z => abs_le.2
    ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
      (min_le_left _ _)⟩⟩
  obtain ⟨hcμ, hcν⟩ := hconv FN hFNlip hFNb
  rw [hFNι] at hcμ hcν
  filter_upwards [hιk, hcμ.eventually (Metric.ball_mem_nhds _ hη2),
    hcν.eventually (Metric.ball_mem_nhds _ hη2)] with k hk hkμ hkν
  refine ⟨fun x => FN (ιk k x), fun a b => ?_, ?_, ?_⟩
  · have h1 := hFNlip.dist_le_mul (ιk k a) (ιk k b)
    rw [Real.dist_eq, hk a b, NNReal.coe_one, one_mul] at h1
    exact h1
  · rw [Real.dist_eq] at hNμ hkμ
    calc |(∫ x, FN (ιk k x) ∂(μk k)) - ∫ x, f x ∂μ|
        ≤ |(∫ x, FN (ιk k x) ∂(μk k)) - ∫ x, max (-(N : ℝ)) (min (N : ℝ) (f x)) ∂μ| +
          |(∫ x, max (-(N : ℝ)) (min (N : ℝ) (f x)) ∂μ) - ∫ x, f x ∂μ| := abs_sub_le _ _ _
      _ ≤ η := by linarith
  · rw [Real.dist_eq] at hNν hkν
    calc |(∫ x, FN (ιk k x) ∂(νk k)) - ∫ x, f x ∂ν|
        ≤ |(∫ x, FN (ιk k x) ∂(νk k)) - ∫ x, max (-(N : ℝ)) (min (N : ℝ) (f x)) ∂ν| +
          |(∫ x, max (-(N : ℝ)) (min (N : ℝ) (f x)) ∂ν) - ∫ x, f x ∂ν| := abs_sub_le _ _ _
      _ ≤ η := by linarith

variable (E) in
/-- **Child (P3-a1): fixed-time weak convergence through a common metric space.** Data of
(P3-a). There are a metric space `Z`, an isometric embedding `ι` of the limit slice `𝒳_s` and
maps `ιk` of the rows, eventually isometric for `d_{Tₖ + s}`, such that every bounded
`1`-Lipschitz `F` on `Z` has `∫ F ∘ ιk dν_{qₖ, tₖ; Tₖ + s} → ∫ F ∘ ι dν_{q∞; s}` and
`∫ F ∘ ιk dν_{xₖ, Tₖ; Tₖ + s} → ∫ F ∘ ι dν_s`.

*Why true.* Take `Z = Cr.Space s`, `ι` the limit embedding and `ιk` the row embeddings at `s`.
The row slab flow's slice at `s` is the row manifold with `d_{Tₖ + s}` (the slab pair's support
is the whole compact row) and its kernels are the conjugate kernels; the slab conjugate flow is
the pole kernel `ν_{xₖ, Tₖ}`. Ambient `W₁` convergence of the embedded kernels at `s`
(`ν_{qₖ; s} → ν_{q∞; s}` from the point convergence via `pointConvergesWithin_iff`, `s < t∞`;
`ν_{xₖ; s} → ν_s` from `ConvergesWithinOnCompacts`) then gives the integral convergence by the
easy Kantorovich–Rubinstein bound `abs_integral_comp_sub_le_mul_wassersteinOnePrimal`.
CAVEAT (the substance): both convergences carry `J = ∅` and exceptional time sets `Eₙ` with
`|Eₙ| → 0`, which may contain the fixed `s` (then `s` need not even be an embedded row time);
convergence AT `s` is Bamler II's time-wise convergence at a time where the limit is future
continuous (`IsFutureContinuous` is a field of `IsLimitRowSlabLimit`). Note that failure at
`s` only passes to EARLIER times, so a.e. good times `s' < s` do not suffice without
left-continuity of the limit `W₁` distance. *Size:* 250–400; split bridges / time-wise step. -/
def WeakBckwdsDevKernelSeparationFixedTimeWeakConvergenceStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ κ : ℕ → ℕ, StrictMono κ →
  ∀ (q : ∀ k, (X (L.subsequence (ξ (κ₀ (κ k))))).data.M) (qlim : Rl.flow.SpaceTime),
    (qlim.time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
    Tendsto (fun k => t (L.subsequence (ξ (κ₀ (κ k)))) -
      (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop (𝓝 (qlim.time : ℝ)) →
    CentredLimitPointsConverge Cr κ
      (fun k => t (L.subsequence (ξ (κ₀ (κ k)))) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
      q qlim →
  ∀ (s : Rl.times) (hs : s ≤ qlim.time), (s : ℝ) < qlim.time → -132 ≤ (s : ℝ) →
  ∃ (Z : Type u) (_ : MetricSpace Z) (ι : Rl.flow.Slice s → Z)
    (ιk : ∀ k, (X (L.subsequence (ξ (κ₀ (κ k))))).data.M → Z),
    Isometry ι ∧
    (∀ᶠ k in atTop, ∀ a b, dist (ιk k a) (ιk k b) =
      weakBckwdsDevDist (X (L.subsequence (ξ (κ₀ (κ k)))))
        ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s) a b) ∧
    ∀ F : Z → ℝ, LipschitzWith 1 F → (∃ C, ∀ z, |F z| ≤ C) →
      Tendsto (fun k => ∫ w, F (ιk k w) ∂(conjugateKernelMeasure
          (X (L.subsequence (ξ (κ₀ (κ k))))).data.S.base.metric
          (X (L.subsequence (ξ (κ₀ (κ k))))).kernel (t (L.subsequence (ξ (κ₀ (κ k)))))
          (q k) ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s))) atTop
        (𝓝 (∫ w, F (ι w) ∂(Rl.flow.kernel s qlim.time hs qlim.point))) ∧
      Tendsto (fun k => ∫ w, F (ιk k w) ∂(conjugateKernelMeasure
          (X (L.subsequence (ξ (κ₀ (κ k))))).data.S.base.metric
          (X (L.subsequence (ξ (κ₀ (κ k))))).kernel (X (L.subsequence (ξ (κ₀ (κ k))))).time
          (X (L.subsequence (ξ (κ₀ (κ k))))).data.basepoint
          ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s))) atTop
        (𝓝 (∫ w, F (ι w) ∂(Rl.conjugate.probability s : Measure (Rl.flow.Slice s))))

/-- **(P3-a) over (P3-a1) and the generic (P3-a2).** -/
theorem weakBckwdsDevKernelSeparationFixedTimeTestApprox_of_children
    (h1 : WeakBckwdsDevKernelSeparationFixedTimeWeakConvergenceStatement.{u} E)
    (h2 : LipschitzTestApproxOfEmbeddedConvergenceStatement.{u}) :
    WeakBckwdsDevKernelSeparationFixedTimeTestApproxStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim hqt
    httend hconv s hs hslt hs132 f hlip hint₁ hint₂ η hη
  obtain ⟨Z, _, ι, ιk, hι, hιk, hF⟩ := h1 n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀
    Rl Cr hlim κ hκ q qlim hqt httend hconv s hs hslt hs132
  exact h2 (Rl.flow.Slice s) Z (fun k => (X (L.subsequence (ξ (κ₀ (κ k))))).data.M)
    (fun k => weakBckwdsDevDist (X (L.subsequence (ξ (κ₀ (κ k)))))
      ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s)) ι ιk
    (Rl.flow.kernel s qlim.time hs qlim.point)
    (Rl.conjugate.probability s : Measure (Rl.flow.Slice s))
    (fun k => conjugateKernelMeasure
      (X (L.subsequence (ξ (κ₀ (κ k))))).data.S.base.metric
      (X (L.subsequence (ξ (κ₀ (κ k))))).kernel (t (L.subsequence (ξ (κ₀ (κ k)))))
      (q k) ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s))
    (fun k => conjugateKernelMeasure
      (X (L.subsequence (ξ (κ₀ (κ k))))).data.S.base.metric
      (X (L.subsequence (ξ (κ₀ (κ k))))).kernel (X (L.subsequence (ξ (κ₀ (κ k))))).time
      (X (L.subsequence (ξ (κ₀ (κ k))))).data.basepoint
      ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s))
    hι hιk hF f hlip hint₁ hint₂ η hη

/-! ## The glue -/

/-- **(P3) over the test-approximation child (P3-a).** A limit separation with margin `δ > 0`
is approximated within `δ/4` by row tests; the row failure and `mₖ → m̄` contradict it. -/
theorem weakBckwdsDevKernelSeparationFixedTimePassage_of_testApprox
    (hA : WeakBckwdsDevKernelSeparationFixedTimeTestApproxStatement.{u} E) :
    WeakBckwdsDevKernelSeparationFixedTimePassageStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL B ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim
    hqt httend hconv hm s hs hslt hs132 hfail hsep
  obtain ⟨f, hlip, hint₁, hint₂, hgap⟩ := hsep
  set δ : ℝ := ((∫ w, f w ∂(Rl.flow.kernel s qlim.time hs qlim.point)) -
      ∫ w, f w ∂(Rl.conjugate.probability s : Measure (Rl.flow.Slice s))) - (mlim - B)
    with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have happ := hA n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim
    hqt httend hconv s hs hslt hs132 f hlip hint₁ hint₂ (δ / 4) (by positivity)
  have hmev := hm.eventually (Metric.ball_mem_nhds mlim (show 0 < δ / 4 by positivity))
  obtain ⟨k, ⟨g, hg, hgq, hgx⟩, hk, hmk⟩ := (happ.and (hfail.and hmev)).exists
  have hrow := hk g hg
  rw [Real.dist_eq, abs_lt] at hmk
  rw [abs_le] at hgq hgx
  linarith [hgq.1, hgq.2, hgx.1, hgx.2, hmk.1, hmk.2]

/-- **(P3) over (P3-a1) alone** ((P3-a2) is proved). -/
theorem weakBckwdsDevKernelSeparationFixedTimePassage_of_weakConvergence
    (h1 : WeakBckwdsDevKernelSeparationFixedTimeWeakConvergenceStatement.{u} E) :
    WeakBckwdsDevKernelSeparationFixedTimePassageStatement.{u} E :=
  weakBckwdsDevKernelSeparationFixedTimePassage_of_testApprox
    (weakBckwdsDevKernelSeparationFixedTimeTestApprox_of_children h1
      lipschitzTestApproxOfEmbeddedConvergence)

end RicciFlow.Bamler.Structure

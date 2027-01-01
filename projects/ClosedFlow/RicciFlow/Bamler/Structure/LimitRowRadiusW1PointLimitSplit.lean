/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastWidePotentialProof
import RicciFlow.Bamler.Structure.LimitRowRegularScaleSubconvergeVarying

/-! # (LR-P), the varying-age point limit from a `W₁` bound, over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, Claim
`Cl_x_pp_no_expansion`, lines 7240–7285; Bamler II, arXiv:2008.09298v2,
`synthflow31-arxiv-2.tex`: `Thm_compactness_sequence_pts` (l.4050, journal Theorem 6.20, and
journal Remark 6.21), `Thm_smooth_convergence` (l.5430, Theorem 9.31) and `Thm_conv_parab_nbhd`
(l.6202, Theorem 9.58).

`limitRowRadiusW1PointLimit_of_children` proves the frozen `LimitRowRadiusW1PointLimitStatement`
(J49, `WeakBckwdsDevNoExpansionCurvPastWidePotentialProof.lean`) over three children. The proof
is the proved varying-age subconvergence `limitRowRegularScaleSubconverge'_of_children`
(`LimitRowRegularScaleSubconvergeVarying.lean`) with the floors `r_Rm ≥ ρ`, `f ≤ ρ⁻¹` replaced
by the floor `r_Rm ≥ r` and the `W₁` bound `D₁`:

* **(T) `LimitRowRadiusW1TransportStatement`**: the `W₁` bound, read on the slab pair, is a
  transport bound `d_{W₁}(δ_w, ν_{p,T; T-s}) ≤ D₁` (the integral of the distance against a
  probability measure is the transport cost to a Dirac mass);
* **(K) `LimitRowRadiusW1PointKernelStatement`**: a within-`C` limit `μ` of the backward kernels
  of such row points is the backward kernel of a point of `R` at `-a` (the shared core);
* **(G) `LimitRowRadiusW1LimitRegularStatement`**: a within-`C` limit of such row points lies
  in `ℛ` (Theorem 9.58 with the volume floor of Bamler I).

The steps: a tail with ages in `[a/2, 2a]` and slabs starting below `-4a`; the points in the slab
pairs (full support of the pole kernel, `thm1528Pole_slabConjugate_support_eq_univ`); journal
Theorem 6.20 (`ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit`) with (T); (K) identifies
the limit flow; `pointConvergesWithin_iff`; (G) puts the limit point in `ℛ`.

**3a-D's (P) is the constant-age case.** `weakBckwdsDevAnchorPointLimit_of_radiusW1PointLimit`
derives `WeakBckwdsDevAnchorPointLimitStatement` (`WeakBckwdsDevAnchorDensityFloor.lean`) from
(LR-P) at `α ≡ -s₀`; so (T), (K), (G) close both (P) and (LR-P).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] borelOf
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (T): the `W₁` bound is a transport bound on the slab pair** (Bamler II, Definition
of `d_{W₁}`; the only coupling of a Dirac mass with `ν` is the product). For a limit row, an age
`s > 0`, a point `w` of the slab pair at the relative time `-s`: if
`∫ d_{T-s}(w, ·) dν_{p,T; T-s} ≤ D₁`, then `d_{W₁}(δ_w, ν_{p,T; T-s}) ≤ D₁` for the slab
conjugate flow.

*Why true (route).* The slab conjugate measure at `-s`, pushed to the row slice, is the row
conjugate kernel measure `ν_{p,T; T-s}` (as in the proof of `LimitRow.slab_wassersteinOnePrimal_le`,
`Thm1560RowSlabGaussianProof.lean:121`, via `ofConjugateHeatFlowSupport_map_kernel` and
`shift_conjugateKernelMeasure_gen`); the slice distance is the row distance at `T - s` (`hed`
there); the product coupling `δ_w ⊗ ν` has cost `∫ d(w, ·) dν`.

*Refute note.* True as stated (the bound is an upper bound on an infimum over couplings). The
time `-s` must lie in the slab, which the binder `h` records. Size: 40–80 lines. Trap (J63): in
this file's instance context (`borelOf` local) the coercion of `Z.slabPair.conjugate.probability`
to `Measure (Z.slabPair.flow.Slice _)` fails to synthesize `MeasurableSpace` on the support
subtype; prove it in a file without the `borelOf` local instance, or state the measures through
`wassersteinOnePrimal_dirac` only. -/
def LimitRowRadiusW1TransportStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : LimitRow.{u} E Y) (s D₁ : ℝ), 0 < s →
    ∀ (h : -s ∈ Z.slabPair.times) (w : Z.slabPair.flow.Slice ⟨-s, h⟩),
      ∫⁻ z, riemannianEDistOf (Z.S.base.metric (Z.T - s)) (show Z.M from w.val) z
          ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p (Z.T - s) ≤ ENNReal.ofReal D₁ →
        wassersteinOnePrimal (Measure.dirac w).toProbabilityMeasure
          (Z.slabPair.conjugate.probability ⟨-s, h⟩) ≤ ENNReal.ofReal D₁

variable (E) in
/-- **Child (K), the shared core: the kernel limit of row points with a radius floor and a `W₁`
bound is a point kernel** (Bamler II `Thm_compactness_sequence_pts` with journal Remark 6.21,
`Thm_conv_parab_nbhd`; Bamler III l.7262–7285). Along an `𝔽`-limit `(φ, R, C)` of limit rows
with tolerances `→ 0`, let row points `xs n` of the slab pairs along `φ ∘ σ`, at the relative
times `-s n` with `s n → a > 0`, have `r_Rm ≥ r` at `T - s n` and
`∫ d_{T - s n}(xs n, ·) dν_{p,T; T - s n} ≤ D₁`, and let their backward kernels converge within
`C` (reindexed along `σ`, on compacts) to a conjugate heat flow `μ` of `R` on the open past of
`-a` with variance `≤ H_n (-a - t)`. Then `μ` is the backward kernel of a point of `R` at `-a`.

*Why true (route).* That of the proved `limitRowRegularScalePointLimit'` (window route,
`LimitRowRegularScalePointLimitProved.lean`), with the potential floor replaced by the `W₁` bound:
at a time `t₀ < -a` near `-a`, `μ_{t₀}` has mass `≥ 1/2` in `B(z, C√(-a - t₀))` for a point `z`
of `R_{t₀}`; points `zᵢ → z` within `C` lie in `P(xs i; r)`, so `z ∈ ℛ*` with an unscathed
neighbourhood `P°(z; r/2, -T⁻, T*)` (Theorem 9.58). The `W₁` bound at `-s n`, i.e. the
membership of `(xs n)` in `P*(pᵢ, Tᵢ; D₁, -s n)`, passes to the limit (`d_{W₁}(ν_{x∞}, ν^∞) ≤ D₁`
at all earlier times), and it is what excludes Theorem 9.58(a),(b) (`T* < -a - t₀ + r²`): a
neighbourhood that dies before `-a` carries pole density `→ 0` near it, whereas the points stay
`W₁`-close to the pole kernel.

*Refute note / risk.* Not vacuous (static flat rows, `xs n` the poles). This is the place where
the generic metric-flow statement fails (journal Remark 6.21; the neckpinch example after
Theorem 9.58), so the proof must use that the rows are smooth closed flows up to `T` and the `W₁`
bound at the time `-s n` itself, not only at earlier times. The proved analogue uses `f ≤ ρ⁻¹`
in exactly this step; deriving `f ≤ ρ⁻¹` from the `W₁` bound would be (LR-PF), which is proved
FROM (LR-P) (circular — do not use that route). Size: 400+, split first along the window route
of `limitRowRegularScalePointLimit'_of_glueChildren` (base, survival, glue chart). -/
def LimitRowRadiusW1PointKernelStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ (r D₁ : ℝ), 0 < r →
      ∀ σ : ℕ → ℕ, StrictMono σ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) →
      ∀ xs : ∀ n, (Z (φ (σ n))).slabPair.flow.SpaceTime,
        (∀ n, ((xs n).time : ℝ) = -s n) →
        (∀ n, ENNReal.ofReal r ≤ curvatureRadius (Z (φ (σ n))).S
          (show (Z (φ (σ n))).M from (xs n).point.val) ((Z (φ (σ n))).T - s n)) →
        (∀ n, ∫⁻ w, riemannianEDistOf ((Z (φ (σ n))).S.base.metric ((Z (φ (σ n))).T - s n))
            (show (Z (φ (σ n))).M from (xs n).point.val) w
            ∂conjugateKernelMeasure (Z (φ (σ n))).S.base.metric (Z (φ (σ n))).K
              (Z (φ (σ n))).T (Z (φ (σ n))).p ((Z (φ (σ n))).T - s n) ≤ ENNReal.ofReal D₁) →
      ∀ (ha' : -a ∈ R.times)
        (μ : (R.flow.restrict (inter_subset_left :
          R.times ∩ Iio (-a) ⊆ R.times)).ConjugateHeatFlow),
        (∀ t, MeasureTheory.metricVariance (μ.probability t).toMeasure
            (μ.probability t).toMeasure ≤
          ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (-a - t))) →
        MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts
          (C.reindex (Option.map σ))
          (fun o => (limitRowFamily Z φ R (o.map σ)).times ∩
            Iio (o.elim (-a) fun n => ((xs n).time : ℝ)))
          (fun _ => inter_subset_left)
          (fun o => match o with
            | none => μ
            | some n => MetricFlow.kernelFlowFrom _ (xs n).time (xs n).point
                inter_subset_left fun _ hs => hs.2.le) ∅ →
        ∃ p : R.flow.Slice ⟨-a, ha'⟩,
          μ = MetricFlow.kernelFlowFrom R.flow ⟨-a, ha'⟩ p inter_subset_left fun _ hs => hs.2.le

variable (E) in
/-- **Child (G): within-`C` limits of row points with a radius floor and a `W₁` bound are
regular** (Bamler II `Thm_conv_parab_nbhd`, Theorem 9.58, and `Thm_smooth_convergence`,
`ℛ* ⊆ ℛ^∞`; Bamler I, arXiv:2008.07093v3, the Nash entropy at a point `W₁`-close to the pole and
the volume lower bound at the curvature scale). Along an `𝔽`-limit `(φ, R, C)` of limit rows with
tolerances `→ 0`, row points `x k` of a subsequence `κ` at ages `α k → a > 0` with
`r_Rm(x k, T - α k) ≥ r > 0` and `∫ d_{T-α k}(x k, ·) dν_{p,T; T-α k} ≤ D₁` that converge
within `C` at the relative times `-α k` to `p` have `p ∈ ℛ`.

*Why true (route).* The `W₁` bound and `𝒩_{p,T}(τ) ≥ -Y` bound the pointed Nash entropy at
`(x k, T - α k)` at scale `r²` from below (Bamler I, the oscillation of `𝒩` under `d_{W₁}`), so
`|B(x k, r)| ≥ c(Y, D₁, r, a) rⁿ`; `P(x k; r)` is unscathed with `|Rm| ≤ r⁻²`. Theorem 9.58 at
`D = r/2`, `T^± = r²/4` gives `p ∈ ℛ*`, and `ℛ* ⊆ ℛ` (Theorem 9.31; Definition 9.30). The proved
`limitRowRegularScaleLimitSlice'` is the same statement with the potential floor in place of the
`W₁` bound (the potential floor is used there for the volume floor only).

*Refute note.* Not vacuous (static flat rows). Without the radius floor `p` can be singular;
without a lower Nash bound at `x k` the volume floor fails. Size: 200–300 lines. -/
def LimitRowRadiusW1LimitRegularStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
    ∀ (a r D₁ : ℝ), 0 < a → 0 < r →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ α : ℕ → ℝ, Tendsto α atTop (𝓝 a) →
    ∀ x : ∀ k, (Z (φ (κ k))).M,
      (∀ k, ENNReal.ofReal r ≤
        curvatureRadius (Z (φ (κ k))).S (x k) ((Z (φ (κ k))).T - α k)) →
      (∀ k, ∫⁻ w, riemannianEDistOf ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T - α k))
          (x k) w ∂conjugateKernelMeasure (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).K
            (Z (φ (κ k))).T (Z (φ (κ k))).p ((Z (φ (κ k))).T - α k) ≤ ENNReal.ofReal D₁) →
      ∀ p : R.flow.SpaceTime, LimitRowAlongPointsConverge C κ (fun k => -α k) x p →
        p ∈ R.flow.regularPart

/-! ## The closure -/

/-- **(LR-P) over (T), (K) and (G).** See the module docstring. -/
theorem limitRowRadiusW1PointLimit_of_children
    (htr : LimitRowRadiusW1TransportStatement.{u} E)
    (hpk : LimitRowRadiusW1PointKernelStatement.{u} E)
    (hreg : LimitRowRadiusW1LimitRegularStatement.{u} E) :
    LimitRowRadiusW1PointLimitStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a r D₁ ha hr κ hκ s hs x hxr hxw
  have hφ : StrictMono φ := hZ.1
  have hR : R.times = Iic 0 := hZ.2.1
  have hev1 : ∀ᶠ k in atTop, (Z (φ (κ k))).shiftStart ≤ -4 * a :=
    ((LimitRow.shiftStart_tendsto_atBot Z hlim).comp
      (hφ.comp hκ).tendsto_atTop).eventually (eventually_le_atBot _)
  have hev2 : ∀ᶠ k in atTop, s k ∈ Icc (a / 2) (2 * a) :=
    hs.eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev1.and hev2)
  let κ₁ : ℕ → ℕ := fun k => κ (k + N)
  have hκ₁ : StrictMono κ₁ := hκ.comp fun _ _ h => Nat.add_lt_add_right h N
  have hstart : ∀ n, (Z (φ (κ₁ n))).shiftStart ≤ -4 * a := fun n =>
    (hN (n + N) (Nat.le_add_left N n)).1
  have hsI : ∀ n, s (n + N) ∈ Icc (a / 2) (2 * a) := fun n =>
    (hN (n + N) (Nat.le_add_left N n)).2
  have htmem : ∀ n, -s (n + N) ∈ Icc (Z (φ (κ₁ n))).shiftStart 0 := fun n =>
    ⟨by linarith [hstart n, (hsI n).2], by linarith [(hsI n).1]⟩
  have hsupp : ∀ n, x (n + N) ∈ ((Z (φ (κ₁ n))).slabConjugate.probability ⟨-s (n + N), htmem n⟩ :
      Measure ((Z (φ (κ₁ n))).slabFlow.Slice ⟨-s (n + N), htmem n⟩)).support := fun n => by
    rw [(Z (φ (κ₁ n))).thm1528Pole_slabConjugate_support_eq_univ
      ⟨-s (n + N), by linarith [hstart n, (hsI n).2], by linarith [(hsI n).1]⟩]
    exact mem_univ _
  let xs₀ : ∀ n, (Z (φ (κ₁ n))).slabPair.flow.SpaceTime := fun n =>
    ⟨⟨-s (n + N), htmem n⟩, ⟨x (n + N), hsupp n⟩⟩
  have hDn : ∀ n, wassersteinOnePrimal (Measure.dirac (xs₀ n).point).toProbabilityMeasure
      ((Z (φ (κ₁ n))).slabPair.conjugate.probability (xs₀ n).time) ≤ ENNReal.ofReal D₁ :=
    fun n => htr Y (Z (φ (κ₁ n))) (s (n + N)) D₁ (by linarith [(hsI n).1]) (htmem n)
      (xs₀ n).point (hxw (n + N))
  have hT : Tendsto (fun n => ((xs₀ n).time : ℝ)) atTop (𝓝 (-a)) :=
    (hs.comp (tendsto_add_atTop_nat N)).neg
  have hconv := hZ.2.2.2.2.2.2.2
  have hQ := hconv.comp_strictMono hκ₁
  have hH : ∀ o : Option ℕ, (limitRowFamily Z φ R (o.map κ₁)).flow.IsHConcentrated
      (bamlerHn (Module.finrank ℝ E)) := by
    intro o
    cases o with
    | none => exact (hZ.2.2.2.1 ∅ (empty_subset _)).concentrated
    | some n =>
      exact (Z (φ (κ₁ n))).slabFlow_isHConcentrated.restrictSupport _
  have hneg : -a ∈ Iic (0 : ℝ) := by
    change -a ≤ 0
    linarith only [ha]
  obtain ⟨κ', hκ', μ, hvar, hμ⟩ := hQ.exists_kernelFlowFrom_limit
    (ordConnected_Iic (a := (0 : ℝ))) hH (fun n => (xs₀ n).time) (tlim := -a) hT hneg
    ⟨-a - 1, by change -a - 1 ≤ 0; linarith only [ha], by linarith only⟩
    (fun n => (xs₀ n).point) hDn
  have ha' : -a ∈ R.times := by
    rw [hR]
    exact hneg
  let σ : ℕ → ℕ := fun n => κ₁ (κ' n)
  have hconv' := conjugateFlowConvergesWithinOnCompacts_reindex_congr
    (P := limitRowFamily Z φ R) (C := C) (f := fun o => (o.map κ').map κ₁)
    (g := Option.map σ) (funext fun o => by cases o <;> rfl)
    (S' := fun o => (limitRowFamily Z φ R (o.map σ)).times ∩
      Iio (o.elim (-a) fun n => ((xs₀ (κ' n)).time : ℝ)))
    (hS' := fun _ => inter_subset_left) (funext fun o => by cases o <;> rfl)
    (μ' := fun o => match o with
      | none => μ
      | some n => MetricFlow.kernelFlowFrom _ (xs₀ (κ' n)).time (xs₀ (κ' n)).point
          inter_subset_left fun _ hs => hs.2.le)
    (fun o => by cases o <;> exact HEq.rfl) hμ
  obtain ⟨p, hp⟩ := hpk Y Z hlim φ R C hZ a ha r D₁ hr σ (hκ₁.comp hκ')
    (fun n => s (κ' n + N)) ((hs.comp (tendsto_add_atTop_nat N)).comp hκ'.tendsto_atTop)
    (fun n => xs₀ (κ' n)) (fun _ => rfl) (fun n => hxr (κ' n + N)) (fun n => hxw (κ' n + N))
    ha' μ hvar
    (conjugateFlowConvergesWithinOnCompacts_reindex_congr (P := limitRowFamily Z φ R)
      (C := C) rfl rfl (fun o => by cases o <;> exact HEq.rfl) hconv')
  have hpc : LimitRowAlongPointsConverge C (κ ∘ fun n => κ' n + N)
      (fun k => -s (κ' k + N)) (fun k => x (κ' k + N)) ⟨⟨-a, ha'⟩, p⟩ := by
    refine ⟨fun n => xs₀ (κ' n), fun _ => ⟨rfl, rfl⟩, ?_⟩
    rw [MetricFlow.Correspondence.pointConvergesWithin_iff]
    refine ⟨hT.comp hκ'.tendsto_atTop, ?_⟩
    refine conjugateFlowConvergesWithinOnCompacts_reindex_congr rfl
      (funext fun o => by cases o <;> rfl) (fun o => ?_) hconv'
    cases o with
    | none => exact heq_of_eq hp
    | some n => exact HEq.rfl
  have hκN : StrictMono fun n => κ' n + N := fun _ _ h => Nat.add_lt_add_right (hκ' h) N
  refine ⟨fun n => κ' n + N, hκN, ⟨⟨-a, ha'⟩, p⟩, ?_, rfl, hpc⟩
  exact hreg Y Z hlim φ R C hZ a r D₁ ha hr (κ ∘ fun n => κ' n + N) (hκ.comp hκN)
    (fun k => s (κ' k + N)) ((hs.comp (tendsto_add_atTop_nat N)).comp hκ'.tendsto_atTop)
    (fun k => x (κ' k + N)) (fun k => hxr (κ' k + N)) (fun k => hxw (κ' k + N)) _ hpc

/-! ## 3a-D's (P) is the constant-age case of (LR-P) -/

/-- **3a-D's (P) from (LR-P)** at the constant ages `α ≡ -s₀` (`T - (-s₀) = T + s₀`). -/
theorem weakBckwdsDevAnchorPointLimit_of_radiusW1PointLimit
    (hP : LimitRowRadiusW1PointLimitStatement.{u} E) :
    WeakBckwdsDevAnchorPointLimitStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ s₀ r D₁ hs₀ hr κ hκ x hxr hxw
  obtain ⟨κ', hκ', xinf, hreg, htime, hconv⟩ := hP Y Z hlim φ R C hZ (-s₀) r D₁
    (by linarith [hs₀.2]) hr κ hκ (fun _ => -s₀) tendsto_const_nhds x
    (fun k => by rw [sub_neg_eq_add]; exact hxr k)
    (fun k => by rw [sub_neg_eq_add]; exact hxw k)
  refine ⟨κ', hκ', xinf, hreg, by rw [htime, neg_neg], ?_⟩
  simpa only [neg_neg] using hconv

/-- **3a-D's (P) over (T), (K) and (G).** -/
theorem weakBckwdsDevAnchorPointLimit_of_children
    (htr : LimitRowRadiusW1TransportStatement.{u} E)
    (hpk : LimitRowRadiusW1PointKernelStatement.{u} E)
    (hreg : LimitRowRadiusW1LimitRegularStatement.{u} E) :
    WeakBckwdsDevAnchorPointLimitStatement.{u} E :=
  weakBckwdsDevAnchorPointLimit_of_radiusW1PointLimit
    (limitRowRadiusW1PointLimit_of_children htr hpk hreg)

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitPastSplittingChildren
import RicciFlow.Bamler.Structure.CentredLimitCentreSubconvergeProof

/-! # The base-change kernel floor, split at the limit level

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7100–7131 (`SYNChangeBaseConv` at line 7123, the splitting on `ℛ_{(-∞,-1)}` at line 7131);
Bamler II, arXiv:2008.09298v2, Theorem 6.40 (`Thm_change_basepoints`), Theorem 9.31 (smooth
convergence on `ℛ`), Proposition `Prop_supp_XX` (supports of conjugate heat flows).
Units as in `CentredPastFlatLimitAdapterChildren.lean`: forward rows pointed at
`(pᵢ, zᵢ + 1/2)`, the centre `(pᵢ, zᵢ)` at shifted time `-1/2`.

The frozen `CentredBaseKernelFloorStatement` (`CentredLimitPastSplittingChildren.lean`) is closed
here by `centredBaseKernelFloor_of_limitChildren`, using the given `𝔽`-limit
`IsLimitRowSlabLimit (h.limitRow Y hent) φ R C`. The generic row-level route
(`CentredBaseKernelFloorChildren.lean`: `KernelPoleChangeDistanceStatement`,
`KernelFloorOfDistanceStatement`, and `KernelFloorOfDistanceChildren.lean`) is **off-route** for
this closure; `KernelPoleChangeDistanceStatement` is not needed (see (α)).

## Split

* (α) **Pole convergence, proved** (`centredPoleChartSubconverge_of_chart`). Along every
  subsequence `κ`, a further subsequence and a regular chart point `x∞ = c₀(q₀, -1/2)` with
  `(pᵢ, zᵢ) → x∞` within `C`. Boundedness of the poles comes from the proved diagonal Harnack
  floor `CentredPastRows.limitRow_centre_floor` (`r_Rm(pᵢ, zᵢ) ≥ 1`, potential `f ≤ ρ⁻¹` at the
  centre), fed to the proved `limitRowRegularScaleSubconverge'`; regularity of `x∞` is the
  existing frozen node `CentredLimitCentreChartStatement` (Lane A, a binder).
* (β) **Base-changed kernel convergence** (`CentredBaseKernelLimitConvergenceStatement`, child),
  over the local placeholder `CentredRepointedKernelPointLimitStatement` (BP-local: change of
  basepoint at moving regular points; to be discharged by Lane A's shared (BP) plus Theorem
  9.31 via an adapter, not proved here). Lane A's `CentredBaseChangeFlowIsometryStatement` (K1)
  is not bound.
* (γ) **Positivity of the limit kernel** (`CentredLimitBaseKernelPositiveStatement`, child).
* (δ) **Glue, proved**: a sub-subsequence lemma (`exists_eventually_of_subseq`) and a compact
  floor lemma (`exists_floor_of_continuousOn_pos`).

## Refute verdicts

(β) The literal premise "`Lc` gives kernel convergence with a moving pole" is **false**:
`SliceConvergence` has no kernel-convergence field, only `density_lower` for the forward pole
`(pᵢ, zᵢ + 1/2)`, and `Lc` is not tied to `C` (the frozen target quantifies over every `Lc`).
So (β) must contain (i) the identification of `Lc`'s chart points with points of `ℛ` through
`C` (compactness of good row points: `density_lower` plus `radius_lower`, Bamler II
Theorem 9.31 setting), and (ii) convergence of the base-pole densities at those moving points.
`x∞ ∈ ℛ` is used (α), so `K(x∞; ·)` is a function on chart images (condition (5) of
`RegularChart`). The base-change input enters only through the BP-local placeholder.
(γ) True given full support and the strong maximum principle; producers named in its
docstring. Shared risk with the frozen target: positivity on every component of `ℛ_t` met by a
chart rests on `supp ν_{x∞;t} = R_t` (`Prop_supp_XX` plus `R.fullSupport`).

No `hBoot`, Box210 nullity, `Thm214Nash`, `NoncollapsedRFLimit*`, all-`φ` or all-`Δ` input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Vocabulary -/

/-- `v` is a continuous density, in the regular chart `c'` at chart time `t ≤ 𝔱(x)`, of the
limit conjugate heat kernel `ν_{x;t}`: the pullback of `ν_{x;t}` under the slice map is
`v dg'_t` (the form of condition (5) of `RegularChart`). -/
def IsBaseKernelChartDensity {I : Set ℝ} (F : MetricFlow.{u} I) (x : F.SpaceTime)
    (c' : F.RegularChart) (t : ℝ) (ht : t ∈ c'.times) (hle : t ≤ (x.time : ℝ))
    (v : c'.Carrier → ℝ) : Prop :=
  Continuous v ∧
    Measure.comap (c'.slice ⟨t, ht⟩)
        (F.kernel ⟨t, c'.times_subset ht⟩ x.time hle x.point) =
      (riemannianVolumeMeasure (𝓡 c'.dim) c'.Carrier (c'.metric t)).withDensity
        fun y => ENNReal.ofReal (v y)

/-! ## (α) Pole convergence -/

/-- **(α) The centres subconverge to a regular chart point, along every subsequence.** -/
def CentredPoleChartSubconvergeStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∃ κ' : ℕ → ℕ, StrictMono κ' ∧
      ∃ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier) (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times),
        c₀.dim = 4 ∧ Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times ∧
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) (fun n => p (φ (κ (κ' n))))
          (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩))

/-- **(α), proved over the existing chart node.** The bound on the poles is the proved diagonal
Harnack floor `limitRow_centre_floor`; `KernelPoleChangeDistanceStatement` is not used. -/
theorem centredPoleChartSubconverge_of_chart
    (hchart : CentredLimitCentreChartStatement.{u} E) :
    CentredPoleChartSubconvergeStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ
  obtain ⟨ρ, hρ, hfl⟩ := h.limitRow_centre_floor Y hent
  obtain ⟨κ', hκ', xinf, xs, hxs, hc⟩ := limitRowRegularScaleSubconverge' (E := E) Y
    (h.limitRow Y hent) (h.limitRow_tolerance_tendsto Y hent) φ R C hlim (1 / 2)
    (by norm_num) ρ hρ κ hκ (fun _ => 1 / 2) tendsto_const_nhds
    (fun k => p (φ (κ k))) (fun k => hfl (φ (κ k)))
  have hx : CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2)
      (fun n => p (φ (κ (κ' n)))) xinf :=
    ⟨xs, fun n => ⟨(hxs n).1.trans (by norm_num), (hxs n).2⟩, hc⟩
  obtain ⟨c₀, q₀, hq₀, hd, ht, heq⟩ :=
    hchart hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim (κ ∘ κ') (hκ.comp hκ') xinf hx
  exact ⟨κ', hκ', c₀, q₀, hq₀, hd, ht, heq ▸ hx⟩

/-! ## (β) Base-changed kernel convergence -/

/-- **(BP-local) PLACEHOLDER: change of basepoint at moving regular points.** To be discharged
by Lane A's shared (BP) (Bamler II Theorem 6.40 (ii), change of basepoint) via an adapter;
**do not prove here.** Along the Claim's convergence `(pᵢ, zᵢ) → x∞ = c₀(q₀, -1/2)` within `C`
(along `κ`), for every regular chart `c'` of `R`, chart time `t < -1/2` and continuous chart
density `v` of `ν_{x∞; t}` (`IsBaseKernelChartDensity`), and every sequence of row points
converging within `C` (along `κ ∘ κ'`, at shifted time `t`) to the chart point `c'(y', t)`, the
base-pole kernels `K(pᵢ, zᵢ; xₙ, zᵢ + 1/2 + t)` converge to `v(y')`.

*Adapter from (BP).* (BP) gives `(𝒳ⁱ_{< zᵢ}, ν_{pᵢ,zᵢ}) → (R_{< -1/2}, ν_{x∞})` within `C` on
compact sub-windows; Bamler II Theorem 9.31 (the smooth-convergence engine) for these re-pointed
pairs then gives local smooth convergence of the densities on `ℛ`, in particular this pointwise
statement at points of `ℛ` (`c'(y', t)` is regular by `RegularChart`).

*Why true.* As in the adapter. *Refute.* Not vacuous (static flat rows: Gaussian kernels
converge pointwise). Times are strictly before `𝔱(x∞)`, inside the slab eventually
(`δᵢ⁻¹ → ∞`). The density is any continuous one, which is unique on the chart (the volume has
full support), so the limit value is well defined. -/
def CentredRepointedKernelPointLimitStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ (c' : R.flow.RegularChart) (t : ℝ) (ht : t ∈ c'.times)
      (hle : t ≤ ((c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)).time : ℝ)), t < -1 / 2 →
    ∀ v : c'.Carrier → ℝ,
      IsBaseKernelChartDensity R.flow (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) c' t ht hle v →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (x : ∀ n, (X (φ (κ (κ' n)))).data.M) (y' : c'.Carrier),
      CentredLimitPointsConverge C (κ ∘ κ') (fun _ => t) x (c'.toSpaceTime (y', ⟨t, ht⟩)) →
      Tendsto (fun n => (h.poleSource (φ (κ (κ' n)))).kernel (p (φ (κ (κ' n))))
          (z (φ (κ (κ' n)))).time (x n) ((z (φ (κ (κ' n)))).time + 1 / 2 + t))
        atTop (𝓝 (v y'))

/-- **(β) Child: the base-pole kernel converges on chart images, to a chart density of
`ν_{x∞}`** (Bamler III lines 7123–7125, `SYNChangeBaseConv`; Bamler II Theorems 6.40, 9.31),
over the (BP-local) placeholder `CentredRepointedKernelPointLimitStatement` (an implication
hypothesis). For every chart slice `s < -1/2`, every `Lc` and compact `K`, along a further
subsequence `κ'` and for some `η < -(s + 1/2)`, the kernel `K(pᵢ, zᵢ; Lc.chart x, zᵢ + 1/2 + s + σ)`
converges uniformly on `K × [-η, η]` to a function `u`, continuous there, whose value at
`(x, σ)` is the value at some regular chart point of a continuous chart density of
`ν_{x∞; s + σ}`.

*Why true (route).* (i) Identification: the chart points `Lc.chart i x` have `r_Rm ≥ r` and
forward kernel `≥ c` (`Lc.radius_lower`, `Lc.density_lower`), so they are a bounded
`W₁`-distance from the forward measure; compactness of good row points
(`LimitRowAlongCaptureRoute.lean`, Bamler II Theorem 9.31 setting) and equicontinuity of the
charts (metric convergence) give, along a subsequence, a continuous local isometry
`ι : c.Carrier → ℛ_s` with `Lc.chart x → ι(x)` within `C`, locally uniformly; the worldlines
move `ι(x)` to times `s + σ` inside charts for `|σ| ≤ η` (`ℛ` open, `ι(K)` compact).
(ii) Pointwise convergence at moving points from the placeholder, upgraded to uniform
convergence on `K × [-η, η]` by the usual sequential argument with continuity of the limit
density (smoothness on `ℛ`). Size: 300–450.

*Refute verdict (adversarial).* The reading "`Lc` gives moving-pole kernel convergence" is
false: `SliceConvergence` carries no kernel convergence and no tie to `C`; (i) supplies the tie.
Not vacuous: static flat rows (Gaussians, `u` the Gaussian of `x∞`). Times:
`s + σ ≤ s + η < -1/2`, before `x∞`, and inside the slab once `δᵢ⁻¹ > -s` (only eventual).
`u` is existential but pinned to `ν_{x∞}` by the density clause, which (γ) consumes. -/
def CentredBaseKernelLimitConvergenceStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  CentredRepointedKernelPointLimitStatement.{u} E →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times),
    c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 →
    ∀ Lc : SliceConvergence (h.limitRow Y hent) φ s (c.metric s),
    ∀ K : Set c.Carrier, IsCompact K →
    ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ η : ℝ, 0 < η ∧ η < -(s + 1 / 2) ∧
    ∃ u : c.Carrier → ℝ → ℝ,
      ContinuousOn (fun q : c.Carrier × ℝ => u q.1 q.2) (K ×ˢ Icc (-η) η) ∧
      (∀ x ∈ K, ∀ σ ∈ Icc (-η) η, ∃ (c' : R.flow.RegularChart) (t : ℝ) (ht : t ∈ c'.times)
        (hle : t ≤ ((c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)).time : ℝ)) (y' : c'.Carrier)
        (v : c'.Carrier → ℝ), t = s + σ ∧
        IsBaseKernelChartDensity R.flow (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) c' t ht hle v ∧
        u x σ = v y') ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ σ ∈ Icc (-η) η, ∀ x ∈ K,
        |(h.poleSource (φ (κ (κ' n)))).kernel (p (φ (κ (κ' n))))
            (z (φ (κ (κ' n)))).time (Lc.chart (κ (κ' n)) x)
            ((z (φ (κ (κ' n)))).time + (s + 1 / 2) + σ) - u x σ| ≤ ε

/-! ## (γ) Positivity of the limit kernel -/

/-- **(γ) Child: every continuous chart density of `ν_{x∞; t}`, `t < -1/2`, is positive**
(Bamler III line 7131; Bamler II `Prop_supp_XX` and Theorem 9.31).

*Producers.* Full support: `supp ν_{x∞;t} = R_t` for `t < 𝔱(x∞)` (Bamler II `Prop_supp_XX`:
conjugate heat flows on one flow have equal supports before their final time; the pair field
`MetricFlowPair.fullSupport` gives `supp R.conjugate_t = R_t`). The repository has the field,
not `Prop_supp_XX` for `ν_x`. Strong maximum principle: the chart density solves the conjugate
heat equation (condition (5)); a zero at `(y, t)` forces vanishing on the chart component at
later times, contradicting full support. Repository SMPs are row level
(`kernel_positive_of_forward_and_later_pole`, `KernelPositiveFromLaterPole.lean`; the local
`Analysis/Parabolic/LocalPositivity/*`), not for chart densities of a metric flow. Both are
absent at the limit level, so they are carried by this named child. Size: 300–400.

*Why true.* A continuous density is determined everywhere on the chart by the measure (the
volume has full support), so it equals the smooth density of condition (5) on a neighbourhood
of times; that density is positive by the two producers. At the top chart time below `-1/2`
use a second chart through the same point (`ℛ` is open in space-time).

*Refute verdict (adversarial).* Not vacuous (static flat: Gaussian density). Times strictly
before `𝔱(x∞) = -1/2`, so no Dirac slice is read. Risk (shared with the frozen target and with
K1): positivity on every component of `ℛ_t` met by a chart rests on full support of `ν_{x∞;t}`
on all of `R_t`. -/
def CentredLimitBaseKernelPositiveStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times),
    c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ (c' : R.flow.RegularChart) (t : ℝ) (ht : t ∈ c'.times)
      (hle : t ≤ ((c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)).time : ℝ)), t < -1 / 2 →
    ∀ v : c'.Carrier → ℝ,
      IsBaseKernelChartDensity R.flow (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) c' t ht hle v →
      ∀ y' : c'.Carrier, 0 < v y'

/-! ## (δ) Glue -/

/-- A positive continuous function on a compact set has a positive floor `2m`. -/
theorem exists_floor_of_continuousOn_pos {α : Type*} [TopologicalSpace α] {S : Set α}
    (hS : IsCompact S) {f : α → ℝ} (hf : ContinuousOn f S) (hpos : ∀ x ∈ S, 0 < f x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ S, 2 * m ≤ f x := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hne hf
  have h0 := hpos x₀ hx₀
  refine ⟨f x₀ / 2, by linarith, fun x hx => ?_⟩
  have := isMinOn_iff.mp hmin x hx
  linarith

/-- **Sub-subsequence principle for a floor.** If along every subsequence some further
subsequence satisfies a floor `P η m` eventually, and `P` gets easier as `η` and `m` shrink, then
the floor holds eventually along the whole sequence. -/
theorem exists_eventually_of_subseq {P : ℕ → ℝ → ℝ → Prop}
    (hmono : ∀ i η η' m m', η' ≤ η → m' ≤ m → P i η m → P i η' m')
    (hsub : ∀ κ : ℕ → ℕ, StrictMono κ → ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ η : ℝ, 0 < η ∧
      ∃ m : ℝ, 0 < m ∧ ∀ᶠ n in atTop, P (κ (κ' n)) η m) :
    ∃ η : ℝ, 0 < η ∧ ∃ m : ℝ, 0 < m ∧ ∀ᶠ i in atTop, P i η m := by
  by_contra hne
  have hfreq : ∀ k : ℕ, ∃ᶠ i in atTop,
      ¬ P i (1 / ((k : ℝ) + 1)) (1 / ((k : ℝ) + 1)) := fun k =>
    Filter.not_eventually.mp fun hk => hne ⟨_, by positivity, _, by positivity, hk⟩
  obtain ⟨κ, hκ, hκP⟩ := Filter.extraction_forall_of_frequently hfreq
  obtain ⟨κ', hκ', η, hη, m, hm, hev⟩ := hsub κ hκ
  have hlim : Tendsto (fun n => 1 / ((κ' n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hκ'.tendsto_atTop
  have h2 := hlim.eventually (gt_mem_nhds (lt_min hη hm))
  obtain ⟨n, hn1, hn2⟩ := (hev.and h2).exists
  exact hκP (κ' n) (hmono _ _ _ _ _ (hn2.le.trans (min_le_left _ _))
    (hn2.le.trans (min_le_right _ _)) hn1)

/-- **`CentredBaseKernelFloorStatement` over the limit-level children.** (α) is proved over
the chart node; (β), over the (BP-local) placeholder, gives the kernel convergence; (γ) the
positivity; (δ) glues by the sub-subsequence principle and the compact floor. -/
theorem centredBaseKernelFloor_of_limitChildren
    (hchart : CentredLimitCentreChartStatement.{u} E)
    (hBP : CentredRepointedKernelPointLimitStatement.{u} E)
    (hβ : CentredBaseKernelLimitConvergenceStatement.{u} E)
    (hγ : CentredLimitBaseKernelPositiveStatement.{u} E) :
    CentredBaseKernelFloorStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim c s hs hs' Lc K hK
  have hα := centredPoleChartSubconverge_of_chart hchart
  refine exists_eventually_of_subseq
    (P := fun i η m => ∀ σ ∈ Icc (-η) η, ∀ x ∈ K,
      m ≤ (h.poleSource (φ i)).kernel (p (φ i)) (z (φ i)).time (Lc.chart i x)
        ((z (φ i)).time + (s + 1 / 2) + σ)) ?_ ?_
  · intro i η η' m m' hη hm hP σ hσ x hx
    exact hm.trans (hP σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ x hx)
  intro κ₀ hκ₀
  obtain ⟨κ₁, hκ₁, c₀, q₀, hq₀, hd, ht, hconv⟩ :=
    hα hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ₀ hκ₀
  obtain ⟨κ₂, hκ₂, η, hη, hηs, u, hu, hid, hcv⟩ :=
    hβ hBP hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim (κ₀ ∘ κ₁) (hκ₀.comp hκ₁)
      c₀ q₀ hq₀ hd ht hconv c s hs hs' Lc K hK
  have hpos : ∀ q ∈ K ×ˢ Icc (-η) η, 0 < u q.1 q.2 := by
    rintro ⟨x, σ⟩ ⟨hx, hσ⟩
    obtain ⟨c', t, ht', hle, y', v, htσ, hv, heq⟩ := hid x hx σ hσ
    rw [heq]
    exact hγ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim (κ₀ ∘ κ₁) (hκ₀.comp hκ₁)
      c₀ q₀ hq₀ hd ht hconv c' t ht' hle (by rw [htσ]; linarith [hσ.2]) v hv y'
  obtain ⟨m, hm, hmu⟩ := exists_floor_of_continuousOn_pos (hK.prod isCompact_Icc) hu hpos
  refine ⟨fun n => κ₁ (κ₂ n), hκ₁.comp hκ₂, η, hη, m, hm, ?_⟩
  filter_upwards [hcv m hm] with n hn σ hσ x hx
  have h1 := hn σ hσ x hx
  have h2 := hmu (x, σ) ⟨hx, hσ⟩
  have h3 := (abs_le.mp h1).1
  simp only [Function.comp_apply] at h1 h2 h3 ⊢
  linarith

end RicciFlow.Bamler.Structure

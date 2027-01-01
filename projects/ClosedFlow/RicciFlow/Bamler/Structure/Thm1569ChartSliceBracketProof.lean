/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569ScalarChartThm931Proof
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.RegularPartSliceEngineSetting

/-! # Theorem 15.69, (Sc-i-c): the bracket defect along the chart slice maps, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph (l.5612–5613); Bamler II
(arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`) Theorem 9.31 (`Thm_smooth_convergence`,
l.5430–5445, (a)); Bamler III `Cor_RRstar_RR` (l.5264, `ℛ ⊆ ℛ*`).

`Thm1569ChartSliceBracketStatement` (`Thm1569ScalarChartThm931Proof.lean:175`, frozen) is closed
here (`thm1569ChartSliceBracket_of_children`) over two named children:

* (c12) `PerelmanBracketChartC2TendstoStatement` (generic): `C²` convergence, in one chart `c'`
  of a manifold `N` on a compact neighbourhood `K` of `c' p`, of the pulled back metric
  coefficients `ψₖ^* gₖ → g` and of `fₖ ∘ ψₖ → f` gives
  `τ(2Δ_{gₖ}fₖ - |∇fₖ|² + R_{gₖ}) + fₖ - n` at `ψₖ p` `→` the same bracket of `(g, f)` at `p`;
* (c3) `Thm1569ChartSlicePotentialC2Statement`: in the setting of (Sc-i-c), on every compact
  `K ⊆ c'.target` whose chart slice points lie in `ℛ*`, the row potentials read along
  `ψₖ = D.map k ∘ c(·, s)` converge in `C²` to `thm1569Potential`, and both potentials are smooth
  (the limit one at chart slice points in `ℛ*`, the row ones eventually).

The glue: `c(p, s) ∈ ℛ ⊆ ℛ*` (`limitRowRegularStar`), eventually `c(p, s) ∈ U_k`
(`D.exhausts`), where `thm1569ChartSliceMap` agrees with `D.map k ∘ c(·, s)` at `p`; a compact
ball `K` around `c' p` inside the chart slice of `U_{k₀}`; `D.slice_metric` (`p = 2`) on `K`;
then (c12) with `τ = -s` and continuity of `|· - W|`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal Topology
universe u uE

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Children -/

variable (E) in
/-- **(c12) `C²` convergence in a chart gives convergence of the Perelman bracket** (generic).
Let `N` be a manifold modelled on `ℝ^d`, `d = dim E`, with a metric `g` and a function `f` smooth
at `p`; let `Mₖ` be manifolds modelled on `E` with metrics `gₖ`, functions `fₖ` smooth at
`ψₖ p`, and maps `ψₖ : N → Mₖ` eventually smooth on an open `U ∋ p`. If, for a chart `c'` of `N`
at `p` and a compact neighbourhood `K ⊆ c'.target` of `c' p`,
`gₖ(dψₖ v, dψₖ w) → g(v, w)` (coordinates `(z, v, w)`, `|v|, |w| ≤ 1`) and `fₖ ∘ ψₖ → f` in `C²`
on `K`, then `τ(2Δ_{gₖ}fₖ - |∇fₖ|²_{gₖ} + R_{gₖ}) + fₖ - n` at `ψₖ p` converges to
`τ(2Δ_g f - |∇f|²_g + R_g) + f - n` at `p`.

*Why true.* `C⁰` convergence of the coefficients to the positive definite `g` on `K` makes
`ψₖ^* gₖ` positive definite near `p`, so `dψₖ` is injective there and (equal dimensions) `ψₖ` is a
local diffeomorphism near `p`, an isometry `(·, ψₖ^* gₖ) → (Mₖ, gₖ)`. Hence the bracket of
`(gₖ, fₖ)` at `ψₖ p` is the bracket of `(ψₖ^* gₖ, fₖ ∘ ψₖ)` at `p` (naturality of `Δ`, `|∇·|²`
and `R`, cf. the proved `metricScalarAt_eq_scalarJet`), which in the chart `c'` is a fixed
rational expression (`g^{ij}`, `Γ`, `∂Γ`) in the `2`-jets at `c' p` of the coefficient functions
and of `fₖ ∘ ψₖ ∘ c'⁻¹`, continuous where the coefficient matrix is invertible. The `2`-jets of the
entries `z ↦ gₖ(dψₖ eᵢ, dψₖ eⱼ)` are iterated derivatives of the coordinate functions at
`(c' p, eᵢ, eⱼ) ∈ K × B × B` in directions `(h, 0, 0)`, so they converge
(cf. `rowChartScalarConvergenceRows`, `hentry`).
*Model:* `Mₖ = N = ℝ^d`, `ψₖ = id + εₖ A` with `εₖ → 0`: both sides are polynomial in the jets.
*Size:* 250–350 lines; next split: (c1) naturality of `perelmanDifferentialBracket` under a local
diffeomorphism `V ⊇ U → M` with injective differential, as an explicit jet formula
`bracketJet τ (jet² B y₀) (jet² (f ∘ ψ) y₀)` (80–120, after `metricScalarAt_eq_scalarJet`);
(c2) continuity of `bracketJet` on invertible jets and jet convergence from `MapCPConvergenceOn`
on `K × B × B` (80–120). -/
def PerelmanBracketChartC2TendstoStatement : Prop :=
  ∀ {d : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace E (M k)]
    [∀ k, IsManifold 𝓘(ℝ, E) ∞ (M k)] [∀ k, T2Space (M k)]
    (g : SmoothRiemannianMetric (𝓡 d) N) (f : N → ℝ)
    (gk : ∀ k, SmoothRiemannianMetric 𝓘(ℝ, E) (M k)) (fk : ∀ k, M k → ℝ)
    (ψ : ∀ k, N → M k) (τ : ℝ) (c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    (K : Set (EuclideanSpace ℝ (Fin d))) (U : Set N) (p : N),
    d = Module.finrank ℝ E →
    c' ∈ atlas (EuclideanSpace ℝ (Fin d)) N → p ∈ c'.source →
    IsCompact K → K ⊆ c'.target → K ∈ 𝓝 (c' p) →
    IsOpen U → p ∈ U → (∀ᶠ k in atTop, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (ψ k) U) →
    ContMDiffAt (𝓡 d) 𝓘(ℝ, ℝ) ∞ f p →
    (∀ᶠ k in atTop, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fk k) (ψ k p)) →
    MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) 2
      (fun k => rowSliceMetricCoord (gk k) (ψ k) c') (sliceMetricCoord g c') →
    MapCPConvergenceOn K 2 (fun k z => fk k (ψ k (c'.symm z))) (fun z => f (c'.symm z)) →
    Tendsto (fun k => perelmanDifferentialBracket (gk k) τ (fk k) (ψ k p)) atTop
      (𝓝 (perelmanDifferentialBracket g τ f p))

variable (E) in
/-- **(c3) `C²` convergence of the potentials along the chart slice maps.** For glued maps `D` of
Theorem 9.31 on a window `(a, 0)`, `x₀` at time `0`, a regular chart `c` with a relatively open
chart time `s ∈ (a, 0)`, a chart `c'` of `c.Carrier` and a compact `K ⊆ c'.target` whose chart
slice points `c(c'⁻¹ z, s)` lie in `ℛ*`:
(a) `f = thm1569Potential(x₀; c(·, s))` is smooth at every chart point `q` with `c(q, s) ∈ ℛ*`;
(b) eventually the row potential `fₖ = kernelPotential` at `T_k + s` is smooth;
(c) `fₖ(ψₖ(c'⁻¹ z)) → f(c'⁻¹ z)` in `C²` on `K`, `ψₖ = D.map k ∘ c(·, s)`.

*Source:* Bamler II Theorem 9.31 (a) (`v_k ∘ ψₖ → v^∞` in `C^∞_loc(ℛ*)`), Theorem 9.12(f)
(`dν_{x₀;s} = K(x₀; ·) dg_s`), heat kernel positivity.

*Why true.* (b) `kernelPotential_contMDiff` once `T_k + s` is in the row's kernel window
(`k ≥ M`, `shiftStart < a < s`). (a), (c): `v^∞ = K(x₀; ·)` on chart slices in `ℛ*` (the
identification (w1) of (i-w): `D.density_eq` and Theorem 9.12(f) give two continuous densities of
`ν^∞_s` w.r.t. `dg_s`); `v^∞ ≥ c_K > 0` on compacta of `ℛ*` (`D.density_lower`); `K(x₀; ·)` is
smooth on the slice (`thm1569ChartKernel_contMDiff`), so `f = -log K(x₀; ·) - (n/2) log(-4πs)`
is smooth there. `D.density_joint` on the compact `{s} × K ⊆ lrstChartRegion₀` (`s` interior to
`c.times` in `(a, 0)`) restricted to the slice `σ = s` (`mapCPConvergenceOn_affine_slice`) gives
`v_k ∘ ψₖ ∘ c'⁻¹ → v^∞ ∘ c(c'⁻¹ ·, s)` in `C²` on `K`, with values in `[c_K/2, ∞)` eventually,
and `-log` is smooth there; the constant `(n/2) log(4π(-s))` is the same on both sides.
*Model:* Gaussian limit, Euclidean charts: `fₖ ∘ ψₖ = f = |x|²/(4τ)`.
*Size:* 120–180 lines; next split: (c3a) smoothness (a), (b) (40–60); (c3b) slice restriction of
`density_joint` (40–60); (c3c) `-log` of `C²`-convergent functions bounded below (40–60). -/
def Thm1569ChartSlicePotentialC2Statement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat),
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s ∈ Ioo a 0 →
      ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier, ∀ K ⊆ c'.target, IsCompact K →
      (∀ z ∈ K, c.toSpaceTime (c'.symm z, ⟨s, hs.1⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat) →
        (∀ q : c.Carrier,
          c.toSpaceTime (q, ⟨s, hs.1⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat →
          ContMDiffAt (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞
            (fun y => thm1569Potential R.flow (Module.finrank ℝ E) x₀
              (c.toSpaceTime (y, ⟨s, hs.1⟩))) q) ∧
        (∀ᶠ k in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
          (kernelPotential (Z (φ k)).S.base.metric (Z (φ k)).K ((Z (φ k)).T + s) (Z (φ k)).T
            (Z (φ k)).p)) ∧
        MapCPConvergenceOn K 2
          (fun k z => kernelPotential (Z (φ k)).S.base.metric (Z (φ k)).K ((Z (φ k)).T + s)
            (Z (φ k)).T (Z (φ k)).p (D.map k (c.toSpaceTime (c'.symm z, ⟨s, hs.1⟩))))
          (fun z => thm1569Potential R.flow (Module.finrank ℝ E) x₀
            (c.toSpaceTime (c'.symm z, ⟨s, hs.1⟩)))

/-! ## The glue -/

/-- **(Sc-i-c) `Thm1569ChartSliceBracketStatement`** over (c12) and (c3). -/
theorem thm1569ChartSliceBracket_of_children
    (hJ : PerelmanBracketChartC2TendstoStatement.{u} E)
    (hP : Thm1569ChartSlicePotentialC2Statement.{u} E) :
    Thm1569ChartSliceBracketStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat D x₀ hx₀ W c s hs hsa p
  -- `c(p, s) ∈ ℛ ⊆ ℛ*`
  have hreg : c.toSpaceTime (p, ⟨s, hs.1⟩) ∈ R.flow.regularPart :=
    ⟨c, hs.2, ⟨(p, ⟨s, hs.1⟩), rfl⟩⟩
  have hstar : c.toSpaceTime (p, ⟨s, hs.1⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat :=
    ⟨hsa, limitRowRegularStar E Y Z hlim φ R C hZ a M hS hI hIn hcompat
      (limitRowWindowPoint_mem_regularPart Z φ R hZ.2.1 M a (c.times_subset hs.1) hsa
        (c.slice ⟨s, hs.1⟩ p) hreg)⟩
  have hev : ∀ᶠ k in atTop, c.toSpaceTime (p, ⟨s, hs.1⟩) ∈ D.domain k :=
    (D.exhausts _ isCompact_singleton (singleton_subset_iff.2 hstar)).mono
      fun k hk => hk (mem_singleton _)
  obtain ⟨k₀, hk₀⟩ := hev.exists
  have hdim : c.dim = Module.finrank ℝ E := D.dim_eq c (p, ⟨s, hs.1⟩) hstar
  -- the chart ball `K`
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) p with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ p
  have hp : p ∈ c'.source := mem_chart_source _ p
  set O := thm1569ChartSliceDomain D c hs.1 k₀ with hOdef
  have hO : IsOpen O := isOpen_thm1569ChartSliceDomain D c hs.1 k₀
  have hpO : p ∈ O := hk₀
  have hT : IsOpen (c'.target ∩ c'.symm ⁻¹' O) := c'.isOpen_inter_preimage_symm hO
  have hpT : c' p ∈ c'.target ∩ c'.symm ⁻¹' O :=
    ⟨c'.map_source hp, by simpa [c'.left_inv hp] using hpO⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hT (c' p) hpT
  set K := Metric.closedBall (c' p) (r / 2) with hKdef
  have hKT : K ⊆ c'.target ∩ c'.symm ⁻¹' O :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hKt : K ⊆ c'.target := fun z hz => (hKT hz).1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKn : K ∈ 𝓝 (c' p) := Metric.closedBall_mem_nhds _ (by linarith)
  have hKstar : ∀ z ∈ K,
      c.toSpaceTime (c'.symm z, ⟨s, hs.1⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat :=
    fun z hz => D.domain_subset k₀ (hKT hz).2
  obtain ⟨hf, hfk, hconv⟩ :=
    hP Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat D x₀ hx₀ c s hs hsa c' hc' K hKt hK hKstar
  have hmet := D.slice_metric c s hs.1 c' hc' K hKt hK hKstar 2
  have hsm : ∀ᶠ k in atTop, ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞
      (fun y => D.map k (c.toSpaceTime (y, ⟨s, hs.1⟩))) O := by
    filter_upwards [eventually_ge_atTop k₀] with k hk
    exact (D.slice_smooth c k s hs.1).mono fun y hy => D.domain_mono hk hy
  have key := hJ (M := fun k => (Z (φ k)).M) (c.metric s)
    (fun y => thm1569Potential R.flow (Module.finrank ℝ E) x₀ (c.toSpaceTime (y, ⟨s, hs.1⟩)))
    (fun k => (Z (φ k)).S.base.metric ((Z (φ k)).T + s))
    (fun k => kernelPotential (Z (φ k)).S.base.metric (Z (φ k)).K ((Z (φ k)).T + s)
      (Z (φ k)).T (Z (φ k)).p)
    (fun k y => D.map k (c.toSpaceTime (y, ⟨s, hs.1⟩))) (-s) c' K O p hdim hc' hp hK hKt hKn
    hO hpO hsm (hf p hstar) (hfk.mono fun k hk => hk.contMDiffAt) hmet hconv
  have habs : Continuous fun x : ℝ => |x - W| := continuous_abs.comp (continuous_id.sub
    continuous_const)
  have h2 := (habs.tendsto _).comp key
  unfold thm1569ChartScalarDefect
  rw [hx₀, zero_sub]
  refine h2.congr' ?_
  filter_upwards [hev] with k hk
  have hmap : thm1569ChartSliceMap D c hs.1 k p = D.map k (c.toSpaceTime (p, ⟨s, hs.1⟩)) := by
    unfold thm1569ChartSliceMap Set.piecewise
    exact ite_eq_left hk
  simp only [Function.comp_apply, thm1569RowBracketDefect, sub_neg_eq_add, hmap]

end RicciFlow.Bamler.Structure

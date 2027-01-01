/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitConjugateIdentify
import RicciFlow.Bamler.MetricFlow.ParabolicStagePredicate

/-!
# Conjugate heat flows on the parabolic stage (Claim 9.24.1(c), stage level)

Bamler, *Compactness theory of the space of super Ricci flows*, Theorem 9.24, Claim 9.24.1(c)
(TeX l.6244–6252; its proof, l.6259–6260: `ṽ_i ∘ ψ′_i → ṽ ∘ χ` on the identified region, and by
local derivative estimates a subsequence of `ṽ_i ∘ ψ′_i` converges smoothly on `P′_{<t*}`). Lane
B4c (kernel path), steps B4c.1 and B4c.2s of scout S-924C's plan (refining S-924B §2 "B4",
step 4), on the stage of lane B1R and the predicate of lane B1P.

## Main definitions

- `ParabolicStage.IsConjugateSolutionOn St a' b' w`: `w ≥ 0` is a smooth solution of the conjugate
  heat equation of the stage's limit flow on `(a', b') × domain` (the shape of B1.4's
  conclusion).
- `ParabolicStage.IdentifiesWith C J St b' w f`: the `χ`-free form of `ṽ′ = ṽ ∘ χ` (S-924C): at a
  stage point `(σ, y)`, `a < σ < b'`, whose images `ψ′_k(y, σ)` along the stage's `sub` converge
  within the correspondence to a point `z` of `R*` of the stage's own sequence, `w (σ, y) = f z`.
  The within-convergence is a hypothesis; B8 supplies it from Claim 9.24.1(b), on the stage
  `St.reindex (ns ∘ κ)` of Air's (b).

## Main results

- `ParabolicStage.sigmaCompactSpace_domain`: the stage domain is σ-compact (an instance).
- `ParabolicStage.exists_conjugate_limit_of_isOfLocalFlowLimit` (B4c.1): for a stage built from a
  local flow limit and conjugate heat flows `μ^n` before `T n` with nonnegative chart densities,
  if eventually `t_{sub k} + b' ≤ T (sub k)`, then along a further subsequence the read-outs
  converge in `C^∞_loc` on `(a, b') × domain` to a smooth `w ≥ 0` solving the conjugate heat
  equation of the limit flow.
- `ParabolicStage.eq_of_cInfLocConvergesOn_of_pointConvergesWithin` (B4c.2s): such a limit
  identifies with the limit density `v^∞` in the sense of `IdentifiesWith`.

## Proofs

B4c.1 is the proof of `ParabolicStage.exists_density_limit_of_eq_ofLocalFlowLimit` (the density
engine `LocalFlowLimit.exists_density_smooth_limit_of_subset_of_total_mass` on the sub-window
`(a, b') ⊆ (a, b)`; dimension `0` separately) with the chart-level inputs of
`ParabolicLimitConjugateChart` in place of those of the canonical density; the eventual window
condition is reduced to all indices by B1P's `ParabolicStage.reindex` along a shift. B4c.2s reads
the convergence pointwise at `(σ, y)`, where `St.times_mem` makes the read-out `v (ψ′_k(y, σ))`,
and applies B4c.2 (`density_tendsto_of_pointConvergesWithin`) to the family reindexed along `sub`
and then `φ` (`Setting.comp_strictMono`, `smoothSet_subset_comp_strictMono`).

## The lead's change to S-924C's probe

`IdentifiesWith` quantifies over `R*` of the stage's own sequence `C.reindex (Option.map St.sub)`
instead of `R*` of `C` (S-924C §3 item 13; it keeps B8 independent of B7). Otherwise the
statements are the probe's.

## Labels

`IsConjugateSolutionOn` and `IdentifiesWith` are **D** (statement shapes, abbreviations of
S-924C's probe text, not hypotheses). The instance, B4c.1 and B4c.2s are **P** from their
hypotheses. No C, no K. V-9 (the project notes, Claims 2 and 4(f)):
the windows end before the terminal times of the conjugate flows.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Measure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter MetricFlow.Correspondence

attribute [local instance] borelOf

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- **The stage domain is σ-compact** (Theorem 9.24, TeX l.6238–6242, the stage `P′` on which
Claim 9.24.1(c)'s `ṽ′` lives; S-924C finding 1 on S-924B's B4 plan): an open subset of a σ-compact
manifold, hence second countable and locally compact. `riemannianVolumeMeasure` on the domain
needs it. V-9 (Claim 2): the stage lies below `t_max` by construction; not used here. -/
instance ParabolicStage.sigmaCompactSpace_domain
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) : SigmaCompactSpace St.domain := by
  have : SecondCountableTopology St.Q :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin St.dim)) St.Q
  have : LocallyCompactSpace St.domain := Manifold.locallyCompact_of_finiteDimensional (𝓡 St.dim)
  infer_instance

/-- **`w ≥ 0` solves the conjugate heat equation of the stage's limit flow on `(a', b')`**
(Theorem 9.24, Claim 9.24.1(c), TeX l.6252, `ṽ′ ∈ C^∞(P′_{<t*})`, and l.6242, `□* v′ = 0`; S-924C's
probe abbreviation on S-924B's B4 plan): `w` is smooth on `(a', b') × domain`, nonnegative there,
and `∂_σ w = -(Δ w - R w)` for the limit metrics `g′_σ`. The shape of B1.4's conclusion. A
statement shape, not a hypothesis. Definition (D). V-9 (Claims 2, 4(f)): used on windows `(a, b')`
ending before the terminal times of the flows. -/
def ParabolicStage.IsConjugateSolutionOn (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    (a' b' : ℝ) (w : ℝ × St.domain → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 St.dim)) 𝓘(ℝ, ℝ) ∞ w (Ioo a' b' ×ˢ univ) ∧
    (∀ z ∈ Ioo a' b' ×ˢ (univ : Set St.domain), 0 ≤ w z) ∧
    ∀ σ ∈ Ioo a' b', ∀ x : St.domain, HasDerivAt (fun σ' => w (σ', x))
      (-(DifferentialGeometry.Geometry.Operator.laplacian
          (DifferentialGeometry.Geometry.Connection.LeviCivita (St.limit σ)) (St.limit σ)
          (fun z => w (σ, z)) x -
        DifferentialGeometry.Geometry.Curvature.metricScalarAt (St.limit σ) x * w (σ, x))) σ

variable (C J) in
/-- **The `χ`-free form of `ṽ′ = ṽ ∘ χ`** (Theorem 9.24, Claim 9.24.1(c), TeX l.6252, with
Claim 9.24.1(b), l.6251; S-924C's probe abbreviation on S-924B's B4 plan, with the lead's change):
at every stage point `(σ, y)`, `a < σ < b'`, and every point `z` of `R*` of the stage's own
sequence (`C.reindex (Option.map St.sub)`), if the images `ψ′_k(y, σ)` (the points `ys k`, along
the stage's `sub`) converge within the correspondence to `z`, then `w (σ, y) = f z`. The
within-convergence is a hypothesis (B8 supplies it at `z = χ(σ, y)` from Claim 9.24.1(b), on the
stage `St.reindex (ns ∘ κ)` of Air's (b)). A
statement shape, not a hypothesis. Definition (D). V-9 (Claims 4(e), 4(f)): `f` is read on `R*`
only, and the windows `(a, b')` end before the terminal times. -/
def ParabolicStage.IdentifiesWith (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    (b' : ℝ) (w : ℝ × St.domain → ℝ) (f : (P none).flow.SpaceTime → ℝ) : Prop :=
  ∀ σ ∈ Ioo a b', ∀ y : St.domain,
    ∀ z ∈ smoothSet (P := fun o => P (o.map St.sub)) (C.reindex (Option.map St.sub)) J
      (fun o => hI (o.map St.sub)) (fun o => hIn (o.map St.sub))
      (fun o => hcompat (o.map St.sub)),
    ∀ ys : ∀ k, (P (some (St.sub k))).flow.SpaceTime,
    (∀ k (h : ((xs (St.sub k)).time : ℝ) + σ ∈ (St.chart k).times),
      ys k = (St.chart k).toSpaceTime (St.toCarrier k y, ⟨_, h⟩)) →
    (C.reindex (Option.map St.sub)).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map St.sub)) z ys o).time)
      (fun o => (extend (P := fun o => P (o.map St.sub)) z ys o).point) J →
    w (σ, y) = f z

/-- A read-out of a nonnegative function through a regular chart is nonnegative (Theorem 9.24,
Claim 9.24.1(c), TeX l.6259; S-924C step B4c.1 on S-924B's B4 plan). V-9: no correction bears on
this step. -/
private theorem pullFun_nonneg_of_nonneg {I' : Set ℝ} {F : MetricFlow.{u} I'} {M : Type*}
    (φ : F.RegularChart) (ι : M → φ.Carrier) {f : F.SpaceTime → ℝ} (hf : ∀ z, 0 ≤ f z)
    (z : ℝ × M) : 0 ≤ pullFun φ ι f z := by
  unfold pullFun
  split_ifs
  exacts [hf _, le_rfl]

/-- **B4c.1 when the window condition holds for every index** (Theorem 9.24, Claim 9.24.1(c),
TeX l.6259–6260, the local derivative estimates; S-924C step B4c.1 on S-924B's B4 plan): the proof
of `ParabolicStage.exists_density_limit_of_eq_ofLocalFlowLimit` on the sub-window `(a, b')`, with
B4c.0c in place of `pullFun_nonterminalDensity_spec` and the dimension-`0` analogues. V-9
(Claims 2, 4(f)): every shifted window ends no later than the terminal time. -/
private theorem exists_conjugate_limit_of_forall
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (hSt : St.IsOfLocalFlowLimit)
    {b' : ℝ} (hab : a < b') (hb' : b' ≤ b) (T : Option ℕ → ℝ)
    (hT : ∀ k, ((xs (St.sub k)).time : ℝ) + b' ≤ T (some (St.sub k)))
    (μ : ∀ o, ((P o).flow.restrict
      (inter_subset_left : (P o).times ∩ Iio (T o) ⊆ (P o).times)).ConjugateHeatFlow)
    (v : ∀ o, (P o).flow.SpaceTime → ℝ) (hv0 : ∀ o z, 0 ≤ v o z)
    (hv : ∀ o, IsChartDensityBefore (P o).flow (T o) (μ o) (v o)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℝ × St.domain → ℝ, St.IsConjugateSolutionOn a b' w ∧
      CInfLocConvergesOn (n := St.dim) (Ioo a b' ×ˢ univ)
        (fun k z => pullFun (St.chart (φ k)) (St.toCarrier (φ k)) (v (some (St.sub (φ k))))
          (((xs (St.sub (φ k))).time : ℝ) + z.1, z.2)) w := by
  obtain ⟨_, _, _, Tm', Tp', a₂, b₂, R, m, σ, hσ, hreg, hU, hm, hp, hwin, hTm', hTp', ha₂, hb₂,
    hab₂, g, hg, y, hy, L, hcap, hball, rfl⟩ := hSt
  have hwin' : ∀ i, ∀ s ∈ Ioo (((xs (σ i)).time : ℝ) + a) ((xs (σ i)).time + b'),
      s ∈ (RegularChart.openFlowBox (hI (some (σ i))) (hIn (some (σ i))) (hcompat (some (σ i)))
        m ⟨xs (σ i), hreg i⟩ (hU i) hm hp).openTimes := fun i s hs => by
    have h1 : s ∈ Ioo (((xs (σ i)).time : ℝ) - Tm') ((xs (σ i)).time + Tp') :=
      ⟨by linarith only [hs.1, hTm', ha₂], by linarith only [hs.2, hTp', hb₂, hb']⟩
    exact RegularChart.mem_openTimes_openFlowBox _ _ _ m _ (hU i) hm hp
      (RegularChart.mem_times_openFlowBox _ _ _ m _ (hU i) hm hp h1 (hwin i h1))
  have hmid : (a + b') / 2 ∈ Ioo a b' := ⟨by linarith only [hab], by linarith only [hab]⟩
  by_cases hm0 : m = 0
  · -- dimension `0`: the domain is a point and the read-outs are constants
    subst hm0
    have hE : Subsingleton (EuclideanSpace ℝ (Fin 0)) := subsingleton_euclideanSpace_of_eq_zero rfl
    have hsub : Subsingleton L.domain := ⟨fun q q' => L.injective_domainMap 0 (congrArg
      Subtype.val (@Subsingleton.elim _ (subsingleton_connectedComponentOpen_of_subsingleton
        (I := 𝓡 0) (y (L.sub 0))) (L.chart 0 q) (L.chart 0 q')))⟩
    have : LocallyCompactSpace L.domain := Manifold.locallyCompact_of_finiteDimensional (𝓡 0)
    have := borelSpace_borelOf L.domain
    have q₀ : L.domain := ⟨L.center, L.center_mem⟩
    have hW : ∃ W : ℕ → ℝ, ∀ k, W k = pullFun (RegularChart.openFlowBox
        (hI (some (σ (L.sub k)))) (hIn (some (σ (L.sub k)))) (hcompat (some (σ (L.sub k)))) 0
        ⟨xs (σ (L.sub k)), hreg (L.sub k)⟩ (hU (L.sub k)) hm hp) id
        (v (some (σ (L.sub k)))) (((xs (σ (L.sub k))).time : ℝ) + (a + b') / 2,
          L.domainMap k q₀) := ⟨_, fun _ => rfl⟩
    obtain ⟨W, hW⟩ := hW
    have hpos : riemannianVolumeMeasure (𝓡 0) L.domain (L.limit 0) {q₀} ≠ 0 := by
      have := riemannianVolumeMeasure_isOpenPosMeasure (L.limit 0)
      exact fun h => isOpen_univ.measure_ne_zero _ ⟨q₀, mem_univ _⟩
        (nonpos_iff_eq_zero.1 ((measure_mono fun q _ => hsub.elim q q₀).trans h.le))
    have hWmem : ∀ k, W k ∈
        Icc 0 (riemannianVolumeMeasure (𝓡 0) L.domain (L.limit 0) {q₀})⁻¹.toReal := fun k =>
      Set.mem_of_eq_of_mem (hW k) ⟨pullFun_nonneg_of_nonneg _ _ (hv0 _) _,
        (ENNReal.ofReal_le_iff_le_toReal (ENNReal.inv_ne_top.2 hpos)).1
          (ENNReal.le_inv_iff_mul_le.2
            (ParabolicStage.ofReal_pullFun_mul_volume_le_one_of_isChartDensityBefore
              (hI (some (σ (L.sub k)))) (μ (some (σ (L.sub k)))) (v (some (σ (L.sub k))))
              (hv0 _) (hv _) _ (by rfl) (hwin' (L.sub k)) (hT k) hmid (L.limit 0)
              (L.isLocalDiffeomorph_domainMap k) (L.injective_domainMap k) q₀))⟩
    obtain ⟨v₀, hv₀, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hWmem
    have hpde : ∀ σ' (x : L.domain), HasDerivAt (fun _ : ℝ => v₀)
        (-(laplacian (LeviCivita (L.limit σ')) (L.limit σ') (fun _ => v₀) x -
          metricScalarAt (L.limit σ') x * v₀)) σ' := fun σ' x => by
      simpa only [laplacian_const, metricScalarAt_eq_zero_of_finrank_eq_zero _
        finrank_euclideanSpace_fin, zero_mul, sub_zero, neg_zero] using hasDerivAt_const σ' v₀
    refine ⟨φ, hφ, fun _ => v₀, ⟨contMDiffOn_const, fun _ _ => hv₀.1, fun σ' _ x => hpde σ' x⟩,
      ParabolicStage.cInfLocConvergesOn_of_eqOn_const (isOpen_Ioo.prod isOpen_univ)
        (fun k z hz => ?_) hlim⟩
    obtain ⟨σ', q⟩ := z
    have hq : q = q₀ := hsub.elim q q₀
    subst hq
    exact (ParabolicStage.pullFun_eq_of_isChartDensityBefore_of_dim_eq_zero
      (hI (some (σ (L.sub (φ k))))) (μ (some (σ (L.sub (φ k))))) (v (some (σ (L.sub (φ k)))))
      (hv0 _) (hv _) _ (by rfl) (hwin' (L.sub (φ k))) (hT (φ k)) hz.1 hmid _).trans
      (hW (φ k)).symm
  · -- dimension `m > 0`: the density engine on the local flow limit
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
      ⟨by rw [finrank_euclideanSpace_fin]; exact hm0⟩
    have : ∀ i, SigmaCompactSpace (SliceManifold.sliceBallOpens (hI (some (σ i)))
        (hIn (some (σ i))) (hcompat (some (σ i))) m ⟨xs (σ i), hreg i⟩ D) := fun i =>
      SliceManifold.sigmaCompactSpace_opens (hI _) (hIn _) _
    have hsol : ∀ i, IsSolutionOn (toSolutionOn (g i)
        (RealTimeInterval.closed a₂ b₂ (by linarith only [ha₂, hab, hb₂, hb']))) := fun i => by
      have h1 := ((RegularChart.openFlowBox (hI (some (σ i))) (hIn (some (σ i)))
        (hcompat (some (σ i))) m ⟨xs (σ i), hreg i⟩ (hU i) hm hp).isRicciFlowOn.comp_const_add
          ((xs (σ i)).time : ℝ)).isSolutionOn_closed (c := a₂) (d := b₂)
          (by linarith only [ha₂, hab, hb₂, hb']) fun s hs => by
        have h2 : ((xs (σ i)).time : ℝ) + s ∈
            Ioo (((xs (σ i)).time : ℝ) - Tm') ((xs (σ i)).time + Tp') :=
          ⟨by linarith only [hs.1, hTm'], by linarith only [hs.2, hTp']⟩
        exact RegularChart.mem_times_openFlowBox _ _ _ m _ (hU i) hm hp h2 (hwin i h2)
      rewrite [funext (hg i)]
      exact h1
    have hspec := fun k => ParabolicStage.pullFun_spec_of_isChartDensityBefore
      (hI (some (σ (L.sub k)))) (μ (some (σ (L.sub k)))) (v (some (σ (L.sub k)))) (hv0 _)
      (hv _) _ (hwin' (L.sub k)) (hT k)
      (g (L.sub k)) (hg (L.sub k))
    have hlim := L.exists_density_smooth_limit_of_subset_of_total_mass (fun k => hsol (L.sub k))
      (fun s hs => (⟨by linarith only [hs.1], hs.2⟩ : s ∈ Icc a₂ b₂))
      (fun s hs => (⟨by linarith only [hs.1], hs.2⟩ : s ∈ Ioo a₂ b₂))
      (by linarith only [ha₂]) hab (hb'.trans hb₂.le)
      (fun i s z => pullFun (RegularChart.openFlowBox (hI (some (σ i)))
        (hIn (some (σ i))) (hcompat (some (σ i))) m ⟨xs (σ i), hreg i⟩ (hU i) hm hp) id
        (v (some (σ i))) (((xs (σ i)).time : ℝ) + s, z)) zero_le_one (fun k => (hspec k).1)
      (fun k => (hspec k).2.1) (fun _ _ _ _ => pullFun_nonneg_of_nonneg _ _ (hv0 _) _)
      (fun k => (hspec k).2.2)
    obtain ⟨φ, v₀, hφ, hvs, hvl, -, hvch, hvpde, hvpos⟩ := hlim
    rewrite [finrank_euclideanSpace_fin] at hvch
    refine ⟨φ, hφ, fun z => v₀ (z.1, z.2.val),
      ⟨hvs.comp (contMDiff_id.prodMap contMDiff_subtype_val).contMDiffOn fun z hz =>
        ⟨hz.1, z.2.2⟩, fun z hz => hvpos _ ⟨hz.1, z.2.2⟩, fun σ' hσ' x => hvpde σ' hσ' x⟩, ?_⟩
    exact CInfLocConvergesOn.comp_val (n := m) L.domain ⟨hvl, hvch⟩ (isOpen_Ioo.prod isOpen_univ)
      (fun z hz => ⟨hz.1, z.2.2⟩) (fun _ _ => rfl) fun _ _ => rfl

/-- **B4c.1: the conjugate limit on the stage** (Theorem 9.24, Claim 9.24.1(c), TeX l.6259–6260,
"by local derivative estimates, subsequential convergence of `ṽ_i ∘ ψ′_i`"; S-924C step B4c.1,
R-B1R advisory A4's wrapper, on S-924B's B4 plan). For a stage built from a local flow limit and
conjugate heat flows `μ^n` before `T n` with nonnegative chart densities `v^n`, if eventually the
shifted window `t_{sub k} + (a, b')` ends no later than `T (sub k)`, then along a further
subsequence the read-outs `v^{sub (φ k)} ∘ ψ′_{φ k}` converge in `C^∞_loc` on `(a, b') × domain`
to a smooth `w ≥ 0` solving the conjugate heat equation of the limit flow. The eventual window
condition is reduced to every index by the shifted stage `St.reindex (· + N)` (B1P). V-9
(Claims 2, 4(f)): the windows end before the terminal times `T`. -/
theorem ParabolicStage.exists_conjugate_limit_of_isOfLocalFlowLimit
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (hSt : St.IsOfLocalFlowLimit)
    {b' : ℝ} (hb' : b' ≤ b) (T : Option ℕ → ℝ)
    (hT : ∀ᶠ k in atTop, ((xs (St.sub k)).time : ℝ) + b' ≤ T (some (St.sub k)))
    (μ : ∀ o, ((P o).flow.restrict
      (inter_subset_left : (P o).times ∩ Iio (T o) ⊆ (P o).times)).ConjugateHeatFlow)
    (v : ∀ o, (P o).flow.SpaceTime → ℝ) (hv0 : ∀ o z, 0 ≤ v o z)
    (hv : ∀ o, IsChartDensityBefore (P o).flow (T o) (μ o) (v o)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℝ × St.domain → ℝ, St.IsConjugateSolutionOn a b' w ∧
      CInfLocConvergesOn (n := St.dim) (Ioo a b' ×ˢ univ)
        (fun k z => pullFun (St.chart (φ k)) (St.toCarrier (φ k)) (v (some (St.sub (φ k))))
          (((xs (St.sub (φ k))).time : ℝ) + z.1, z.2)) w := by
  by_cases hab : a < b'
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hT
    have hsh : StrictMono (· + N : ℕ → ℕ) := fun _ _ h => Nat.add_lt_add_right h N
    obtain ⟨φ, hφ, w, hw, hconv⟩ := exists_conjugate_limit_of_forall (St.reindex _ hsh)
      (hSt.reindex hsh) hab hb' T (fun k => hN (k + N) (Nat.le_add_left N k)) μ v hv0 hv
    exact ⟨fun k => φ k + N, fun _ _ h => Nat.add_lt_add_right (hφ h) N, w, hw, hconv⟩
  · have hE : ∀ s, s ∉ Ioo a b' := fun s hs => hab (hs.1.trans hs.2)
    exact ⟨id, strictMono_id, fun _ => 0,
      ⟨contMDiffOn_const, fun _ _ => le_rfl, fun s hs => absurd hs (hE s)⟩,
      ParabolicStage.cInfLocConvergesOn_of_eqOn_const (isOpen_Ioo.prod isOpen_univ)
        (c := fun _ => 0) (fun _ z hz => absurd hz.1 (hE z.1)) tendsto_const_nhds⟩

/-- **B4c.2s: identification on the stage** (Theorem 9.24, Claim 9.24.1(c), TeX l.6259–6260, "by
Theorem 9.21(f) and Assertion (b), `ṽ_i ∘ ψ′_i → ṽ ∘ χ`"; S-924C step B4c.2s on S-924B's B4 plan,
with the lead's `IdentifiesWith`). A `C^∞_loc` limit `w` along `φ` of the read-outs of conjugate
heat flows converging within `C` (before `T o`, `T n → T∞`, nonnegative chart densities) takes
the value `v^∞(z)` at every stage point `(σ, y)`, `a < σ < b'`, whose images converge within the
correspondence (along `sub`) to a point `z` of `R*` of the stage's sequence, given base times
`t_n → t(x∞)`, `t(x∞) + b' ≤ T∞` and a time of `I^∞` at or after `t(x∞) + b'`. The point `z`
lies at `t(x∞) + σ`, so B4c.2 applies to the family reindexed along `sub` and `φ`. V-9 (Claims 2,
4(f)): `z` lies before `T∞` and before a later time of `I^∞`. -/
theorem ParabolicStage.eq_of_cInfLocConvergesOn_of_pointConvergesWithin {H : ℝ≥0}
    (hS : Setting P C J H) (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    {b' : ℝ} (hb' : b' ≤ b) (T : Option ℕ → ℝ)
    (hT : Tendsto (fun n => T (some n)) atTop (𝓝 (T none)))
    (μ : ∀ o, ((P o).flow.restrict
      (inter_subset_left : (P o).times ∩ Iio (T o) ⊆ (P o).times)).ConjugateHeatFlow)
    (v : ∀ o, (P o).flow.SpaceTime → ℝ) (hv0 : ∀ o z, 0 ≤ v o z)
    (hμ : C.ConjugateFlowConvergesWithinOnCompacts (fun o => (P o).times ∩ Iio (T o))
      (fun _ => inter_subset_left) μ J)
    (hv : ∀ o, IsChartDensityBefore (P o).flow (T o) (μ o) (v o))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {w : ℝ × St.domain → ℝ}
    (hw : CInfLocConvergesOn (n := St.dim) (Ioo a b' ×ˢ univ)
      (fun k z => pullFun (St.chart (φ k)) (St.toCarrier (φ k)) (v (some (St.sub (φ k))))
        (((xs (St.sub (φ k))).time : ℝ) + z.1, z.2)) w)
    (xInf : (P none).flow.SpaceTime)
    (hbase : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)))
    (hTb : (xInf.time : ℝ) + b' ≤ T none) (hguard : ∃ s ∈ I none, (xInf.time : ℝ) + b' ≤ s) :
    St.IdentifiesWith C J b' w (v none) := by
  intro σ hσ y z hz ys hys hconv
  have hmem : ∀ k, ((xs (St.sub k)).time : ℝ) + σ ∈ (St.chart k).times := fun k =>
    St.times_mem k σ ⟨hσ.1.le, hσ.2.le.trans hb'⟩
  have h1 : Tendsto (fun k => v (some (St.sub (φ k))) (ys (φ k))) atTop (𝓝 (w (σ, y))) := by
    refine (hw.1.tendsto_at (⟨hσ, mem_univ y⟩ : (σ, y) ∈ Ioo a b' ×ˢ univ)).congr fun k => ?_
    dsimp only [pullFun]
    rw [dite_eq_left (hmem (φ k)), hys (φ k) (hmem (φ k))]
  have hzt : (z.time : ℝ) = xInf.time + σ := by
    refine tendsto_nhds_unique ((pointConvergesWithin_iff _ _ _ J).1 hconv).1 ?_
    refine ((hbase.comp St.strictMono_sub.tendsto_atTop).add_const σ).congr fun k => ?_
    change ((xs (St.sub k)).time : ℝ) + σ = ((ys k).time : ℝ)
    rw [hys k (hmem k)]
    rfl
  obtain ⟨s, hsI, hbs⟩ := hguard
  have h2 := density_tendsto_of_pointConvergesWithin
    ((hS.comp_strictMono St.strictMono_sub).comp_strictMono hφ)
    (fun o => hI ((o.map φ).map St.sub)) (fun o => hIn ((o.map φ).map St.sub))
    (fun o => hcompat ((o.map φ).map St.sub)) (fun o => T ((o.map φ).map St.sub))
    (hT.comp (St.strictMono_sub.comp hφ).tendsto_atTop) (fun o => μ ((o.map φ).map St.sub))
    (fun o => v ((o.map φ).map St.sub)) (fun o => hv0 ((o.map φ).map St.sub))
    ((hμ.comp_strictMono St.strictMono_sub).comp_strictMono hφ)
    (fun o => hv ((o.map φ).map St.sub)) z (smoothSet_subset_comp_strictMono hφ hz)
    (by rw [hzt]; linarith only [hσ.2, hTb] : (z.time : ℝ) < T none)
    ⟨s, hsI, (by rw [hzt]; linarith only [hσ.2, hbs] : (z.time : ℝ) < s)⟩
    (fun k => ys (φ k))
    ((pointConvergesWithin_congr (extend_comp (P := fun o => P (o.map St.sub)) φ z ys) J).1
      (hconv.comp_strictMono hφ))
  exact tendsto_nhds_unique h1 h2

end Bamler.MetricFlow.SmoothConvergence

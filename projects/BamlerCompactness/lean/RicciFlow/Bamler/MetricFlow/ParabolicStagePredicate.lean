/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicStageDensity

/-!
# Stages built from a local flow limit, and further subsequences

Bamler, *Compactness theory of the space of super Ricci flows*, proof of Theorem 9.24, TeX
l.6240–6242: the stage `P′`, `ψ′_i` and, after passing to another subsequence, the density limit
`v′`, which Claim 9.24.1 (TeX l.6244 onwards) uses along still further subsequences. Lane B1P,
on scout S-924B's plan (§2 "B1R", step B1.4) with review R-B1R's advisories A1, A2, A5.

## Main definitions

- `ParabolicStage.IsOfLocalFlowLimit`: the stage is `ParabolicStage.ofLocalFlowLimit` of some
  data (the construction B1.3 of every stage the library builds).
- `ParabolicStage.reindex`: the same stage along the subsequence `sub ∘ φ`.

## Main results

- `CInfLocConvergesOn.comp_strictMono`: `C^∞_loc` convergence passes to subsequences.
- `ParabolicStage.exists_isOfLocalFlowLimit`: under the hypotheses of `exists_parabolicStage`,
  some stage is built from a local flow limit.
- `ParabolicStage.exists_density_limit_of_isOfLocalFlowLimit`: S-924B's planned B1.4 for every
  stage built from a local flow limit.
- `ParabolicStage.exists_density_limit_along_subseq`, `ParabolicStage.IsOfLocalFlowLimit.reindex`:
  the density limit persists along further subsequences, and the predicate along `reindex`.

## Deviation from S-924B's probe

The probe's `ParabolicStage.exists_density_limit` is stated for an arbitrary stage, with an unused
`hS : Setting P C J H`. The structure records no local flow limit, so the library proves it for
the stages satisfying `IsOfLocalFlowLimit` (every stage `exists_isOfLocalFlowLimit` provides), and
`hS` is dropped (see the project notes).

## Labels

`ParabolicStage.IsOfLocalFlowLimit` and `ParabolicStage.reindex` are **D**; everything else is
**P** from the stated hypotheses. No C, no K.
-/

open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter

attribute [local instance] borelOf

/-- **`C^∞_loc` convergence passes to subsequences** (Theorem 9.24, TeX l.6242, and Claim 9.24.1,
whose steps pass to further subsequences of the density limit `v′`; R-B1R advisory A2 on S-924B's
plan): if `f → fInf` in the sense of `CInfLocConvergesOn`, so does `f ∘ κ` for strictly
increasing `κ`. The converse of `CInfLocConvergesOn.of_forall_subseq`. -/
theorem CInfLocConvergesOn.comp_strictMono {n : ℕ} {M : Type w} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {S : Set (ℝ × M)} {f : ℕ → ℝ × M → ℝ}
    {fInf : ℝ × M → ℝ} (h : CInfLocConvergesOn (n := n) S f fInf) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) : CInfLocConvergesOn (n := n) S (fun k => f (κ k)) fInf := by
  refine ⟨fun U hU x hx => ?_, fun c hc K hK hKU p ε hε => ?_⟩
  · obtain ⟨t, ht, hev⟩ := h.1 U hU x hx
    exact ⟨t, ht, hκ.tendsto_atTop.eventually hev⟩
  · obtain ⟨k₀, hk₀⟩ := h.2 c hc K hK hKU p ε hε
    exact ⟨k₀, fun k hk => hk₀ (κ k) (hk.trans (hκ.id_le k))⟩

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- **The stage is built from a local flow limit** (Theorem 9.24, TeX l.6240–6241; step B1.3 of
S-924B's plan, R-B1R advisory A1): `St = ParabolicStage.ofLocalFlowLimit …` for some window
`(-T⁻′, T⁺′) ⊋ [a₂, b₂] ⊋ [a, b]`, dimension `m`, subsequence `σ`, time-shifted flow-box metrics
`g`, centres `y` and local flow limit `L` with its capture and ball clauses. A structural
predicate on the stage: it records the data from which the density limit of Claim 9.24.1 is
extracted. -/
def ParabolicStage.IsOfLocalFlowLimit (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) :
    Prop :=
  ∃ (hTm : -Tm < a) (hTp : b < Tp) (hrD : r ≤ D) (Tm' Tp' a₂ b₂ R : ℝ) (m : ℕ) (σ : ℕ → ℕ)
    (hσ : StrictMono σ) (hreg : ∀ i, xs (σ i) ∈ (P (some (σ i))).flow.regularPart)
    (hU : ∀ i, (regularSpacetime hI hIn hcompat (some (σ i))).IsOpenUnscathed
      ⟨xs (σ i), hreg i⟩ D Tm' Tp') (hm : 0 < Tm') (hp : 0 < Tp')
    (hwin : ∀ i, Ioo (((xs (σ i)).time : ℝ) - Tm') ((xs (σ i)).time + Tp') ⊆
      (P (some (σ i))).times)
    (hTm' : -Tm' < a₂) (hTp' : b₂ < Tp') (ha₂ : a₂ < a) (hb₂ : b < b₂)
    (hab₂ : 2 * a₂ - b₂ < b₂)
    (g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 m) (SliceManifold.sliceBallOpens (hI (some (σ i)))
      (hIn (some (σ i))) (hcompat (some (σ i))) m ⟨xs (σ i), hreg i⟩ D))
    (hg : ∀ i s, g i s = SliceManifold.flowBoxMetric (hI (some (σ i))) (hIn (some (σ i)))
      (hcompat (some (σ i))) _ (((xs (σ i)).time : ℝ) + s))
    (y : ∀ i, SliceManifold.sliceBallOpens (hI (some (σ i))) (hIn (some (σ i)))
      (hcompat (some (σ i))) m ⟨xs (σ i), hreg i⟩ D)
    (hy : ∀ i, ((y i).1 : (P (some (σ i))).flow.regularPart) = ⟨xs (σ i), hreg i⟩)
    (L : LocalFlowLimit g y hab₂ 0 R)
    (hcap : ∀ k, riemannianClosedBallOf (g (L.sub k) 0) (y (L.sub k)) r ⊆
      Subtype.val '' (L.chart k '' (L.domain : Set L.Q)))
    (hball : ∀ r' < r,
      IsCompact (closure (riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ r')) ∧
        IsPreconnected (riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ r')),
    St = ParabolicStage.ofLocalFlowLimit hσ hreg hU hm hp hwin hTm hTp hTm' hTp' hrD ha₂ hb₂
      hab₂ hg hy L hcap hball

variable {A : Set ℝ} {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **A stage built from a local flow limit exists** (Theorem 9.24, TeX l.6240–6241; steps
B1.1–B1.3 of S-924B's plan, R-B1R advisory A1), under the hypotheses of `exists_parabolicStage`:
`ParabolicStage.exists_of_forall_ofLocalFlowLimit` with the predicate itself. -/
theorem ParabolicStage.exists_isOfLocalFlowLimit {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P)
    (xInf : (P none).flow.SpaceTime) (xs : ∀ n, (P (some n)).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    {D Tm Tp Cc c a b r : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D)
    (hTm : -Tm < a) (ha0 : a < 0) (hb0 : 0 < b) (hTp : b < Tp)
    (ha : ∃ s ∈ I none, s < (xInf.time : ℝ) + a) (hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s)
    (hr : 0 < r) (hrD : r < D) :
    ∃ St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r, St.IsOfLocalFlowLimit :=
  ParabolicStage.exists_of_forall_ofLocalFlowLimit hS hI hIn hcompat xInf xs hconv hD hc hP hTm
    ha0 hb0 hTp ha hb hr hrD fun Tm' Tp' a₂ b₂ R m σ hσ hreg hU hm hp hwin hTm' hTp' ha₂ hb₂ hab₂
      g hg y hy L hcap hball =>
    ⟨hTm, hTp, hrD.le, Tm', Tp', a₂, b₂, R, m, σ, hσ, hreg, hU, hm, hp, hwin, hTm', hTp', ha₂, hb₂,
      hab₂, g, hg, y, hy, L, hcap, hball, rfl⟩

/-- **B1.4 for every stage built from a local flow limit** (Theorem 9.24, TeX l.6242; S-924B's
planned `ParabolicStage.exists_density_limit`, conclusion verbatim, under the predicate and
without the unused `hS`; R-B1R advisory A1): along a further subsequence `φ` the canonical
densities `nonterminalDensity` of `μ^{sub (φ k)}`, read through `ψ′_{φ k}` with the time offset,
converge in `C^∞_loc` on `(a, b) × domain` to a smooth `v′ ≥ 0` solving the conjugate heat
equation of the limit flow. For `a < b` this is `exists_density_limit_of_eq_ofLocalFlowLimit`;
otherwise the window is empty and `v′ = 0`. -/
theorem ParabolicStage.exists_density_limit_of_isOfLocalFlowLimit
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (hSt : St.IsOfLocalFlowLimit) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℝ × St.domain → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 St.dim)) 𝓘(ℝ, ℝ) ∞ v (Ioo a b ×ˢ univ) ∧
      (∀ z ∈ Ioo a b ×ˢ (univ : Set St.domain), 0 ≤ v z) ∧
      (∀ σ ∈ Ioo a b, ∀ x : St.domain, HasDerivAt (fun σ' => v (σ', x))
        (-(DifferentialGeometry.Geometry.Operator.laplacian
            (DifferentialGeometry.Geometry.Connection.LeviCivita (St.limit σ)) (St.limit σ)
            (fun z => v (σ, z)) x -
          DifferentialGeometry.Geometry.Curvature.metricScalarAt (St.limit σ) x * v (σ, x))) σ) ∧
      CInfLocConvergesOn (n := St.dim) (Ioo a b ×ˢ univ)
        (fun k z => pullFun (St.chart (φ k)) (St.toCarrier (φ k))
          (nonterminalDensity (hI (some (St.sub (φ k)))) (P (some (St.sub (φ k)))).conjugate)
          (((xs (St.sub (φ k))).time : ℝ) + z.1, z.2)) v := by
  by_cases hab : a < b
  · obtain ⟨hTm, hTp, hrD, Tm', Tp', a₂, b₂, R, m, σ, hσ, hreg, hU, hm, hp, hwin, hTm', hTp', ha₂,
      hb₂, hab₂, g, hg, y, hy, L, hcap, hball, hSt⟩ := hSt
    exact ParabolicStage.exists_density_limit_of_eq_ofLocalFlowLimit hσ hreg hU hm hp hwin hTm hTp
      hTm' hTp' hrD ha₂ hb₂ hab₂ hg hy L hcap hball hab hSt
  · have hE : ∀ s, s ∉ Ioo a b := fun s hs => hab (hs.1.trans hs.2)
    exact ⟨id, strictMono_id, fun _ => 0, contMDiffOn_const, fun _ _ => le_rfl,
      fun s hs => absurd hs (hE s), ParabolicStage.cInfLocConvergesOn_of_eqOn_const
        (isOpen_Ioo.prod isOpen_univ) (c := fun _ => 0) (fun _ z hz => absurd hz.1 (hE z.1))
        tendsto_const_nhds⟩

/-- **The density limit persists along further subsequences** (Theorem 9.24, TeX l.6242, for the
diagonal arguments of Claim 9.24.1; S-924B's step B1.4 with R-B1R advisories A2, A5): for a stage
built from a local flow limit, the limit `v′` of
`exists_density_limit_of_isOfLocalFlowLimit` is the limit along `φ ∘ κ` for every strictly
increasing `κ`. -/
theorem ParabolicStage.exists_density_limit_along_subseq
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (hSt : St.IsOfLocalFlowLimit) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℝ × St.domain → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 St.dim)) 𝓘(ℝ, ℝ) ∞ v (Ioo a b ×ˢ univ) ∧
      (∀ z ∈ Ioo a b ×ˢ (univ : Set St.domain), 0 ≤ v z) ∧
      (∀ σ ∈ Ioo a b, ∀ x : St.domain, HasDerivAt (fun σ' => v (σ', x))
        (-(DifferentialGeometry.Geometry.Operator.laplacian
            (DifferentialGeometry.Geometry.Connection.LeviCivita (St.limit σ)) (St.limit σ)
            (fun z => v (σ, z)) x -
          DifferentialGeometry.Geometry.Curvature.metricScalarAt (St.limit σ) x * v (σ, x))) σ) ∧
      ∀ κ : ℕ → ℕ, StrictMono κ → CInfLocConvergesOn (n := St.dim) (Ioo a b ×ˢ univ)
        (fun k z => pullFun (St.chart (φ (κ k))) (St.toCarrier (φ (κ k)))
          (nonterminalDensity (hI (some (St.sub (φ (κ k)))))
            (P (some (St.sub (φ (κ k))))).conjugate)
          (((xs (St.sub (φ (κ k)))).time : ℝ) + z.1, z.2)) v := by
  obtain ⟨φ, hφ, v, h1, h2, h3, h4⟩ := St.exists_density_limit_of_isOfLocalFlowLimit hSt
  exact ⟨φ, hφ, v, h1, h2, h3, fun κ hκ => h4.comp_strictMono hκ⟩

/-- **The stage along a further subsequence** (Theorem 9.24, TeX l.6240–6242, for Claim 9.24.1;
S-924B's B1R stage, R-B1R advisory A5): the subsequence `sub ∘ φ`, with the charts and maps
`chart ∘ φ`, `toCarrier ∘ φ`; the limit manifold, domain and limit flow are unchanged. Its
density limit along the full sequence is that of `St` along `φ`. -/
def ParabolicStage.reindex (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) : ParabolicStage hI hIn hcompat xs D Tm Tp a b r where
  sub k := St.sub (φ k)
  strictMono_sub := St.strictMono_sub.comp hφ
  dim := St.dim
  Q := St.Q
  domain := St.domain
  center := St.center
  center_mem := St.center_mem
  isCompact_closure_domain := St.isCompact_closure_domain
  limit := St.limit
  isRicciFlowOn_limit := St.isRicciFlowOn_limit
  mem_regularPart k := St.mem_regularPart (φ k)
  chart k := St.chart (φ k)
  toCarrier k := St.toCarrier (φ k)
  times_mem k := St.times_mem (φ k)
  injective k := St.injective (φ k)
  isLocalDiffeomorph k := St.isLocalDiffeomorph (φ k)
  center_eq k := St.center_eq (φ k)
  metric_tendsto K hK m ε hε := hφ.tendsto_atTop.eventually (St.metric_tendsto K hK m ε hε)
  image_subset k := St.image_subset (φ k)
  capture k := St.capture (φ k)
  ball := St.ball

/-- **The predicate passes to further subsequences** (Theorem 9.24, TeX l.6240–6242, for
Claim 9.24.1; S-924B's B1R stage, R-B1R advisory A5): if `St = ofLocalFlowLimit … L …`, then
`St.reindex φ hφ = ofLocalFlowLimit … (L.restrict φ hφ) …`. -/
theorem ParabolicStage.IsOfLocalFlowLimit.reindex
    {St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r} (hSt : St.IsOfLocalFlowLimit)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : (St.reindex φ hφ).IsOfLocalFlowLimit := by
  obtain ⟨hTm, hTp, hrD, Tm', Tp', a₂, b₂, R, m, σ, hσ, hreg, hU, hm, hp, hwin, hTm', hTp', ha₂,
    hb₂, hab₂, g, hg, y, hy, L, hcap, hball, rfl⟩ := hSt
  exact ⟨hTm, hTp, hrD, Tm', Tp', a₂, b₂, R, m, σ, hσ, hreg, hU, hm, hp, hwin, hTm', hTp', ha₂,
    hb₂, hab₂, g, hg, y, hy, L.restrict φ hφ, fun k => hcap (φ k), hball, rfl⟩

end Bamler.MetricFlow.SmoothConvergence

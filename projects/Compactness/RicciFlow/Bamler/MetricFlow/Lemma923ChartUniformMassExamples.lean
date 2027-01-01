/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformMass
import RicciFlow.Bamler.MetricFlow.Lemma923MapMass

/-!
# Examples for UC3, the forward-mass step

Consumers of `Lemma923Map.Realization.density_limit_pos_forward` (module
`Lemma923ChartUniformMass`, UC3 of the L7-W plan the project notes §2.1–2.2), as UC4 will
use it.

- `forwardMassTime_le_of_le`: the forward time is monotone in the radius `ρ` and the mass `m` of
  S4X, so one smaller radius and mass may serve the finitely many dimensions `n ≤ ⌊H/4⌋`.
- `exists_shrink_restrict_massPos_forward`: UC3 feeds CP-M.4
  (`Realization.exists_shrink_restrict_massPos`) with `O = C(c)`, the connected component of the
  centre (open and closed, so `closure O = O`), `a = -r²/6` and `b = Δ`: for a realization of
  UC-B's shape (`exists_chartRealization_of_chartFlows_uniformShape`, whose equalities
  `D.space = …` and `D.ρ₀ = …` are taken as they are exported), the shrunk realization restricted
  along `φ` satisfies `MassPos`.

Labels: P. No C, no K.
-/

open Set Filter MeasureTheory Topology Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.ChartUniformMassExamples

open ChartFlow

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

/-- **The forward time is monotone in the S4X data**: for `0 < ρ' ≤ ρ` and `0 < m' ≤ m`,
`forwardMassTime H ρb ρ' m' ≤ forwardMassTime H ρb ρ m`. So one S4X radius
`ρ' ≤ forwardMassRadius n r` for all the finitely many dimensions `n ≤ ⌊H/4⌋`, with one mass `m'`,
gives forward times that are admissible (smaller) for each of them. -/
theorem forwardMassTime_le_of_le {ρb ρ ρ' m m' : ℝ} (hρ' : 0 < ρ') (hρρ' : ρ' ≤ ρ)
    (hm' : 0 < m') (hmm' : m' ≤ m) :
    forwardMassTime.{u} H ρb ρ' m' ≤ forwardMassTime.{u} H ρb ρ m := by
  have hm : 0 < m := hm'.trans_le hmm'
  have hρ0 : 0 < ρ := hρ'.trans_le hρρ'
  unfold forwardMassTime
  gcongr

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

variable {n : ℕ} {c : ℕ → ChartFlow.{w} n} {r α r₁ R₁ : ℝ} {hr : 0 < r}
  {L : ChartFlowLimit c hr r₁ R₁} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-- **UC3 feeds CP-M.4 with `O = C(c)` and `b = Δ`.** For a realization of UC-B's shape (the
compact closed limit ball of radius `r/4` and the equalities `D.space = B(c, uniformSpaceRadius)`,
`D.ρ₀ = uniformRoomRadius n r` of `exists_chartRealization_of_chartFlows_uniformShape`), IC-45's
density limit `v` along `φ` (with its equation and sign), the stage identity `hemb`, `hν` and the
mass input of `X^∞` at radius `ρ/4`, every forward time `Δ ∈ (0, forwardMassTime …]` with
`t(x_∞) + Δ < hi` gives a shrunk realization, restricted along `φ`, with `MassPos`
(`Realization.exists_shrink_restrict_massPos` with `O` the connected component of the centre,
`a = -r²/6`, `b = Δ`; the window of the shrink is `(max lo (t(x_∞) - r²/6), min hi (t(x_∞) + Δ))`,
by the proof of CP-M.4). -/
theorem exists_shrink_restrict_massPos_forward (D : Realization P C J H L τ xInf xs)
    (hb : ∀ i, (c i).Bounds r α)
    (hK : IsCompact (riemannianClosedBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      (r / 4)))
    (hsp : D.space = riemannianBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      (uniformSpaceRadius n r))
    (hρ₀ : D.ρ₀ = uniformRoomRadius n r)
    (u : ∀ i, ℝ → baseBall (c i).metric (c i).time (c i).point r → ℝ)
    (hemb : ∀ k w (hw : w ∈ Ioo D.lo D.hi), MeasurableEmbedding (D.slice k hw))
    (hν : ∀ k w (hw : w ∈ Ioo D.lo D.hi),
      ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hw⟩ :
          Measure _).comap (D.slice k hw) =
        (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) L.domain
          (L.pullback k (w - τ (L.sub k)))).withDensity
          fun q => ENNReal.ofReal (L.pullbackFun u k (w - τ (L.sub k), q.val)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × L.Q → ℝ}
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞ v
      (Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q) →
      IsCompact K → TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K)
    (hvpde : ∀ σ ∈ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3), ∀ x : L.domain,
      HasDerivAt (fun σ' => v (σ', x.val))
        (-(Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (L.limit σ)) (L.limit σ)
            (fun z : L.domain => v (σ, z.val)) x -
          Geometry.Curvature.metricScalarAt (L.limit σ) x * v (σ, x.val))) σ)
    (hv0 : ∀ z ∈ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q), 0 ≤ v z)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ forwardMassRadius n r)
    {m₃ : ℝ≥0∞} {δ₃ : ℝ} (hδ₃ : 0 < δ₃)
    (hS3 : ∀ (s' : (P none).times) (hsT : s' ≤ xInf.time), (xInf.time : ℝ) - s' < δ₃ →
      ∀ z : (P none).flow.Slice s', (P none).flow.IsHCenter H s' xInf.time hsT xInf.point z →
        m₃ ≤ ((P none).conjugate.probability s' : Measure _) (ball z (ρ / 4)))
    {m : ℝ} (hm : 0 < m) (hmm₃ : ENNReal.ofReal m < m₃)
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔf : Δ ≤ forwardMassTime.{u} H (uniformStageBallRadius n r) ρ m)
    (hΔw : (xInf.time : ℝ) + Δ < D.hi) :
    ∃ (lo' hi' : ℝ) (hlo : D.lo ≤ lo') (hhi : hi' ≤ D.hi) (hT : (xInf.time : ℝ) ∈ Ioo lo' hi')
      (space' : Set L.domain) (hopen : IsOpen space') (hsub : space' ⊆ D.space)
      (hc : (⟨L.center, L.center_mem⟩ : L.domain) ∈ space'),
      ((D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).restrict φ hφ).MassPos := by
  have : LocallyConnectedSpace L.domain :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) L.domain
  have hpos := D.density_limit_pos_forward hb hK hsp.ge hρ₀.ge u hemb hν hφ hv hvu hvpde hv0 hρ
    hρr hδ₃ hS3 hm hmm₃ hΔ hΔf hΔw
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  refine D.exists_shrink_restrict_massPos u hemb hν hφ hv.continuousOn hvu
    (a := -(r ^ 2) / 6) (by linarith) hΔ isOpen_connectedComponent mem_connectedComponent ?_
  intro σ hσ q hq
  rw [isClosed_connectedComponent.closure_eq] at hq
  exact hpos σ ⟨by linarith [hσ.1], hσ.2⟩ q hq

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.ChartUniformMassExamples

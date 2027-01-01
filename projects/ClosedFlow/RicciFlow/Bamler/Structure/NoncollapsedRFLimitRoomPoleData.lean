/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRoomPoleFinite

/-! # The plain room-pole cover over the pole data, for every `T_∞`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 15.26
(`Prop_cover_sublevel_tdrrm`, l.4931–4945), in the setting of Subsection
`subsec_setup_limit` (l.4471–4480), `T_∞ ∈ (0, ∞]`.

`NoncollapsedRFLimitFinitePoleDataStatement` (`NoncollapsedRFLimitRoomPoleFinite.lean`) carries
a premise `Tinf < ⊤` that neither its proof sketch nor the glue
`noncollapsedRFLimitRoomPolePlainCoverFinite_of_poleData` uses. Here
`NoncollapsedRFLimitPoleDataStatement` is the same statement without that premise, and
`noncollapsedRFLimitRoomPolePlainCover_of_poleData` is the same glue: it gives the plain
room-pole cover `NoncollapsedRFLimitRoomPolePlainCoverStatement` (Lane A,
`BasicCoveringRecentre.lean`) for every `T_∞`, with no case split.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure

private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- **Child: the original-sequence data at a pole, for every `T_∞`.** This is
`NoncollapsedRFLimitFinitePoleDataStatement` without the premise `Tinf < ⊤`, which its proof
sketch never uses (see there). -/
def NoncollapsedRFLimitPoleDataStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ rad : L.flow.SpaceTime → ℝ≥0∞,
    IsSubseqCurvatureRadius L κ rad → ∀ (x₁ : L.flow.SpaceTime) (σ : ℝ), 0 < σ →
    ∃ (Y τ : ℝ) (_ : 0 < τ) (ψ : ℕ → ℕ) (D : ℕ → RealTimeInterval)
      (S : ∀ i, SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (M := L.toSmoothSeq.M (ψ i)) (D i))
      (hi : ∀ i, OrdConnected (D i).carrier)
      (_ : ∀ i, interior (D i).carrier ⊆ (D i).regular)
      (hf : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (S i).base.metric (D i).carrier)
      (K : ∀ i, KernelFunction (L.toSmoothSeq.M (ψ i)))
      (hK : ∀ i, IsEvolvingHeatKernelOn (S i).base.metric (D i).carrier (K i))
      (hT : ∀ i, IsGreatest (D i).carrier (x₁.time : ℝ))
      (pole : ∀ i, L.toSmoothSeq.M (ψ i))
      (Finf : MetricFlow.{0} (L.limit.times ∩ Iic (x₁.time : ℝ)))
      (pinf : Finf.Slice ⟨x₁.time, (L.isGreatest_pastTimes x₁).1⟩),
      let F : ∀ i, MetricFlow.{0} (D i).carrier :=
        fun i => metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)
      let μ : ∀ i, (F i).ConjugateHeatFlow :=
        fun i => (F i).conjugateHeatKernelOfGreatest (hT i) (pole i)
      let ν := Finf.conjugateHeatKernelOfGreatest (L.isGreatest_pastTimes x₁) pinf
      let domains : Option ℕ → Set ℝ :=
        fun o => o.elim (L.limit.times ∩ Iic (x₁.time : ℝ)) (fun i => (D i).carrier)
      let full : ∀ o, MetricFlow.{0} (domains o) := fun o => match o with
        | none => Finf | some i => F i
      ∃ (C : Correspondence.{0, 0} full (L.limit.times ∩ Iic (x₁.time : ℝ)))
        (R : Finf.SpaceTime → ℝ≥0∞) (ι : Finf.SpaceTime → L.flow.SpaceTime),
        (∀ᶠ i in atTop, (x₁.time : ℝ) - τ ∈ (D i).carrier) ∧
        (∀ᶠ i in atTop, -Y ≤ pointedNashEntropy (S i).base.metric (K i) ((x₁.time : ℝ) - τ)
          x₁.time (pole i)) ∧
        Finf.IsHConcentrated (bamlerHn n) ∧
        (∀ t, ((Finf.conjugateHeatKernelOfGreatest (L.isGreatest_pastTimes x₁) pinf).probability
          t : Measure (Finf.Slice t)).support = univ) ∧
        (∀ a b : ℝ, Icc a b ⊆ L.limit.times ∩ Iic (x₁.time : ℝ) →
          (∀ᶠ i in atTop, Icc a b ⊆ (D i).carrier) ∧
          Tendsto (fun i => (C.restrictTime (inter_subset_left :
            (L.limit.times ∩ Iic (x₁.time : ℝ)) ∩ Icc a b ⊆
              L.limit.times ∩ Iic (x₁.time : ℝ))).fDistanceWithin
            (some i) none (μ i) ν ∅) atTop (𝓝 0)) ∧
        (∀ z : Finf.SpaceTime, (z.time : ℝ) < x₁.time →
          ∀ (t : ∀ i, (D i).carrier) (x : ∀ i, L.toSmoothSeq.M (ψ i)),
            C.PointConvergesWithin
              (fun o => match o with | none => z.time | some i => t i)
              (fun o => match o with | none => z.point | some i => x i) ∅ →
            Tendsto (fun i => curvatureRadius (S i) (x i) (t i)) atTop (𝓝 (R z))) ∧
        (∀ w, ((ι w).time : ℝ) = w.time) ∧
        ι ⟨⟨x₁.time, (L.isGreatest_pastTimes x₁).1⟩, pinf⟩ = x₁ ∧
        (∀ (w : Finf.SpaceTime) (A Tm Tp : ℝ≥0)
          (hb : (w.time : ℝ) - Tm ∈ L.limit.times ∩ Iic (x₁.time : ℝ))
          (hb' : ((ι w).time : ℝ) - Tm ∈ L.limit.times),
          ι ⁻¹' L.flow.parabolicNeighborhood (ι w) A Tm Tp hb' =
            Finf.parabolicNeighborhood w A Tm Tp hb) ∧
        (∀ z : L.flow.SpaceTime, (z.time : ℝ) < x₁.time → ∃ w, ι w = z) ∧
        (∀ w : Finf.SpaceTime, (w.time : ℝ) + σ ≤ x₁.time → ∀ r : ℝ≥0, (r : ℝ) ^ 2 < σ →
          rad (ι w) ≤ (r : ℝ≥0∞) → R w ≤ (r : ℝ≥0∞))

/-- The pole data for every `T_∞` give the finite-`T_∞` pole data. -/
theorem noncollapsedRFLimitFinitePoleData_of_poleData
    (h : NoncollapsedRFLimitPoleDataStatement) :
    NoncollapsedRFLimitFinitePoleDataStatement :=
  fun L _ => h L

/-- **The plain room-pole cover over the pole data, for every `T_∞`.** The glue of
`noncollapsedRFLimitRoomPolePlainCoverFinite_of_poleData`, which never uses `Tinf < ⊤`: apply
the original-sequence lemma at `q = ((Y, τ), (A, T⁻), ε)` to the pole data, push its cover into
`L` by `ι`, and shrink `r₀` to `√σ / 2`. -/
theorem noncollapsedRFLimitRoomPolePlainCover_of_poleData
    (h : NoncollapsedRFLimitPoleDataStatement) :
    NoncollapsedRFLimitRoomPolePlainCoverStatement := by
  intro n _ Y₀ τ₀ Tinf L Δ hΔ _ hn κ hκ rad hrad x₁ σ hσ A Tm hbase ε hε hmargin
  classical
  obtain ⟨Y, τ, hτ, ψ, D, S, hi, hreg, hf, K, hK, hT, pole, Finf, pinf, hdata⟩ :=
    h L κ hκ rad hrad x₁ σ hσ
  obtain ⟨C, R, ι, hanchor, hN, hH, hν, hdist, hR, hιt, hιx, hιP, hιsurj, hιR⟩ := hdata
  have hTinf := L.isGreatest_pastTimes x₁
  have hI : (L.limit.times ∩ Iic (x₁.time : ℝ)).OrdConnected :=
    L.ordConnected.inter ordConnected_Iic
  obtain ⟨r₀, C₀, hcover⟩ :=
    CanonicalSplittingRegularity.exists_continuous_eventual_originalRadius_sublevel_cover.{0, 0}
      hΔ
  let q : (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ) :=
    ((Y, ⟨τ, hτ⟩), (A, Tm), ⟨ε, hε⟩)
  obtain ⟨hr₀, hC₀, hq⟩ := hcover q
  have hpast : (x₁.time : ℝ) - Tm - ((⟨ε, hε⟩ : Ioi (0 : ℝ)) : ℝ) ^ 2 ∈
      L.limit.times ∩ Iic (x₁.time : ℝ) := by
    refine ⟨hmargin, ?_⟩
    change (x₁.time : ℝ) - Tm - ε ^ 2 ≤ x₁.time
    nlinarith [Tm.coe_nonneg, sq_nonneg ε]
  have hbF : (x₁.time : ℝ) - Tm ∈ L.limit.times ∩ Iic (x₁.time : ℝ) :=
    ⟨hbase, by rw [mem_Iic]; linarith [Tm.coe_nonneg]⟩
  have key := hq (fun i => L.toSmoothSeq.M (ψ i)) D S hi hreg hf K hK x₁.time hT pole
    hanchor hN _ Finf hTinf pinf hI hH hν C hdist R hR hpast
  have hk : ((n + 2 - Δ : ℕ) : ℤ) = (n : ℤ) + 2 - Δ := by omega
  have hsq : 0 < Real.sqrt σ / 2 := by positivity
  refine ⟨min (r₀ q) (Real.sqrt σ / 2), C₀ q, lt_min hr₀.1 hsq,
    (zero_lt_one.trans hC₀).le, fun r hr => ?_⟩
  have hrσ : (r : ℝ) ^ 2 < σ := by
    have h1 : (r : ℝ) ≤ Real.sqrt σ / 2 := hr.2.trans (min_le_right _ _)
    have h2 := Real.sq_sqrt hσ.le
    nlinarith [r.coe_nonneg, Real.sqrt_nonneg σ]
  obtain ⟨c, hcQ, hcard, hcov⟩ :=
    key r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩ (n + 2 - Δ) hk hbF
  set w₀ : Finf.SpaceTime := ⟨⟨x₁.time, hTinf.1⟩, pinf⟩ with hw₀
  have hP₀ : ∀ y : Finf.SpaceTime, ι y ∈ L.flow.parabolicNeighborhood x₁ A Tm 0 hbase ↔
      y ∈ Finf.parabolicNeighborhood w₀ A Tm 0 hbF := by
    have hb' : ((ι w₀).time : ℝ) - Tm ∈ L.limit.times := by rw [hιt]; exact hbase
    have hgen : ∀ p (_ : p = x₁) (hb'' : (p.time : ℝ) - Tm ∈ L.limit.times),
        L.flow.parabolicNeighborhood p A Tm 0 hb'' =
          L.flow.parabolicNeighborhood x₁ A Tm 0 hbase := by
      rintro p rfl hb''
      rfl
    intro y
    rw [← hιP w₀ A Tm 0 hbF hb', hgen _ hιx hb']
    rfl
  refine ⟨c.image ι, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    exact (hP₀ y).2 (hcQ (Finset.mem_coe.2 hy)).2
  · have h1 : ((c.image ι).card : ℝ) ≤ c.card := by exact_mod_cast Finset.card_image_le
    refine h1.trans ?_
    have hkR : ((n + 2 - Δ : ℕ) : ℝ) = (n : ℝ) + 2 - Δ := by
      rw [Nat.cast_sub hn]
      push_cast
      ring
    rw [show -(n : ℝ) - 2 + (Δ : ℝ) - ε = -((n + 2 - Δ : ℕ) : ℝ) - ε by rw [hkR]; ring]
    exact hcard
  · rintro z ⟨⟨hzt, hzr⟩, hzP⟩
    obtain ⟨w, rfl⟩ := hιsurj z (by linarith)
    have hwt : (w.time : ℝ) + σ ≤ x₁.time := by rw [← hιt]; exact hzt
    have hwQ : w ∈ {z : Finf.SpaceTime | (z.time : ℝ) < x₁.time ∧ R z ≤ (r : ℝ≥0∞)} ∩
        Finf.parabolicNeighborhood w₀ A Tm 0 hbF :=
      ⟨⟨by linarith, hιR w hwt r hrσ hzr⟩, (hP₀ w).1 hzP⟩
    obtain ⟨p, hp, hpb, hwp⟩ := hcov w hwQ
    have hpb' : ((ι p).time : ℝ) - (r ^ 2 : ℝ≥0) ∈ L.limit.times := by
      rw [hιt]
      exact hpb.1
    refine ⟨ι p, Finset.mem_image_of_mem ι hp, hpb', ?_⟩
    rw [← hιP p r (r ^ 2) (r ^ 2) hpb hpb'] at hwp
    exact hwp

end RicciFlow.Bamler.Structure

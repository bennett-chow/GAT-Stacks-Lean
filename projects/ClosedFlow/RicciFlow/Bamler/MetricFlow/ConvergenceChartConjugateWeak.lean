/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.LimitMapDensityIdentity

/-!
# S2 and S3 from weak convergence (lane L7F)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23, Claim 9.23.4(a) at a time `w ∈ Q` (the fourth claim environment in that
proof), as used for Theorem 9.21(f) chartwise (F0's `ConjugateTendsto` on V-9's corrected
domain: chart times in `interior lim.times` and below `T none`). Lane L7F, route of scout S-L9.

Scout S-L9 planned to identify the limit of the stage densities by S2/S3 with `W₁` convergence at
the times of `Q`. For an arbitrary conjugate heat flow (Definition 6.7 / Definition 6.10, the
retained set `J₀` arbitrary), the `W₁` form of Claim 9.23.1
(`Setting.eventually_wassersteinOnePrimal_le_of_conjugateFlowConvergesWithinOnCompacts`) needs
finite first moments that the flows of (f) need not have. The moment-free form
(`Setting.tendsto_integral_of_conjugateFlowConvergesWithinOnCompacts` with
`tendsto_probabilityMeasure_of_forall_lipschitz_unitInterval`) gives weak convergence. S2
(`LimitMap.tendsto_integral_comap_of_tendsto_wassersteinOnePrimal_of_measurableEmbedding`) uses
its `W₁` hypothesis only through `tendsto_of_tendsto_wassersteinOnePrimal`, and S3's core
(`LimitMap.comap_map_eq_withDensity_core`, private) only to call S2. The two results below are
those proofs with the weak hypothesis in place of `hW` (the localization and the identification
are the same).

* `LimitMap.tendsto_integral_comap_of_tendsto_of_measurableEmbedding`: **S2′**.
* `LimitMap.comap_map_eq_withDensity_of_tendsto`: **S3′**, in the form of
  `LimitMap.comap_map_eq_withDensity_of_eventually` (stage data on the limit domain, on a tail).

Integration note: restating S2 and S3 with the weak hypothesis would make the `W₁` forms
corollaries and remove the duplication.

## Labels

Both are **P** given their hypotheses (as S2, S3). No new K, and no named `Prop` packaging a
conclusion.
-/

open Set Filter MeasureTheory Topology Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Metric
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf borelSpace_borelOf)
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime} {D : Realization P C J H L τ xInf xs}

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

/-- **S2′: vague convergence on `M'` from weak convergence in `Z_w`** (Claim 9.23.4(a) at a time
`w ∈ Q`, the `hconv` input of the density identity, for Theorem 9.21(f) chartwise on the domain
below `T none` inside `interior lim.times`; plan S-L9 with the weak deviation). As S2
(`LimitMap.tendsto_integral_comap_of_tendsto_wassersteinOnePrimal_of_measurableEmbedding`), with
weak convergence of the embedded stage measures in place of `W₁` convergence: the proof is S2's
(Claim 9.23.3's uniform convergence of the slice maps, and the localization by the stage geometry
and the short-range isometry of `φ_{∞,w}`). -/
theorem LimitMap.tendsto_integral_comap_of_tendsto_of_measurableEmbedding
    (Φ : LimitMap D) {w : ℝ} (hwQ : w ∈ Φ.Q)
    (hφm : MeasurableEmbedding fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩)
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) (hc : ∀ n, w ∈ C.times (some (D.idx (Φ.d (ψ n)))))
    (hemb : ∀ n, MeasurableEmbedding fun p : D.spaceOpens =>
      D.slice (Φ.d (ψ n)) (Φ.good w hwQ).1 p.1)
    (ν : ∀ n, ProbabilityMeasure ((P (some (D.idx (Φ.d (ψ n))))).flow.Slice
      ⟨w, D.times_some (Φ.d (ψ n)) (Φ.good w hwQ).1⟩))
    (ν' : ProbabilityMeasure ((P none).flow.Slice ⟨w, D.times_none (Φ.good w hwQ).1⟩))
    (hconv : Tendsto (fun n => (ν n).map (C.embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩))
      atTop (𝓝 (ν'.map (C.embedding none ⟨w, (Φ.good w hwQ).2.2.1⟩))))
    (f : D.spaceOpens → ℝ) (hf : Continuous f) (hfs : HasCompactSupport f) :
    Tendsto (fun n => ∫ p, f p ∂((ν n : Measure _).comap
        fun p : D.spaceOpens => D.slice (Φ.d (ψ n)) (Φ.good w hwQ).1 p.1)) atTop
      (𝓝 (∫ p, f p ∂((ν' : Measure _).comap
        fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩))) := by
  have hgood := Φ.good w hwQ
  have : BorelSpace D.spaceOpens := borelSpace_borelOf _
  have hk : Tendsto (fun n => Φ.d (ψ n)) atTop atTop := Φ.strictMono_d.tendsto_atTop.comp hψ
  have he : ∀ n, Measurable (C.embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩) := fun n =>
    (C.continuous_embedding _ _).measurable
  have he' : Continuous (C.embedding none ⟨w, hgood.2.2.1⟩) := C.continuous_embedding _ _
  have hφ : Continuous fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩ :=
    (Φ.isEmbedding w hwQ).continuous.comp (continuous_subtype_val.subtype_mk _)
  -- the slice maps converge uniformly on compacts of `M'` (Claim 9.23.3)
  have hunif : ∀ K : Set D.spaceOpens, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p ∈ K,
      dist (C.embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩
          (D.slice (Φ.d (ψ n)) hgood.1 p.1))
        (C.embedding none ⟨w, hgood.2.2.1⟩ (Φ.map w hwQ ⟨p.1, p.2⟩)) < ε := by
    intro K hK ε hε
    have hKs : Subtype.val '' K ⊆ D.space := by
      rintro _ ⟨p, -, rfl⟩
      exact p.2
    filter_upwards [hψ.eventually (Φ.tendsto w hwQ _ hKs (hK.image continuous_subtype_val) ε hε)]
      with n hn p hp
    exact hn (hc n) p.1 ⟨p, hp, rfl⟩
  refine tendsto_integral_comap_of_tendsto_integral_comp
    (Z := C.Space ⟨w, C.subset_ambient none hgood.2.2.1⟩)
    (Y := fun n => (P (some (D.idx (Φ.d (ψ n))))).flow.Slice
      ⟨w, D.times_some (Φ.d (ψ n)) hgood.1⟩)
    (fun n => C.embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩) he he'
    (C.isometry_embedding _ _).injective
    (fun n (p : D.spaceOpens) => D.slice (Φ.d (ψ n)) hgood.1 p.1) hemb hφ hφm ν ν' hconv hunif
    ?_ f hf hfs
  -- localization near a compact set (stage geometry and the short-range isometry of `φ_{∞,w}`)
  intro K₀ hK₀
  have hK₀' : IsCompact (Subtype.val '' K₀ : Set L.domain) := hK₀.image continuous_subtype_val
  have hK₀s : (Subtype.val '' K₀ : Set L.domain) ⊆ D.space := by
    rintro _ ⟨p, -, rfl⟩
    exact p.2
  obtain ⟨r₁, hr₁, K₁, hK₁c, hK₁s, hK₁⟩ :=
    exists_forall_riemannianEDistOf_lt_mem_of_subset (D.limitMetric w) hK₀' D.isOpen_space hK₀s
  obtain ⟨δ, hδ, hiso⟩ := Φ.isometry_short w hwQ
  obtain ⟨R₁, hR₁, hlow, -⟩ := exists_eventually_riemannianEDistOf_comparison (D.limitMetric w)
    (fun n => L.pullback (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n))))) (l := atTop)
    (fun K hK ε hε => hk.eventually (D.eventually_quadratic_bounds hgood.1 hK hε)) hK₀'
  set η : ℝ := min (D.ρ₀ / 2) (min (r₁ / 8) (min (R₁ / 4) δ)) with hηdef
  have hη : 0 < η := lt_min (half_pos D.ρ₀_pos)
    (lt_min (by positivity) (lt_min (by positivity) hδ))
  have hηρ : η ≤ D.ρ₀ / 2 := min_le_left _ _
  have hηr : η ≤ r₁ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hηR : η ≤ R₁ / 4 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hηδ : η ≤ δ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨η, hη, Subtype.val ⁻¹' K₁, ?_, ?_, ?_⟩
  · refine Subtype.isCompact_iff.2 ?_
    rwa [image_preimage_eq_of_subset fun x hx => ⟨⟨x, hK₁s hx⟩, rfl⟩]
  · rintro p ⟨q, hq, hd⟩
    rw [(C.isometry_embedding none _).dist_eq] at hd
    have hd' : edist (Φ.map w hwQ ⟨q.1, q.2⟩) (Φ.map w hwQ ⟨p.1, p.2⟩) < ENNReal.ofReal η := by
      rw [edist_dist, dist_comm]
      exact (ENNReal.ofReal_lt_ofReal_iff hη).2 hd
    have heq := hiso _ _ (hd'.trans_le (ENNReal.ofReal_le_ofReal hηδ))
    exact hK₁ q.1 ⟨q, hq, rfl⟩ p.1 ((le_of_eq heq.symm).trans_lt
      (hd'.trans_le (ENNReal.ofReal_le_ofReal (by linarith))))
  · filter_upwards [hlow (1 / 2) (by norm_num) (by norm_num), hunif K₀ hK₀ η hη] with n hn₁ hn₂
    rintro x ⟨q, hq, hd⟩
    have h2 : dist x (D.slice (Φ.d (ψ n)) hgood.1 q.1) < 2 * η := by
      rw [← (C.isometry_embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩).dist_eq]
      calc _ ≤ dist (C.embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩ x)
              (C.embedding none ⟨w, hgood.2.2.1⟩ (Φ.map w hwQ ⟨q.1, q.2⟩)) +
            dist (C.embedding none ⟨w, hgood.2.2.1⟩ (Φ.map w hwQ ⟨q.1, q.2⟩))
              (C.embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩
                (D.slice (Φ.d (ψ n)) hgood.1 q.1)) := dist_triangle _ _ _
        _ < η + η := add_lt_add hd (by rw [dist_comm]; exact hn₂ q hq)
        _ = 2 * η := by ring
    obtain ⟨p, hp, rfl⟩ := D.ball_slice_subset_image (Φ.d (ψ n)) hgood.1 (hgood.2.2.2.2 _)
      (subset_closure (hK₀s ⟨q, hq, rfl⟩)) (ρ := 2 * η) (by linarith) (mem_ball.2 h2)
    have hpR : riemannianEDistOf (L.pullback (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n))))) q.1 p <
        ENNReal.ofReal (1 / 2 * R₁) := hp.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    have h3 := hn₁ q.1 ⟨q, hq, rfl⟩ p hpR
    have h4 : riemannianEDistOf (D.limitMetric w) q.1 p ≤ ENNReal.ofReal (4 * η) := by
      have h5 : ENNReal.ofReal (1 / 2) * riemannianEDistOf (D.limitMetric w) q.1 p ≤
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (4 * η) := by
        rw [← ENNReal.ofReal_mul (by norm_num), show (1 : ℝ) / 2 * (4 * η) = 2 * η by ring]
        exact h3.trans hp.le
      exact (ENNReal.mul_le_mul_iff_right (by simp) ENNReal.ofReal_ne_top).1 h5
    have hpK : p ∈ K₁ := hK₁ q.1 ⟨q, hq, rfl⟩ p
      (h4.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr₁).2 (by linarith)))
    exact ⟨⟨p, hK₁s hpK⟩, hpK, rfl⟩

/-- **S3′: Claim 9.23.4(a) at a time `w ∈ Q` from weak convergence** (the fourth claim
environment in the proof of Lemma 9.23, assertion (a), for Theorem 9.21(f) chartwise on the domain
below `T none` inside `interior lim.times`; plan S-L9 with the weak deviation). As
`LimitMap.comap_map_eq_withDensity_of_eventually`, with weak convergence of the embedded stage
measures in `Z_w` (the moment-free Claim 9.23.1) in place of `W₁` convergence: on a tail, S2′
gives the vague convergence of the pulled-back stage measures on `M'`, S1b the locally uniform
convergence of the densities at the moving stages, and Q2's core identifies the limit (the proof
of S3's core). -/
theorem LimitMap.comap_map_eq_withDensity_of_tendsto (Φ : LimitMap D) {w : ℝ}
    (hwQ : w ∈ Φ.Q) (u : ∀ i, ℝ → M i → ℝ) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {a b : ℝ}
    (hab : w - (xInf.time : ℝ) ∈ Ioo a b) {v : ℝ × L.Q → ℝ}
    (hvc : ContinuousOn v (Ioo a b ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo a b ×ˢ (L.domain : Set L.Q) → IsCompact K →
      TendstoUniformlyOn (fun n => L.pullbackFun u (Φ.d (ψ n))) v atTop K)
    (hcont : ∀ᶠ n in atTop, Continuous fun q : L.domain =>
      L.pullbackFun u (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n))), q.val))
    (hc : ∀ n, w ∈ C.times (some (D.idx (Φ.d (ψ n)))))
    (ν : ∀ n, ProbabilityMeasure ((P (some (D.idx (Φ.d (ψ n))))).flow.Slice
      ⟨w, D.times_some (Φ.d (ψ n)) (Φ.good w hwQ).1⟩))
    (hν : ∀ᶠ n in atTop, (ν n : Measure _).comap (D.slice (Φ.d (ψ n)) (Φ.good w hwQ).1) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain
        (L.pullback (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n)))))).withDensity
        fun q => ENNReal.ofReal (L.pullbackFun u (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n))), q.val)))
    (ν' : ProbabilityMeasure ((P none).flow.Slice ⟨w, D.times_none (Φ.good w hwQ).1⟩))
    (hconv : Tendsto (fun n => (ν n).map (C.embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩))
      atTop (𝓝 (ν'.map (C.embedding none ⟨w, (Φ.good w hwQ).2.2.1⟩)))) :
    (ν' : Measure _).comap (fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
        ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
        fun p => ENNReal.ofReal (v (w - (xInf.time : ℝ), (p.1 : L.Q))) := by
  have hσ₀ := D.sub_time_mem_Ioo (Φ.good w hwQ).1
  have hν' : ∀ᶠ n in atTop, (ν n : Measure _).comap
      (fun p : D.spaceOpens => D.slice (Φ.d (ψ n)) (Φ.good w hwQ).1 p.1) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
        ((L.pullback (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n))))).restrictOpen
          D.spaceOpens)).withDensity
        fun p => ENNReal.ofReal
          (L.pullbackFun u (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n))), (p.1 : L.Q))) :=
    hν.mono fun n h => (comap_val_eq_withDensity_restrictOpen _ D.spaceOpens
      (D.measurableEmbedding_slice_domain (Φ.d (ψ n)) (Φ.good w hwQ).1) _ h :)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hcont.mono fun _ h => h.comp continuous_subtype_val).and
    hν')
  have hN' : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  have hψ' : Tendsto (fun n => ψ (n + N)) atTop atTop := hψ.comp hN'
  have hk : Tendsto (fun n => Φ.d (ψ (n + N))) atTop atTop :=
    Φ.strictMono_d.tendsto_atTop.comp hψ'
  have hσ : Tendsto (fun n => w - τ (L.sub (Φ.d (ψ (n + N))))) atTop
      (𝓝 (w - (xInf.time : ℝ))) :=
    tendsto_const_nhds.sub (D.tendsto_base_time.comp hk)
  have hvu' : ∀ K, K ⊆ Ioo a b ×ˢ (L.domain : Set L.Q) → IsCompact K →
      TendstoUniformlyOn (fun n => L.pullbackFun u (Φ.d (ψ (n + N)))) v atTop K :=
    fun K hKs hKc U hU => hN'.eventually (hvu K hKs hKc U hU)
  -- S2′ along the tail: vague convergence of the pulled-back stage measures on `M'`
  have hconv' := Φ.tendsto_integral_comap_of_tendsto_of_measurableEmbedding
    hwQ (Φ.measurableEmbedding_map_of_mem_Q hwQ) hψ' (fun n => hc (n + N))
    (fun n => D.measurableEmbedding_slice_spaceOpens _ _) (fun n => ν (n + N)) ν' (hconv.comp hN')
  refine eq_withDensity_of_tendsto_integral (I := 𝓘(ℝ, E))
    (hs := fun n => (L.pullback (Φ.d (ψ (n + N))) (w - τ (L.sub (Φ.d (ψ (n + N)))))).restrictOpen
      D.spaceOpens)
    (hRef := (L.metric.restrictOpen L.domain).restrictOpen D.spaceOpens)
    (fun K hK ε hε => ?_)
    (w := fun n p => L.pullbackFun u (Φ.d (ψ (n + N)))
      (w - τ (L.sub (Φ.d (ψ (n + N)))), (p.1 : L.Q)))
    (fun n => (hN (n + N) (Nat.le_add_left N n)).1) ?_ _
    fun f hf hfc _ => (hconv' f hf hfc).congr fun n => by
      rw [(hN (n + N) (Nat.le_add_left N n)).2]
  · -- the pulled-back metrics converge in `C⁰` on compacts of `M'`
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hσ.prodMk hk).eventually
      (L.eventually_metricDerivNormSupOn_pullback_lt hσ₀ (hK.image continuous_subtype_val) 0 hε))
    exact ⟨n₀, fun n hn =>
      (metricDerivNormSupOn_restrictOpen _ _ _ D.spaceOpens K 0).trans_lt (hn₀ n hn)⟩
  · -- the densities converge locally uniformly on `M'` (S1b on the limit domain)
    exact (L.tendstoLocallyUniformly_pullbackFun_of_tendsto_of_subset u hvc hvu' hab hσ).comp
      Subtype.val continuous_subtype_val

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end

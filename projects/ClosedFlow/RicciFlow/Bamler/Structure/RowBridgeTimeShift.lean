/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRowBridge
import RicciFlow.Bamler.Structure.Box210RowFloorTransport
import RicciFlow.Bamler.Structure.Box210RowPoleTools
import RicciFlow.Bamler.MetricFlow.ConjugateFlowConvergence
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMetric

/-! # The time shift of the row bridge (child (a), Bamler III, Lemma 19.1)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma 19.1 (`Lem_slight_timeshift`,
l.7380–7391) with the diagonal argument of l.7393: `RowBridgeTimeShiftStatement`, closed over
the single named child `RowBridgePoleNashStatement` (the entropy half of Lemma 19.1, uniform
on compact scales).

* `SmoothSeq.exists_pole`: `Var(μ_{i,t}) → 0` gives row points `(y, t)` with `t > -η` and
  `d_{W_1}(μ_{i,t}, δ_y) ≤ η`.
* `convergesToFinal_of_wasserstein`: if `t'ᵢ → 0` and `d_{W_1}(ν_{x'ᵢ,t'ᵢ;s}, μ_{i,s}) ≤ eᵢ → 0`
  for all `s < t'ᵢ`, then `(x'ᵢ, t'ᵢ) → x_∞` within `L.C` (triangle inequality in the ambient
  slices with the `𝔽`-convergence of `μ_i` to `μ_∞`).
* `rowBridgeTimeShift`: the frozen child (a). For the `i`-th row take `κᵢ = (i + 1)⁻¹`,
  `ηᵢ` from the child, and a pole `(x'ᵢ, t'ᵢ)` at precision `min ηᵢ κᵢ`; by monotonicity of
  the transport distance (`wassersteinOnePrimal_conjugate_kernel_le_of_dirac`) the kernels stay
  `W_1`-close to `μ_i` at all earlier times.

Inputs: only the fields of `L` (`converges`, `T_tendsto`, `variance_tendsto`) and the child; no
hypothesis on all `φ` or `Δ`, no `Thm214Nash`, no Box 2.10 or bootstrap statement.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Topology
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## The child -/

/-- **Child: the entropy half of Lemma 19.1, uniform on compact scales** (Bamler III,
arXiv:2009.03243v2, Lem 19.1, l.7380–7391). On the `i`-th row, for `κ, δ > 0` there is `η > 0`
such that at every row point `(y, t)` with `t > -η` and `d_{W_1}^{g_t}(μ_{i,t}, δ_y) ≤ η`,
`|𝒩_{y,t}(t + τ) - 𝒩_{(μ_{i,t})}(τ)| ≤ δ` for all scales `τ ∈ [κ, κ⁻¹]` with
`(1 + κ) τ ≤ T_i` (lower time `-τ`, as in `RowBridgeTimeShiftStatement`).
*Why true:* the scales form a compact subset of `(0, T_i)`; take `η < κ / 2`, so `t > -τ/2`.
By monotonicity of the transport distance, `d_{W_1}(ν_{y,t;-τ/2}, μ_{i,-τ/2}) ≤ η`. The
densities at `-τ` are `K(y,t; ·, -τ) = ∫ K(w, -τ/2; ·, -τ) dν_{y,t;-τ/2}(w)` and
`v = ∫ K(w, -τ/2; ·, -τ) dμ_{i,-τ/2}(w)`; on the compact `M_i` and the compact set of time
pairs `(-τ/2, -τ)`, `K(w, -τ/2; z, -τ)` lies in `[c₀, C₀]` with `c₀ > 0` and is Lipschitz in `w`
uniformly in `z` and `τ`. So `|log K(y,t; ·, -τ) - log v| ≤ L η / c₀`, and
`∫ φ dν_{y,t;-τ} - ∫ φ dμ_{i,-τ}` (`φ = -log v`) is `≤ L' η` by the same Lipschitz bound one
step back; finally `|log (t + τ) - log τ| ≤ η / (τ - η) ≤ 2η/κ`. This is the two-sided, uniform
form of the argument proved one-sidedly at a fixed scale in `Box210RowPole.lean`. -/
def RowBridgePoleNashStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (S : SmoothSeq n) (i : ℕ) {κ δ : ℝ}, 0 < κ → 0 < δ →
    ∃ η : ℝ, 0 < η ∧ ∀ (t : limitTimes (S.T i)) (y : S.M i), -η < (t : ℝ) →
      wassersteinOnePrimal ((S.μ i).probability t)
          (Measure.dirac (show (S.rowFlow i).Slice t from y)).toProbabilityMeasure ≤
        ENNReal.ofReal η →
      ∀ τ : ℝ, κ ≤ τ → τ ≤ κ⁻¹ → ENNReal.ofReal (τ * (1 + κ)) ≤ S.T i →
        |pointedNashEntropy (S.g i) (S.K i) (-τ) t y - S.rowNash i τ| ≤ δ

/-! ## Poles -/

/-- **Poles of a row** (Bamler III, l.663–665): `Var(μ_{i,t}) → 0` as `t ↗ 0` gives, for every
`η > 0`, a row point `(y, t)` with `t > -η` and `d_{W_1}(μ_{i,t}, δ_y) ≤ η`. -/
theorem SmoothSeq.exists_pole {n : ℕ} [NeZero n] (S : SmoothSeq n) (i : ℕ) {η : ℝ}
    (hη : 0 < η) :
    ∃ (t : limitTimes (S.T i)) (y : S.M i), -η < (t : ℝ) ∧
      wassersteinOnePrimal ((S.μ i).probability t)
          (Measure.dirac (show (S.rowFlow i).Slice t from y)).toProbabilityMeasure ≤
        ENNReal.ofReal η := by
  obtain ⟨r, -, hr0, hrT⟩ := ENNReal.lt_iff_exists_real_btwn.mp (S.T_pos i)
  have hr : 0 < r := ENNReal.ofReal_pos.mp hr0
  have hmem : ∀ q : ℝ, q < 0 → -r < q → q ∈ limitTimes (S.T i) := fun q hq hrq =>
    ⟨hq, (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hrT⟩
  have hne : (comap Subtype.val (𝓝[<] (0 : ℝ)) : Filter (limitTimes (S.T i))).NeBot := by
    refine NeBot.comap_of_range_mem inferInstance ?_
    rw [Subtype.range_coe]
    exact mem_of_superset (Ioo_mem_nhdsLT (show -r < 0 by linarith))
      fun q hq => hmem q hq.2 hq.1
  have hev1 := (S.variance_tendsto i).eventually
    (Iio_mem_nhds (show (0 : ℝ) < (η / 2) ^ 2 by positivity))
  have hev2 : ∀ᶠ t : limitTimes (S.T i) in comap Subtype.val (𝓝[<] (0 : ℝ)), -η < (t : ℝ) :=
    mem_of_superset (preimage_mem_comap (Ioo_mem_nhdsLT (show -η < 0 by linarith)))
      fun t ht => ht.1
  obtain ⟨t, htV, htm⟩ := (hev1.and hev2).exists
  have : CompactSpace ((S.rowFlow i).Slice t) := RiemannianSlice.instCompactSpace (S.g i t)
  obtain ⟨D, hD⟩ :=
    Metric.isBounded_iff.1 (isCompact_univ (X := (S.rowFlow i).Slice t)).isBounded
  obtain ⟨y, hy⟩ := exists_wassersteinOnePrimal_dirac_le_of_metricVariance_le
    ((S.μ i).probability t) (fun x y => hD (mem_univ x) (mem_univ y))
    (by positivity : 0 < η / 2) (le_of_lt htV)
  rw [show 2 * (η / 2) = η by ring] at hy
  exact ⟨t, y, htm, hy⟩

/-! ## Convergence to the final point -/

/-- **Transport between embedded measures, through a source comparison**: for isometries `i`,
`k` of complete separable slices into one ambient,
`d_{W_1}(i_* ν, k_* ξ) ≤ d_{W_1}(ν, μ) + d_{W_1}(i_* μ, k_* ξ)`. -/
theorem wassersteinOnePrimal_map_le_add_of_isometry {I J : Set ℝ} (F : MetricFlow.{0} I)
    (G : MetricFlow.{0} J) (s : I) (s' : J) {W : Type*} [MetricSpace W] [MeasurableSpace W]
    [BorelSpace W] (ν μ : ProbabilityMeasure (F.Slice s)) (ξ : ProbabilityMeasure (G.Slice s'))
    {i : F.Slice s → W} {k : G.Slice s' → W} (hi : Isometry i) (hk : Isometry k) :
    wassersteinOnePrimal (ν.map i) (ξ.map k) ≤
      wassersteinOnePrimal ν μ + wassersteinOnePrimal (μ.map i) (ξ.map k) := by
  have h := wassersteinOnePrimal_map_triangle ν μ ξ hi hi hk
  rwa [wassersteinOnePrimal_map_eq_of_complete_source ν μ hi] at h

/-- **Convergence to `x_∞` from uniform `W_1`-closeness to `μ_i`.** If `t'ᵢ → 0` and the backward
kernels of `(x'ᵢ, t'ᵢ)` are within `eᵢ → 0` of `μ_{i,s}` at every `s ≤ t'ᵢ`, then
`(x'ᵢ, t'ᵢ) → x_∞` within `L.C`: the exceptional sets of the convergence of `μ_i` to `μ_∞` on
each compact window serve, with the triangle inequality in the ambient slices. -/
theorem NoncollapsedRFLimit.convergesToFinal_of_wasserstein {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i))
    (ht' : Tendsto (fun i => (t' i : ℝ)) atTop (𝓝 0)) (e : ℕ → ℝ≥0∞)
    (he : Tendsto e atTop (𝓝 0))
    (hW : ∀ i (s : limitTimes (L.toSmoothSeq.T i)) (hs : s ≤ t' i),
      wassersteinOnePrimal ((L.toSmoothSeq.pair i).flow.kernelProbability s (t' i) hs (x' i))
        ((L.toSmoothSeq.pair i).conjugate.probability s) ≤ e i) :
    L.ConvergesToFinal t' x' := by
  refine ⟨ht', fun a b hab => ?_⟩
  have hab' : Icc a b ⊆ limitTimes Tinf := hab.trans L.limit.subset
  obtain ⟨-, -, hlim⟩ := L.converges a b hab'
  obtain ⟨-, -, E, hE, hgood, hvol, hW1⟩ :=
    MetricFlow.Correspondence.conjugateFlowConvergesWithin_of_tendsto _
      (fun o => (pairFamily L.toSmoothSeq Tinf L.limit o).conjugate) hlim
  have hlt : ∀ᶠ k in atTop, ∀ t ∈ Icc a b, t < (t' k : ℝ) := by
    by_cases hab0 : a ≤ b
    · have hb0 : b < 0 := (hab' ⟨hab0, le_rfl⟩).1
      filter_upwards [ht'.eventually (lt_mem_nhds hb0)] with k hk t ht
      exact ht.2.trans_lt hk
    · exact Eventually.of_forall fun k t ht => absurd (ht.1.trans ht.2) hab0
  refine ⟨fun t ht => absurd ht.1 (notMem_empty t), Eventually.of_forall fun _ t ht =>
    absurd ht.1 (notMem_empty t), E, hE, ?_, hvol, ?_⟩
  · filter_upwards [hgood, hlt] with k hk hkt
    obtain ⟨-, h2, h3⟩ := hk
    have e1 : L.finalTimes t' (some k) ∩ (limitTimes Tinf ∩ Icc a b) =
        (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times ∩
          (limitTimes Tinf ∩ Icc a b) := by
      ext t
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hkt t h.2.2⟩, h.2⟩⟩
    refine ⟨fun t ht => absurd ht.1.1 (notMem_empty t), ?_, h3⟩
    rw [e1]
    exact h2
  · intro ε hε
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    filter_upwards [hW1 (ε / 2) hε2, he.eventually (gt_mem_nhds hε2)]
      with k hk hek t hn h0 hc htE
    have hmid := hk t hn.1 h0 hc htE
    have hsk : (⟨t, hn.1⟩ : limitTimes (L.toSmoothSeq.T k)) ≤ t' k := hn.2.le
    have hrow := hW k ⟨t, hn.1⟩ hsk
    have hck : t ∈ L.C.times (some k) := by
      obtain ⟨⟨h, -⟩, -⟩ := hc
      exact h
    have hc0 : t ∈ L.C.times none := by
      obtain ⟨-, ⟨h, -⟩⟩ := hc
      exact h
    have hik := L.C.isometry_embedding (some k) ⟨t, hck⟩
    have hi0 := L.C.isometry_embedding none ⟨t, hc0⟩
    refine (wassersteinOnePrimal_map_le_add_of_isometry (L.toSmoothSeq.pair k).flow L.flow
      ⟨t, hn.1⟩ ⟨t, h0⟩ _ ((L.toSmoothSeq.pair k).conjugate.probability ⟨t, hn.1⟩) _ hik
      hi0).trans ?_
    calc _ ≤ e k + ε / 2 := add_le_add hrow hmid
      _ ≤ ε / 2 + ε / 2 := by gcongr
      _ = ε := ENNReal.add_halves ε

/-! ## The time shift -/

/-- **(a) The time shift, over the child `RowBridgePoleNashStatement`** (Bamler III, Lem 19.1
with the diagonal argument of l.7393). Row `i` gets `κᵢ = (i + 1)⁻¹` and a pole at precision
`ρᵢ = min ηᵢ κᵢ`. -/
theorem rowBridgeTimeShift {n : ℕ} [NeZero n] (hpole : RowBridgePoleNashStatement) :
    RowBridgeTimeShiftStatement n := by
  intro Y₀ τ₀ Tinf L
  have hκ : ∀ i : ℕ, (0 : ℝ) < ((i : ℝ) + 1)⁻¹ := fun i => by positivity
  choose η hη hηP using fun i => hpole L.toSmoothSeq i (hκ i) (hκ i)
  have hρ0 : ∀ i, 0 < min (η i) ((i : ℝ) + 1)⁻¹ := fun i => lt_min (hη i) (hκ i)
  choose t y hty hW using fun i => L.toSmoothSeq.exists_pole i (hρ0 i)
  have hsupp : ∀ i, (show (L.toSmoothSeq.rowFlow i).Slice (t i) from y i) ∈
      ((L.toSmoothSeq.μ i).probability (t i) :
        Measure ((L.toSmoothSeq.rowFlow i).Slice (t i))).support := fun i => by
    rw [L.row_support_eq_univ]
    exact mem_univ _
  let x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t i) := fun i => ⟨y i, hsupp i⟩
  have hκt : Tendsto (fun i : ℕ => ((i : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hρt : Tendsto (fun i => min (η i) ((i : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    squeeze_zero (fun i => (hρ0 i).le) (fun i => min_le_right _ _) hκt
  have ht' : Tendsto (fun i => (t i : ℝ)) atTop (𝓝 0) := by
    have hlo : Tendsto (fun i => -min (η i) ((i : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using hρt.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun i => (hty i).le) (fun i => (t i).2.1.le)
  refine ⟨t, x', ?_, fun τ hτ hτT => ?_⟩
  · refine L.convergesToFinal_of_wasserstein t x' ht'
      (fun i => ENNReal.ofReal (min (η i) ((i : ℝ) + 1)⁻¹)) ?_ fun i s hs => ?_
    · simpa using ENNReal.tendsto_ofReal hρt
    · rw [wassersteinOnePrimal_comm,
        wassersteinOnePrimal_support_conjugate_kernel (L.toSmoothSeq.μ i) s (t i) hs (x' i)]
      exact wassersteinOnePrimal_conjugate_kernel_le_of_dirac (L.toSmoothSeq.rowFlow i)
        (L.toSmoothSeq.μ i) s (t i) hs _ (hW i)
  · obtain ⟨r, -, hτr, hrT⟩ := ENNReal.lt_iff_exists_real_btwn.mp hτT
    have hτr' : τ < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hτ.le).mp hτr
    have hscale : Tendsto (fun i : ℕ => τ * (1 + ((i : ℝ) + 1)⁻¹)) atTop (𝓝 τ) := by
      simpa using (hκt.const_add 1).const_mul τ
    have h1 : ∀ᶠ i : ℕ in atTop, ((i : ℝ) + 1)⁻¹ ≤ τ := (hκt.eventually (gt_mem_nhds hτ)).mono
      fun _ h => h.le
    have h2 : ∀ᶠ i : ℕ in atTop, τ ≤ (i : ℝ) + 1 :=
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually_ge_atTop τ
    have h3 : ∀ᶠ i : ℕ in atTop, τ * (1 + ((i : ℝ) + 1)⁻¹) ≤ r :=
      (hscale.eventually (gt_mem_nhds hτr')).mono fun _ h => h.le
    have h4 : ∀ᶠ i in atTop, ENNReal.ofReal r < L.toSmoothSeq.T i :=
      L.T_tendsto.eventually (lt_mem_nhds hrT)
    refine squeeze_zero_norm' ?_ hκt
    filter_upwards [h1, h2, h3, h4] with i hi1 hi2 hi3 hi4
    rw [Real.norm_eq_abs]
    refine hηP i (t i) (y i) ((neg_le_neg (min_le_left _ _)).trans_lt (hty i))
      ((hW i).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) τ hi1 (by rwa [inv_inv])
      ((ENNReal.ofReal_le_ofReal hi3).trans hi4.le)

end RicciFlow.Bamler.Structure

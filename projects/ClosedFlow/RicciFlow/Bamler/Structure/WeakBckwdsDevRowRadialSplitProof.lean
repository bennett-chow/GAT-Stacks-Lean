/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialRadiusFloorProof
import RicciFlow.Bamler.Structure.ConeLimitRowRadialSplitting

/-! # Child (Sp) of b1-i over the transport ball and the radial mass at band points

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Prop_extending_splitting_maps_almost_radial`
(l.4198) as used in the Claim `eq_tdrrm_q_bound` (l.5812–5826), `Lem_nu_Pstar_bound` (l.4668).

`weakBckwdsDevRowRadialSplit_of_children` proves `WeakBckwdsDevRowRadialSplitStatement`
(`WeakBckwdsDevRowRadialRadiusFloorProof.lean`) over two row children, through the proved row
proposition `IsStrongSplittingMap.exists_strongSplittingMap_succ_of_almostRadial`, applied at the
pole `(pⱼ, Tⱼ)` at scale `1` with the common tolerance `max(εⱼ, Dⱼ⁻¹) → 0`:

* `WeakBckwdsDevRowRadialTransportBallStatement`: band points lie in one transport ball
  `P*(pⱼ, Tⱼ; A)` of the pole, eventually;
* `WeakBckwdsDevRowRadialMassStatement`: one `ℓ ∈ (0, 1)` and one `τ ∈ (0, ℓ²/8n]` with
  `τ⁻¹ ∫_{t₁-2τ}^{t₁-τ} ∫ (qⱼ)₊ dν_{x, t₁; t} ≥ ℓ²` at every band point `(x, t₁)`, eventually.

Proved here: the tolerance `η' = min(η, -t₂/2)` (time cap `t₁ ≤ Tⱼ - η'`), the scale
`r = β ℓ`, `β = splittingExtensionScaleFactor n (splittingExtensionWeakTolerance η')`, the pole
data at `max(εⱼ, Dⱼ⁻¹)`, the reindexing `Fin (n - 2 + 1) ≃ Fin (n - 1)` and the monotonicity
`η' ≤ η`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _

/-! ## The children -/

variable (E) in
/-- **Child (Sp-T): band points lie in a transport ball of the pole** (`Lem_nu_Pstar_bound`,
l.4668, as used in the Claim, l.5810). For rows satisfying (i)–(v), `q₀ > 0`, `G`, `t₂ < 0`
there is `A > 0` such that, eventually in `j`, every band point `(x, Tⱼ + s)` lies in
`P*(pⱼ, Tⱼ; A)`.

*Why true (route).* `fⱼ(x, Tⱼ + s) ≤ G + 1` with `Tⱼ - (Tⱼ + s) = -s ∈ [-t₂, 4]` is a lower bound
`K(pⱼ, Tⱼ; x, Tⱼ + s) ≥ c(G, t₂) > 0` on the kernel. The `H_n`-concentration of `ν_{pⱼ,Tⱼ}` and
the Gaussian upper bound for `ν_{x, Tⱼ+s}` (entropy `≥ -Y - 1` by selfsimilarity) then bound the
`W₁`-distance of the two conjugate kernels at the time `Tⱼ - A²` by `A = A(G, t₂, Y, n)`
(Bamler III, `Lem_nu_Pstar_bound`; Bamler I, Theorem 7.2 and Proposition 3.13).

*Refute verdict.* Survives. Static flat rows: `ν_{x}` and `ν_{p}` are Gaussians whose centres
are at distance `√(4|s| (f + n/2 log(4π|s|)))`-bounded, so `A` exists; the `f` bound is needed. -/
def WeakBckwdsDevRowRadialTransportBallStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ q₀ G t₂ : ℝ, 0 < q₀ → t₂ < 0 →
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop,
    ∀ (x : (weakBckwdsDevSlabRows h L hξ hD j).M) (s : ℝ),
      WeakBckwdsDevRowBand h L hξ hD q₀ G t₂ j x s →
      ∀ (h₀ : (X (L.subsequence (ξ j))).time ∈
          Icc (X (L.subsequence (ξ j))).kernelStart (X (L.subsequence (ξ j))).time)
        (h₁ : (X (L.subsequence (ξ j))).time + s ∈
          Icc (X (L.subsequence (ξ j))).kernelStart (X (L.subsequence (ξ j))).time),
      ((x, ⟨_, h₁⟩) : SlabPoint (X (L.subsequence (ξ j))).data.M
          (X (L.subsequence (ξ j))).kernelStart (X (L.subsequence (ξ j))).time) ∈
        transportBall (X (L.subsequence (ξ j))).data.S.base.metric
          (X (L.subsequence (ξ j))).kernel (X (L.subsequence (ξ j))).isKernel
          ((X (L.subsequence (ξ j))).data.basepoint, ⟨_, h₀⟩) A

variable (E) in
/-- **Child (Sp-M): the radial mass at band points** (`eq_intint_bigger_la2`, l.5816, at the row
level). For rows satisfying (i)–(v), `q₀ > 0`, `G`, `t₂ < 0` there are `ℓ ∈ (0, 1)` and
`τ ∈ (0, ℓ²/8n]` such that, eventually in `j`, at every band point `(x, t₁)`, `t₁ = Tⱼ + s`,
`τ⁻¹ ∫_{t₁-2τ}^{t₁-τ} ∫ (qⱼ)₊ dν_{x, t₁; t} dt ≥ ℓ²`, where `qⱼ` is the almost radial function
of the pole at scale `1`.

*Why true (route).* Take `ℓ² = q₀/8`-ish (`ℓ < 1`) and `τ = ζ ℓ²`. Along `ν_{x,t₁; t}`,
`d/dt ∫ qⱼ dν_t = ∫ □qⱼ dν_t` with `□qⱼ = -4Pⱼ - 2n + 4Wⱼ + 2|∇yⱼ|²`, `Pⱼ ≤ 0` Perelman's
Harnack quantity of the pole kernel, `Wⱼ ≤ 0`. So
`∫ qⱼ dν_t ≥ qⱼ(x, t₁) - ∫_t^{t₁} ∫ (-4Pⱼ + 2|∇yⱼ|²) dν`, and the last term is `O(τ)` at band
points: on `P*(pⱼ, Tⱼ; A)` (child (Sp-T)),
at times `t ≤ t₁ - τ`, `ν_{x,t₁;t} ≤ C(A, τ, Y) ν_{pⱼ,Tⱼ;t}` off a set of Gaussian-small mass,
and `∫(-Pⱼ) dν_{pⱼ}`, `∫ |∇yⱼ|² dν_{pⱼ}` are bounded by selfsimilarity and the splitting
bounds. With `qⱼ(x, t₁) ≥ q₀/2` and `ζ` small this gives `≥ ℓ²`. This is the row-level
replacement for the source's use of the limit (smooth convergence `qᵢ → q∞` and
`Prop_loc_conc`, l.5826–5829); it is the analytic core of b1-i.

*Refute verdict.* Survives. Static flat cone rows: `q = r²` near `x` with `r(x)² ≥ q₀/2`; for
`τ ≪ q₀` the kernel `ν_{x,t₁;t}` sees `q ≈ q(x)`. The bound must be uniform over band points,
which is why `τ` and `ℓ` are chosen from `q₀` alone; a curvature bubble of scale `δ ≪ √τ` at
`x` carries `ν_{x}`-mass `→ 0` and does not spoil it. -/
def WeakBckwdsDevRowRadialMassStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ q₀ G t₂ : ℝ, 0 < q₀ → t₂ < 0 →
  ∃ ℓ ∈ Ioo (0 : ℝ) 1, ∃ τ : ℝ, 0 < τ ∧ τ ≤ ℓ ^ 2 / (8 * (Module.finrank ℝ E : ℝ)) ∧
    ∀ᶠ j in atTop,
    ∀ (x : (weakBckwdsDevSlabRows h L hξ hD j).M) (s : ℝ),
      WeakBckwdsDevRowBand h L hξ hD q₀ G t₂ j x s →
      ℓ ^ 2 ≤ τ⁻¹ * ∫ u in ((X (L.subsequence (ξ j))).time + s - 2 * τ)..
          ((X (L.subsequence (ξ j))).time + s - τ),
        ∫ w, max (almostRadialPotential (X (L.subsequence (ξ j))).data.S.base.metric
          (X (L.subsequence (ξ j))).kernel (X (L.subsequence (ξ j))).time 1
          (X (L.subsequence (ξ j))).data.basepoint (y (L.subsequence (ξ j))) u w) 0
        ∂conjugateKernelMeasure (X (L.subsequence (ξ j))).data.S.base.metric
          (X (L.subsequence (ξ j))).kernel ((X (L.subsequence (ξ j))).time + s) x u

/-! ## The assembly -/

/-- **Child (Sp) over the transport ball and the radial mass**, through the proved
`exists_strongSplittingMap_succ_of_almostRadial`. -/
theorem weakBckwdsDevRowRadialSplit_of_children
    (htr : WeakBckwdsDevRowRadialTransportBallStatement.{u} E)
    (hmass : WeakBckwdsDevRowRadialMassStatement.{u} E) :
    WeakBckwdsDevRowRadialSplitStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD q₀ G t₂ hq₀ ht₂ η hη
  obtain ⟨A, hA, hAev⟩ := htr n hn hn2 Y X D ε y U ψ h t L ξ hξ hD q₀ G t₂ hq₀ ht₂
  obtain ⟨ℓ, hℓ, τ, hτ, hτle, hτev⟩ :=
    hmass n hn hn2 Y X D ε y U ψ h t L ξ hξ hD q₀ G t₂ hq₀ ht₂
  obtain ⟨η', hη'0, hη'η, hη't⟩ : ∃ η' : ℝ, 0 < η' ∧ η' ≤ η ∧ η' ≤ -t₂ / 2 :=
    ⟨min η (-t₂ / 2), lt_min hη.1 (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hη'1 : η' < 1 := hη'η.trans_lt hη.2
  have hw := splittingExtensionWeakTolerance_spec hη'0
  have hβspec := splittingExtensionScaleFactor_spec (Module.finrank ℝ E)
    ⟨hw.1.1, hw.1.2.trans (by norm_num)⟩
  set β := splittingExtensionScaleFactor (Module.finrank ℝ E)
    (splittingExtensionWeakTolerance η') with hβdef
  have hβ : 0 < β := hβspec.1.1
  have hβ1 : β ≤ 1 := hβspec.1.2.trans (hw.1.2.trans (by norm_num))
  refine ⟨β * (ℓ * 1), ⟨mul_pos hβ (by linarith [hℓ.1]), ?_⟩, ?_⟩
  · rw [mul_one]
    nlinarith [mul_le_mul hβ1 hℓ.2.le hℓ.1.le zero_le_one]
  have hℓsq : 0 < ℓ ^ 2 := by nlinarith [hℓ.1]
  set ζ := τ / ℓ ^ 2 with hζdef
  have hζ : 0 < ζ := div_pos hτ hℓsq
  have hthr := (splittingExtensionThreshold_spec (Module.finrank ℝ E) Y A hη'0 hℓ.1 hβ
    hζ).2.2.2.1
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  have hmax : Tendsto (fun i => max (ε i) (D i)⁻¹) atTop (𝓝 0) := by
    have h0 := h.tolerance_tendsto.max (tendsto_inv_atTop_zero.comp h.window_tendsto)
    rwa [max_self] at h0
  have hδev := (hmax.comp hσ).eventually (gt_mem_nhds (lt_min hthr one_pos))
  have hidx : ((n : ℤ) - 1).toNat = n - 2 + 1 := by omega
  filter_upwards [hAev, hτev, hδev, (h.window_tendsto.comp hσ).eventually_ge_atTop 4]
    with j hAj hτj hδj hDj x s hb
  have hDj' : (4 : ℝ) ≤ D (L.subsequence (ξ j)) := hDj
  have hks := h.kernel_start (L.subsequence (ξ j))
  have hs := hb.1
  have hδj' : max (ε (L.subsequence (ξ j))) (D (L.subsequence (ξ j)))⁻¹ <
      min (splittingExtensionThreshold (Module.finrank ℝ E) Y A η' ℓ β ζ) 1 := hδj
  set δ' := max (ε (L.subsequence (ξ j))) (D (L.subsequence (ξ j)))⁻¹ with hδ'def
  have hεpos := h.tolerance_pos (L.subsequence (ξ j))
  have hδ'pos : 0 < δ' := lt_of_lt_of_le hεpos (le_max_left _ _)
  have hδ'1 : δ' < 1 := hδj'.trans_le (min_le_right _ _)
  have hδ'θ : δ' ≤ splittingExtensionThreshold (Module.finrank ℝ E) Y A η' ℓ β ζ :=
    hδj'.le.trans (min_le_left _ _)
  have hDpos : 0 < D (L.subsequence (ξ j)) := by linarith
  have hδ'inv : δ'⁻¹ ≤ D (L.subsequence (ξ j)) :=
    (inv_le_comm₀ hδ'pos hDpos).mpr (le_max_right _ _)
  have h₀ : (X (L.subsequence (ξ j))).time ∈
      Icc (X (L.subsequence (ξ j))).kernelStart (X (L.subsequence (ξ j))).time :=
    ⟨by linarith, le_rfl⟩
  have h₁ : (X (L.subsequence (ξ j))).time + s ∈
      Icc (X (L.subsequence (ξ j))).kernelStart (X (L.subsequence (ξ j))).time :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ha : (X (L.subsequence (ξ j))).kernelStart ≤
      splittingStart (X (L.subsequence (ξ j))).time δ' 1 := by
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hy := (h.split (L.subsequence (ξ j))).mono hεpos
    (le_max_left (ε (L.subsequence (ξ j))) (D (L.subsequence (ξ j)))⁻¹)
  have hss := (h.selfsimilar (L.subsequence (ξ j))).mono (le_max_left _ _) hδ'1
  have hst := ((isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).mp
    (h.static (L.subsequence (ξ j)))).mono (le_max_left _ _) hδ'1
  have hτrange : τ ∈ Icc (ζ * (ℓ * 1) ^ 2)
      ((ℓ * 1) ^ 2 / (8 * (Module.finrank ℝ E : ℝ))) := by
    rw [mul_one]
    refine ⟨?_, hτle⟩
    rw [hζdef, div_mul_cancel₀ _ hℓsq.ne']
  have hanchor : -Y ≤ pointedNashEntropy (X (L.subsequence (ξ j))).data.S.base.metric
      (X (L.subsequence (ξ j))).kernel ((X (L.subsequence (ξ j))).time - 1 ^ 2)
      (X (L.subsequence (ξ j))).time (X (L.subsequence (ξ j))).data.basepoint := by
    rw [one_pow]
    exact h.entropy _
  have hbefore : (X (L.subsequence (ξ j))).time + s ≤
      (X (L.subsequence (ξ j))).time - η' * 1 ^ 2 := by
    rw [one_pow, mul_one]
    linarith [hs.2]
  have key := IsStrongSplittingMap.exists_strongSplittingMap_succ_of_almostRadial
    (p₀ := ((X (L.subsequence (ξ j))).data.basepoint, ⟨_, h₀⟩))
    (p₁ := (x, ⟨_, h₁⟩)) (A := A) (τ := τ)
    hy hss hst (X (L.subsequence (ξ j))).data.isSolution (X (L.subsequence (ξ j))).isKernel
    ((X (L.subsequence (ξ j))).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
      (h.regular _))
    ha (fun u hu => h.regular _ ⟨hu.1.le, hu.2.le⟩)
    hη'0 hβ le_rfl hℓ hζ hδ'θ hanchor hbefore hτrange
  obtain ⟨v, hv⟩ := key (by rw [mul_one]; exact hAj x s hb h₀ h₁)
    (by rw [mul_one]; exact hτj x s hb)
  unfold IsStronglySplit
  rw [hidx]
  exact ⟨v, hv.mono hη'0 hη'η⟩

end RicciFlow.Bamler.Structure

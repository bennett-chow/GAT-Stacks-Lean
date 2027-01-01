/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudo
import RicciFlow.Bamler.Structure.SelfsimilarForward
import RicciFlow.Bamler.Structure.OriginalRowUnitRescaling
import RicciFlow.Bamler.Structure.UnitOutwardScaleTests
import RicciFlow.Bamler.Structure.Prop173FactorTenScaling

/-! # The blow-down child, subsequence form, over `Lem_weak_bckwds_pseudo`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`,
lines 7154–7160. The assembly of `CentredBlowDownSubseqEntropyStatement` from

* `LemWeakBckwdsPseudoStatement` (line 7164, frozen, owned by Lane C);
* `isAlmostSelfsimilar_of_nash_drop`, the proved forward direction of
  `Prop_NN_almost_constant_selfsimilar`, applied to the rescaled rows;
* one named child, `CentredBlowDownChartsStatement`: the `𝔽`-limit argument of lines
  7101–7148 gives, along a subsequence, a range of scales `1 ≤ ρ ≤ R i`, `R i → ∞`, at
  which the rows are Cheeger–Gromov close to `ℝ⁴` with the splitting coordinates close to
  the last two coordinate projections (line 7154, metric part).

The steps:

* `centredBlowDownRow`: the actual row, re-based at the regular pole `(zᵢ, T)` on the
  window `[T - δ⁻¹, T]` and parabolically rescaled by `c = ρ⁻²` (pole time `0`).
* Entropy scaling, `centredBlowDownRow_entropy`: `𝒩'(τ) = 𝒩(ρ² τ)`.
* Static and splitting at the larger scale `ρ` come from scale one when `δ ρ² ≤ η`
  (`IsAlmostStatic.scaleNormalized_enlarge_unit_radius`,
  `IsStrongSplittingMap.enlarge_unit_radius`), then rescale to unit scale.
* Selfsimilarity at `ρ`: monotonicity bounds `-A ≤ 𝒩(τ) ≤ 0` for `τ ≤ δ⁻¹`; pigeonhole
  over a geometric ladder of scales gives a small Nash drop (`exists_blowDown_scales`), and
  `isAlmostSelfsimilar_of_nash_drop` on the rescaled row turns it into selfsimilarity.
* `Lem_weak_bckwds_pseudo` on the rescaled rows gives `𝒩(ρᵢ²) → 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ### Real-variable selection of the blow-down scales -/

/-- **Pigeonhole for a bounded drop.** If `u 0 ≤ 0`, `-A ≤ u N` and `A < N θ`, some step
drops by at most `θ`. -/
theorem exists_small_drop_of_bounded (u : ℕ → ℝ) {θ A : ℝ} {N : ℕ} (hN : A < N * θ)
    (h0 : u 0 ≤ 0) (hA : -A ≤ u N) : ∃ j < N, u j - θ ≤ u (j + 1) := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have key : ∀ m ≤ N, u m ≤ u 0 - m * θ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := hcon m (by omega)
      have h2 := ih (by omega)
      push_cast
      linarith
  have := key N le_rfl
  linarith

/-- **Diagonal index.** If `P k i` holds eventually in `i` for every `k`, there is
`κ i → ∞` with `P (κ i) i` eventually. -/
theorem exists_diagonal_index (P : ℕ → ℕ → Prop) (h : ∀ k, ∀ᶠ i in atTop, P k i) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ ∀ᶠ i in atTop, P (κ i) i := by
  classical
  let S : ℕ → Finset ℕ := fun i => (Finset.range (i + 1)).filter (fun k => P k i)
  have hmem : ∀ k, ∀ᶠ i in atTop, k ∈ S i := by
    intro k
    filter_upwards [h k, eventually_ge_atTop k] with i hi hk
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hi⟩
  refine ⟨fun i => (S i).sup id, tendsto_atTop.2 fun k => ?_, ?_⟩
  · filter_upwards [hmem k] with i hi
    exact Finset.le_sup (f := id) hi
  · filter_upwards [hmem 0] with i hi
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup (S i) ⟨0, hi⟩ id
    rw [hmeq]
    simp only [S, Finset.mem_filter] at hm
    exact hm.2

/-- **Selection of the blow-down scales.** Let `-A ≤ f i τ ≤ 0` for `0 < τ ≤ δᵢ⁻¹`, with
`δᵢ → 0` and `Rᵢ → ∞`, and let `Θ ε > 0` for `ε > 0`. There are scales `1 ≤ ρᵢ ≤ Rᵢ`,
`ρᵢ → ∞`, tolerances `εᵢ ∈ (0, 1)`, `εᵢ → 0`, and drops `0 < θᵢ ≤ min (Θ εᵢ) 1` such that
eventually `δᵢ ρᵢ² ≤ εᵢ`, `θᵢ⁻¹ ρᵢ² ≤ δᵢ⁻¹` and `f i (θᵢ ρᵢ²) - θᵢ ≤ f i (θᵢ⁻¹ ρᵢ²)`. -/
theorem exists_blowDown_scales (f : ℕ → ℝ → ℝ) (A : ℝ) (δ R : ℕ → ℝ) (Θ : ℝ → ℝ)
    (hδ : ∀ i, 0 < δ i) (hδ0 : Tendsto δ atTop (𝓝 0)) (hR : Tendsto R atTop atTop)
    (hR1 : ∀ i, 1 ≤ R i) (hΘ : ∀ ε, 0 < ε → 0 < Θ ε)
    (hf : ∀ i τ, 0 < τ → τ ≤ (δ i)⁻¹ → -A ≤ f i τ ∧ f i τ ≤ 0) :
    ∃ ρ ε θ : ℕ → ℝ, (∀ i, 1 ≤ ρ i ∧ ρ i ≤ R i) ∧ Tendsto ρ atTop atTop ∧
      Tendsto ε atTop (𝓝 0) ∧
      (∀ i, ε i ∈ Ioo 0 1 ∧ 0 < θ i ∧ θ i ≤ Θ (ε i) ∧ θ i ≤ 1) ∧
      ∀ᶠ i in atTop, δ i * ρ i ^ 2 ≤ ε i ∧ (θ i)⁻¹ * ρ i ^ 2 ≤ (δ i)⁻¹ ∧
        f i (θ i * ρ i ^ 2) - θ i ≤ f i ((θ i)⁻¹ * ρ i ^ 2) := by
  classical
  let εk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  let θk : ℕ → ℝ := fun k => min (Θ (εk k)) 1
  have hεk : ∀ k, εk k ∈ Ioo (0 : ℝ) 1 := by
    intro k
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  have hθk : ∀ k, 0 < θk k := fun k => lt_min (hΘ _ (hεk k).1) one_pos
  have hθk1 : ∀ k, θk k ≤ 1 := fun k => min_le_right _ _
  have hδinv : Tendsto (fun i => (δ i)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hδ0, Eventually.of_forall hδ⟩)
  let G : ℕ → ℕ → ℝ → Prop := fun k i ρ => (k : ℝ) + 1 ≤ ρ ∧ ρ ≤ R i ∧
    δ i * ρ ^ 2 ≤ εk k ∧ (θk k)⁻¹ * ρ ^ 2 ≤ (δ i)⁻¹ ∧
    f i (θk k * ρ ^ 2) - θk k ≤ f i ((θk k)⁻¹ * ρ ^ 2)
  have hG : ∀ k, ∀ᶠ i in atTop, ∃ ρ, G k i ρ := by
    intro k
    have hθ := hθk k
    have hθ1 := hθk1 k
    have hq : 1 ≤ (θk k)⁻¹ := (one_le_inv₀ hθ).mpr hθ1
    have hθq : θk k ≤ (θk k)⁻¹ := hθ1.trans hq
    let N : ℕ := ⌈A / θk k⌉₊ + 1
    have hN : A < N * θk k := by
      have h1 : A / θk k ≤ ⌈A / θk k⌉₊ := Nat.le_ceil _
      have h2 : A ≤ ⌈A / θk k⌉₊ * θk k := (div_le_iff₀ hθ).mp h1
      simp only [N]
      push_cast
      linarith
    let ρj : ℕ → ℝ := fun j => ((k : ℝ) + 1) * (θk k)⁻¹ ^ j
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hρpos : ∀ j, 0 < ρj j := fun j => by positivity
    have hρmono : ∀ j ≤ N, ρj j ≤ ρj N := fun j hj =>
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hj) hk1.le
    have hρlow : ∀ j, (k : ℝ) + 1 ≤ ρj j := fun j => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hq (n := j)) hk1.le
    have hstep : ∀ j, θk k * ρj (j + 1) ^ 2 = (θk k)⁻¹ * ρj j ^ 2 := by
      intro j
      simp only [ρj, pow_succ]
      field_simp
    have hM : 0 < ρj N ^ 2 := pow_pos (hρpos N) 2
    filter_upwards [hR.eventually_ge_atTop (ρj N),
      hδinv.eventually_ge_atTop ((θk k)⁻¹ * ρj N ^ 2),
      hδ0.eventually (gt_mem_nhds (div_pos (hεk k).1 hM))] with i hiR hiδ hiε
    have hiε' : δ i * ρj N ^ 2 ≤ εk k := ((lt_div_iff₀ hM).mp hiε).le
    have hsq : ∀ j ≤ N, ρj j ^ 2 ≤ ρj N ^ 2 := fun j hj =>
      pow_le_pow_left₀ (hρpos j).le (hρmono j hj) 2
    have hτ : ∀ j ≤ N, 0 < θk k * ρj j ^ 2 ∧ θk k * ρj j ^ 2 ≤ (δ i)⁻¹ := by
      intro j hj
      refine ⟨by have := hρpos j; positivity, ?_⟩
      calc θk k * ρj j ^ 2 ≤ (θk k)⁻¹ * ρj N ^ 2 :=
            mul_le_mul hθq (hsq j hj) (sq_nonneg _) (by positivity)
        _ ≤ (δ i)⁻¹ := hiδ
    obtain ⟨j, hjN, hj⟩ := exists_small_drop_of_bounded
      (fun j => f i (θk k * ρj j ^ 2)) hN (hf i _ (hτ 0 (Nat.zero_le _)).1
        (hτ 0 (Nat.zero_le _)).2).2 (hf i _ (hτ N le_rfl).1 (hτ N le_rfl).2).1
    refine ⟨ρj j, hρlow j, (hρmono j hjN.le).trans hiR, ?_, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (hsq j hjN.le) (hδ i).le).trans hiε'
    · exact (mul_le_mul_of_nonneg_left (hsq j hjN.le) (inv_nonneg.mpr hθ.le)).trans hiδ
    · simpa only [hstep j] using hj
  obtain ⟨κ, hκ, hκP⟩ := exists_diagonal_index (fun k i => ∃ ρ, G k i ρ) hG
  refine ⟨fun i => if h : ∃ ρ, G (κ i) i ρ then h.choose else 1, fun i => εk (κ i),
    fun i => θk (κ i), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h : ∃ ρ, G (κ i) i ρ
    · simp only [dite_eq_left h]
      have hs := h.choose_spec
      have hk : (0 : ℝ) ≤ κ i := (κ i).cast_nonneg
      exact ⟨by linarith [hs.1], hs.2.1⟩
    · simp only [dite_eq_right h]
      exact ⟨le_rfl, hR1 i⟩
  · have hlow : Tendsto (fun i => (κ i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hκ)
    refine tendsto_atTop_mono' atTop ?_ hlow
    filter_upwards [hκP] with i hi
    simp only [dite_eq_left hi]
    exact hi.choose_spec.1
  · have hden : Tendsto (fun i => (κ i : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp hκ)
    exact tendsto_const_nhds.div_atTop hden
  · intro i
    exact ⟨hεk (κ i), hθk (κ i), min_le_left _ _, hθk1 (κ i)⟩
  · filter_upwards [hκP] with i hi
    simp only [dite_eq_left hi]
    exact hi.choose_spec.2.2

/-! ### Heat equation of the rescaled coordinates -/

section Heat
variable {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pole shift and a constant matrix preserve smoothness and the heat equation on `J`. -/
theorem poleShifted_linearAction_smooth_heat (g : ℝ → SmoothRiemannianMetric I M)
    (J : Set ℝ) {k : ℕ} (y : Fin k → ℝ → M → ℝ) (B : Matrix (Fin k) (Fin k) ℝ) (t₀ : ℝ)
    (q : M)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i)) (J ×ˢ univ))
    (hheat : ∀ i t, t ∈ J → ∀ x,
      HasDerivWithinAt (fun s => y i s x) (sliceLaplacian g t (y i t) x) J t) :
    (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (splittingLinearAction B (poleShiftedCoordinates y t₀ q) i))
      (J ×ˢ univ)) ∧
    (∀ i t, t ∈ J → ∀ x,
      HasDerivWithinAt (fun s => splittingLinearAction B (poleShiftedCoordinates y t₀ q) i s x)
        (sliceLaplacian g t (splittingLinearAction B (poleShiftedCoordinates y t₀ q) i t) x)
        J t) := by
  apply splittingLinearAction_smooth_heatWithin g J k _ B
  · intro i
    exact (hy i).sub contMDiffOn_const
  · intro i t ht x
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (y i t) :=
      (hy i).comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun z => ⟨ht, mem_univ z⟩)
    have h := (hheat i t ht x).sub_const (y i t₀ q)
    apply h.congr_deriv
    exact (DifferentialGeometry.Geometry.Operator.laplacian_sub_const _ (g t) (y i t₀ q)
      (fun _ => hs.mdifferentiableAt (by simp)) x).symm

/-- Parabolic rescaling `c`, about `t₀`, of coordinates solving the heat equation on
`[a, b]`: they are smooth and solve the heat equation of the rescaled metric on
`[c (a - t₀), c (b - t₀)]`, endpoints included. -/
theorem rescaledCoordinates_smooth_heat_Icc (g : ℝ → SmoothRiemannianMetric I M)
    {a b c : ℝ} (hc : 0 < c) (t₀ : ℝ) (hab : a < b) {k : ℕ} (y : Fin k → ℝ → M → ℝ)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i))
      (Icc a b ×ˢ univ))
    (hheat : ∀ i t, t ∈ Icc a b → ∀ x,
      HasDerivWithinAt (fun s => y i s x) (sliceLaplacian g t (y i t) x) (Icc a b) t) :
    (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (rescaledSplittingCoordinates c t₀ y i))
      (Icc (c * (a - t₀)) (c * (b - t₀)) ×ˢ univ)) ∧
    (∀ i t, t ∈ Icc (c * (a - t₀)) (c * (b - t₀)) → ∀ x,
      HasDerivWithinAt (fun s => rescaledSplittingCoordinates c t₀ y i s x)
        (sliceLaplacian (rescaledMetricFamily g c hc t₀) t
          (rescaledSplittingCoordinates c t₀ y i t) x)
        (Icc (c * (a - t₀)) (c * (b - t₀))) t) := by
  let A := Icc a b
  let B := Icc (c * (a - t₀)) (c * (b - t₀))
  have hmaps : MapsTo (fun t : ℝ => t₀ + t / c) B A := by
    intro t ht
    have e1 : c * (a - t₀) = (a - t₀) * c := mul_comm _ _
    have e2 : c * (b - t₀) = (b - t₀) * c := mul_comm _ _
    have h1 : a - t₀ ≤ t / c := (le_div_iff₀ hc).mpr (by linarith [ht.1])
    have h2 : t / c ≤ b - t₀ := (div_le_iff₀ hc).mpr (by linarith [ht.2])
    exact ⟨by linarith, by linarith⟩
  have hA : UniqueDiffOn ℝ A := uniqueDiffOn_Icc hab
  have hB : UniqueDiffOn ℝ B := uniqueDiffOn_Icc (mul_lt_mul_of_pos_left (by linarith) hc)
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun z : ℝ × M => (t₀ + z.1 / c, z.2)) := by
    have hh : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun z : ℝ × M => (t₀ + z.1 * c⁻¹, z.2)) :=
      (contMDiff_const.add (contMDiff_fst.mul contMDiff_const)).prodMk contMDiff_snd
    simpa only [div_eq_mul_inv] using hh
  have hsmooth : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (rescaledSplittingCoordinates c t₀ y i)) (B ×ˢ univ) := by
    intro i
    apply contMDiffOn_const.mul ((hy i).comp hψ.contMDiffOn ?_)
    intro z hz
    exact ⟨hmaps hz.1, mem_univ _⟩
  refine ⟨hsmooth, ?_⟩
  intro i t ht x
  have hat := hmaps ht
  have hold := hheat i (t₀ + t / c) hat x
  have hnew : DifferentiableWithinAt ℝ
      (fun s => rescaledSplittingCoordinates c t₀ y i s x) B t := by
    have hh : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞
        (fun s => rescaledSplittingCoordinates c t₀ y i s x) B :=
      (hsmooth i).comp (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun _ hh => ⟨hh, mem_univ x⟩)
    exact hh.contDiffOn.differentiableOn (by simp) _ ht
  apply hnew.hasDerivWithinAt.congr_deriv
  have hslice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (y i (t₀ + t / c)) :=
    (hy i).comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun z => ⟨hat, mem_univ z⟩)
  have he := heat_residualWithin_rescaled (g (t₀ + t / c)) (y i) hc t₀
    (Real.sqrt c) t x (hB t ht) hmaps (hslice.of_le (by simp)) hold.differentiableWithinAt
  have hzero : derivWithin (fun s => y i s x) A (t₀ + t / c) -
      sliceLaplacian g (t₀ + t / c) (y i (t₀ + t / c)) x = 0 := by
    rw [hold.derivWithin (hA _ hat), sub_self]
  have hh : derivWithin (fun s => rescaledSplittingCoordinates c t₀ y i s x) B t -
      sliceLaplacian (rescaledMetricFamily g c hc t₀) t
        (rescaledSplittingCoordinates c t₀ y i t) x = 0 := by
    exact he.trans ((congrArg (fun v : ℝ => (Real.sqrt c / c) * v) hzero).trans
      (mul_zero _))
  exact sub_eq_zero.mp hh

end Heat

/-! ### The rescaled rows -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Dimension four is positive. -/
theorem neZero_finrank_of_eq_four (hdim : Module.finrank ℝ E = 4) :
    NeZero (Module.finrank ℝ E) :=
  ⟨by omega⟩

/-- The unit splitting window starts before its pole. -/
theorem splittingStart_unit_lt {T δ : ℝ} (hδ : 0 < δ) : splittingStart T δ 1 < T := by
  simp only [splittingStart, one_pow, mul_one]
  linarith [inv_pos.mpr hδ]

/-- The backward unit window inside the regular window up to `T + 100`. -/
theorem blowDown_window {X : ClosedUnitRicciSource.{u} E} {T δ : ℝ}
    (hJ : Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular) :
    Icc (splittingStart T δ 1) T ⊆ X.domain.regular :=
  (Icc_subset_Icc le_rfl (by linarith)).trans hJ

/-- The pole time `T` is a carrier time. -/
theorem blowDown_mem_carrier {X : ClosedUnitRicciSource.{u} E} {T δ : ℝ} (hδ : 0 < δ)
    (hJ : Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular) : T ∈ X.domain.carrier :=
  X.domain.regular_subset (hJ ⟨(splittingStart_unit_lt hδ).le, by linarith⟩)

/-- **The rescaled row.** The actual row `X`, re-based at the regular pole time `T` with
kernel slab `[T - δ⁻¹, T]` (`ClosedUnitRicciSource.atRegularPole`; the kernel agrees with
the supplied one there), then parabolically rescaled by `c = ρ⁻²` about `T`
(`ClosedUnitRicciSource.parabolicAtPole`). Pole time `0`, kernel start `-ρ⁻² δ⁻¹`; the
manifold is unchanged. -/
def centredBlowDownRow (X : ClosedUnitRicciSource.{u} E) (hn : NeZero (Module.finrank ℝ E))
    (T δ : ℝ) (hδ : 0 < δ) (hJ : Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular)
    (ρ : ℝ) (hρ : 0 < ρ) : ClosedUnitRicciSource.{u} E :=
  letI := hn
  (X.atRegularPole (splittingStart T δ 1) T (splittingStart_unit_lt hδ)
      (blowDown_window hJ)).parabolicAtPole (ρ ^ 2)⁻¹ (inv_pos.mpr (pow_pos hρ 2))
    (blowDown_mem_carrier hδ hJ) (splittingStart_unit_lt hδ)
    (X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular (blowDown_window hJ))

/-- The rescaled splitting coordinates: the pole-shifted, matrix-transformed coordinates,
rescaled by `c = ρ⁻²` about `T` (so multiplied by `ρ⁻¹`). -/
def centredBlowDownCoordinates {M : Type*} {k : ℕ} (y : Fin k → ℝ → M → ℝ)
    (B : Matrix (Fin k) (Fin k) ℝ) (T : ℝ) (q : M) (ρ : ℝ) : Fin k → ℝ → M → ℝ :=
  rescaledSplittingCoordinates (ρ ^ 2)⁻¹ T (splittingLinearAction B (poleShiftedCoordinates y T q))

section RowFacts
variable (X : ClosedUnitRicciSource.{u} E) (hn : NeZero (Module.finrank ℝ E)) (T δ : ℝ)
  (hδ : 0 < δ) (hJ : Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular)
  (ρ : ℝ) (hρ : 0 < ρ)

/-- Kernel start of the rescaled row: `-ρ⁻² δ⁻¹`. -/
theorem centredBlowDownRow_kernelStart :
    (centredBlowDownRow X hn T δ hδ hJ ρ hρ).kernelStart = 0 - (ρ ^ 2)⁻¹ * δ⁻¹ := by
  change (ρ ^ 2)⁻¹ * (splittingStart T δ 1 - T) = _
  simp only [splittingStart, one_pow, mul_one]
  ring

/-- The whole kernel slab `[-ρ⁻² δ⁻¹, 0]` of the rescaled row is regular. -/
theorem centredBlowDownRow_regular :
    Icc (0 - (ρ ^ 2)⁻¹ * δ⁻¹) 0 ⊆ (centredBlowDownRow X hn T δ hδ hJ ρ hρ).domain.regular := by
  let _ := hn
  have h := ClosedUnitRicciSource.parabolicAtPole_regular_slab
    (X.atRegularPole (splittingStart T δ 1) T (splittingStart_unit_lt hδ) (blowDown_window hJ))
    (ρ ^ 2)⁻¹ (inv_pos.mpr (pow_pos hρ 2)) (blowDown_mem_carrier hδ hJ)
    (splittingStart_unit_lt hδ)
    (X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular (blowDown_window hJ))
    (blowDown_window hJ)
  rw [← centredBlowDownRow_kernelStart X hn T δ hδ hJ ρ hρ]
  exact h

/-- **Entropy scaling.** `𝒩'_{x,0}(τ) = 𝒩_{x,T}(ρ² τ)` for `0 < ρ² τ ≤ δ⁻¹`. -/
theorem centredBlowDownRow_entropy (hk : X.kernelStart ≤ splittingStart T δ 1)
    (hT : T ≤ X.time) (x : X.data.M) {τ : ℝ} (hτ : 0 < τ) (hτδ : ρ ^ 2 * τ ≤ δ⁻¹) :
    pointedNashEntropy (centredBlowDownRow X hn T δ hδ hJ ρ hρ).data.S.base.metric
        (centredBlowDownRow X hn T δ hδ hJ ρ hρ).kernel (0 - τ) 0 x =
      pointedNashEntropy X.data.S.base.metric X.kernel (T - ρ ^ 2 * τ) T x := by
  let _ := hn
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  have hc : 0 < (ρ ^ 2)⁻¹ := inv_pos.mpr hρ2
  have has : splittingStart T δ 1 ≤ T - ρ ^ 2 * τ := by
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hst : T - ρ ^ 2 * τ < T := by
    have := mul_pos hρ2 hτ
    linarith
  have he := pointedNashEntropy_parabolic_rescale
    (X.atRegularPole (splittingStart T δ 1) T (splittingStart_unit_lt hδ)
      (blowDown_window hJ)).isKernel has hst le_rfl (ρ ^ 2)⁻¹ hc T x
  have h1 : (ρ ^ 2)⁻¹ * (T - ρ ^ 2 * τ - T) = 0 - τ := by
    calc (ρ ^ 2)⁻¹ * (T - ρ ^ 2 * τ - T) = -((ρ ^ 2)⁻¹ * ρ ^ 2) * τ := by ring
      _ = 0 - τ := by rw [inv_mul_cancel₀ hρ2.ne']; ring
  rw [h1, sub_self, mul_zero] at he
  refine he.trans (pointedNashEntropy_eq_of_kernel_row_eq _ fun y' => ?_)
  exact X.atRegularPole_kernel_eq _ T _ _ hk hT has hst le_rfl x y'

/-- **Staticity at the blow-down scale.** Unit staticity at `(δ, 1)` gives staticity of
the rescaled row at `(η, 1)` when `1 ≤ ρ`, `δ ρ² ≤ η < 1`. -/
theorem centredBlowDownRow_static (hk : X.kernelStart ≤ splittingStart T δ 1)
    (hT : T ≤ X.time) (hρ1 : 1 ≤ ρ) {η : ℝ} (hη1 : η < 1) (hbud : δ * ρ ^ 2 ≤ η)
    (q : X.data.M) (h : IsScaleNormalizedAlmostStatic X.data.S X.kernel T δ 1 q) :
    IsScaleNormalizedAlmostStatic (centredBlowDownRow X hn T δ hδ hJ ρ hρ).data.S
      (centredBlowDownRow X hn T δ hδ hJ ρ hρ).kernel 0 η 1 q := by
  let _ := hn
  have hc : 0 < (ρ ^ 2)⁻¹ := inv_pos.mpr (pow_pos hρ 2)
  have h1 := ((isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).mp h
    ).scaleNormalized_enlarge_unit_radius hη1 hρ1 hbud
  obtain ⟨_, _, hsub⟩ := unit_outward_splitting_band_bounds (T := T) hδ h1.epsilon_pos hρ1 hbud
  have hend := (splitting_time_order (T := T) h.epsilon_pos h.epsilon_lt_one one_pos).2
  have h2 := h1.of_conjugateKernelMeasure_eq (M := X.data.M)
    (L := (X.atRegularPole (splittingStart T δ 1) T
      (splittingStart_unit_lt hδ) (blowDown_window hJ)).kernel) (fun t ht =>
    (X.atRegularPole_conjugateKernelMeasure_eq _ T _ _ hk hT (hsub ht).1
      ((hsub ht).2.trans_lt hend) q).symm)
  have h3 := h2.rescaled hc T (blowDown_mem_carrier hδ hJ)
  rw [sub_self, mul_zero, sqrt_unitScale_mul hρ (inv_mul_cancel₀ (pow_pos hρ 2).ne') ρ,
    div_self hρ.ne'] at h3
  exact h3

/-- **Splitting at the blow-down scale.** A unit strong `(δ, 1)`-splitting map gives a
strong `(η, 1)`-splitting map of the rescaled row, with the rescaled coordinates, when
`1 ≤ ρ`, `δ ρ² ≤ η < 1`. -/
theorem centredBlowDownRow_split (hk : X.kernelStart ≤ splittingStart T δ 1)
    (hT : T ≤ X.time) (hρ1 : 1 ≤ ρ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hbud : δ * ρ ^ 2 ≤ η) (q : X.data.M) {k : ℕ} (y : Fin k → ℝ → X.data.M → ℝ)
    (h : IsStrongSplittingMap X.data.S.base.metric X.kernel T δ 1 q y) :
    IsStrongSplittingMap (centredBlowDownRow X hn T δ hδ hJ ρ hρ).data.S.base.metric
      (centredBlowDownRow X hn T δ hδ hJ ρ hρ).kernel 0 η 1 q
      (rescaledSplittingCoordinates (ρ ^ 2)⁻¹ T y) := by
  let _ := hn
  have hc : 0 < (ρ ^ 2)⁻¹ := inv_pos.mpr (pow_pos hρ 2)
  have h1 := h.enlarge_unit_radius hδ hη0 hρ1 hbud
  obtain ⟨hδη, _, hsub⟩ := unit_outward_splitting_band_bounds (T := T) hδ hη0 hρ1 hbud
  have hend := (splitting_time_order (T := T) hδ (hδη.trans_lt hη1) one_pos).2
  have h2 := h1.of_conjugateKernelMeasure_eq (M := X.data.M)
    (L := (X.atRegularPole (splittingStart T δ 1) T
      (splittingStart_unit_lt hδ) (blowDown_window hJ)).kernel) (fun t ht =>
    (X.atRegularPole_conjugateKernelMeasure_eq _ T _ _ hk hT (hsub ht).1
      ((hsub ht).2.trans_lt hend) q).symm)
  have h3 := h2.unitRescaled hc hρ (inv_mul_cancel₀ (pow_pos hρ 2).ne') ⟨hη0, hη1⟩ hρ
  rw [div_self hρ.ne'] at h3
  exact h3

/-- **Selfsimilarity at the blow-down scale** (forward `Prop_NN_almost_constant_selfsimilar`,
`isAlmostSelfsimilar_of_nash_drop`, on the rescaled row). A Nash drop of at most `θ`
between the scales `θ ρ²` and `θ⁻¹ ρ² ≤ δ⁻¹`, with `θ` below the threshold, makes the
rescaled row `(ε, 1)`-selfsimilar. -/
theorem centredBlowDownRow_selfsimilar (hk : X.kernelStart ≤ splittingStart T δ 1)
    (hT : T ≤ X.time) {θ ε Y : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : θ ≤ nashSelfsimilarThreshold (Module.finrank ℝ E) Y ε)
    (hθδ : θ⁻¹ * ρ ^ 2 ≤ δ⁻¹) (q : X.data.M)
    (hanchor : -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (T - ρ ^ 2) T q)
    (hdrop : pointedNashEntropy X.data.S.base.metric X.kernel (T - θ * ρ ^ 2) T q - θ ≤
      pointedNashEntropy X.data.S.base.metric X.kernel (T - θ⁻¹ * ρ ^ 2) T q) :
    IsAlmostSelfsimilar (centredBlowDownRow X hn T δ hδ hJ ρ hρ).data.S
      (centredBlowDownRow X hn T δ hδ hJ ρ hρ).kernel 0 ε 1 q := by
  let _ := hn
  have hks := centredBlowDownRow_kernelStart X hn T δ hδ hJ ρ hρ
  have hslab : Icc (centredBlowDownRow X hn T δ hδ hJ ρ hρ).kernelStart 0 ⊆
      (centredBlowDownRow X hn T δ hδ hJ ρ hρ).domain.regular := by
    rw [hks]
    exact centredBlowDownRow_regular X hn T δ hδ hJ ρ hρ
  have hg := ((centredBlowDownRow X hn T δ hδ hJ ρ hρ).data.isSolution.smoothMetric
    ).locallySmoothOn_of_subset_regular hslab
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  have hθinv : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ).mpr hθ1
  have hρδ : ρ ^ 2 ≤ δ⁻¹ := le_trans (le_mul_of_one_le_left hρ2.le hθinv) hθδ
  have e1 := centredBlowDownRow_entropy X hn T δ hδ hJ ρ hρ hk hT q (τ := 1 ^ 2) (by norm_num)
    (by rw [one_pow, mul_one]; exact hρδ)
  have e2 := centredBlowDownRow_entropy X hn T δ hδ hJ ρ hρ hk hT q (τ := θ * 1 ^ 2)
    (by rw [one_pow, mul_one]; exact hθ)
    (by rw [one_pow, mul_one]; exact (mul_le_of_le_one_right hρ2.le hθ1).trans hρδ)
  have e3 := centredBlowDownRow_entropy X hn T δ hδ hJ ρ hρ hk hT q (τ := θ⁻¹ * 1 ^ 2)
    (by rw [one_pow, mul_one]; exact inv_pos.mpr hθ)
    (by rw [one_pow, mul_one, mul_comm]; exact hθδ)
  have r1 : pointedNashEntropy X.data.S.base.metric X.kernel (T - ρ ^ 2 * 1 ^ 2) T q =
      pointedNashEntropy X.data.S.base.metric X.kernel (T - ρ ^ 2) T q := by
    rw [one_pow, mul_one]
  have r2 : pointedNashEntropy X.data.S.base.metric X.kernel (T - ρ ^ 2 * (θ * 1 ^ 2)) T q =
      pointedNashEntropy X.data.S.base.metric X.kernel (T - θ * ρ ^ 2) T q := by
    rw [one_pow, mul_one, mul_comm]
  have r3 : pointedNashEntropy X.data.S.base.metric X.kernel (T - ρ ^ 2 * (θ⁻¹ * 1 ^ 2)) T q =
      pointedNashEntropy X.data.S.base.metric X.kernel (T - θ⁻¹ * ρ ^ 2) T q := by
    rw [one_pow, mul_one, mul_comm]
  refine isAlmostSelfsimilar_of_nash_drop (centredBlowDownRow X hn T δ hδ hJ ρ hρ).data.S
    (centredBlowDownRow X hn T δ hδ hJ ρ hρ).data.isSolution
    (centredBlowDownRow X hn T δ hδ hJ ρ hρ).isKernel hg le_rfl
    (Ioo_subset_Icc_self.trans hslab)
    (hslab.trans (centredBlowDownRow X hn T δ hδ hJ ρ hρ).domain.regular_subset) ?_ hθ hε
    one_pos hsmall q ?_ ?_
  · rw [hks]
    change 0 - (ρ ^ 2)⁻¹ * δ⁻¹ ≤ splittingStart 0 θ 1
    have hle : θ⁻¹ ≤ (ρ ^ 2)⁻¹ * δ⁻¹ := by
      calc θ⁻¹ = (ρ ^ 2)⁻¹ * (θ⁻¹ * ρ ^ 2) := by
            rw [mul_comm θ⁻¹, ← mul_assoc, inv_mul_cancel₀ hρ2.ne', one_mul]
        _ ≤ (ρ ^ 2)⁻¹ * δ⁻¹ := mul_le_mul_of_nonneg_left hθδ (inv_nonneg.mpr hρ2.le)
    simp only [splittingStart, one_pow, mul_one]
    linarith
  · exact hanchor.trans_eq (r1.symm.trans e1.symm)
  · have hd := hdrop
    rw [← r2, ← r3, ← e2, ← e3] at hd
    exact hd

/-- **Smoothness and heat equation of the rescaled coordinates** on the rescaled window
`[-ρ⁻² δ⁻¹, 0]`, from those of the original coordinates on `[T - δ⁻¹, T + 1]`. -/
theorem centredBlowDownRow_coordinates {k : ℕ} (y : Fin k → ℝ → X.data.M → ℝ)
    (B : Matrix (Fin k) (Fin k) ℝ) (q : X.data.M)
    (hy : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y j))
      (Icc (splittingStart T δ 1) (T + 1) ×ˢ univ))
    (hheat : ∀ j, ∀ s ∈ Icc (splittingStart T δ 1) (T + 1), ∀ x,
      HasDerivWithinAt (fun s => y j s x) (sliceLaplacian X.data.S.base.metric s (y j s) x)
        (Icc (splittingStart T δ 1) (T + 1)) s) :
    (∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (centredBlowDownCoordinates y B T q ρ j))
      (Icc (0 - (ρ ^ 2)⁻¹ * δ⁻¹) 0 ×ˢ univ)) ∧
    (∀ j, ∀ s ∈ Icc (0 - (ρ ^ 2)⁻¹ * δ⁻¹) 0, ∀ x,
      HasDerivWithinAt (fun s => centredBlowDownCoordinates y B T q ρ j s x)
        (sliceLaplacian (centredBlowDownRow X hn T δ hδ hJ ρ hρ).data.S.base.metric s
          (centredBlowDownCoordinates y B T q ρ j s) x)
        (Icc (0 - (ρ ^ 2)⁻¹ * δ⁻¹) 0) s) := by
  have hsub : Icc (splittingStart T δ 1) T ⊆ Icc (splittingStart T δ 1) (T + 1) :=
    Icc_subset_Icc le_rfl (by linarith)
  have hsh := poleShifted_linearAction_smooth_heat X.data.S.base.metric
    (Icc (splittingStart T δ 1) T) y B T q (fun j => (hy j).mono (prod_mono hsub Subset.rfl))
    (fun j t ht x => (hheat j t (hsub ht) x).mono hsub)
  have hr := rescaledCoordinates_smooth_heat_Icc X.data.S.base.metric
    (inv_pos.mpr (pow_pos hρ 2)) T (splittingStart_unit_lt hδ) _ hsh.1 hsh.2
  have e1 : (ρ ^ 2)⁻¹ * (splittingStart T δ 1 - T) = 0 - (ρ ^ 2)⁻¹ * δ⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
    ring
  rw [e1, sub_self, mul_zero] at hr
  exact hr

end RowFacts

/-- Chart convergence passes to the tail `m ↦ m + N`. -/
theorem EuclideanChartsConverge.shift {X : ℕ → ClosedUnitRicciSource.{u} E} {n : ℕ}
    {T : ℕ → ℝ} {p : ∀ i, (X i).data.M} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : EuclideanChartsConverge X n T p U ψ) (N : ℕ) :
    EuclideanChartsConverge (fun m => X (m + N)) n (fun m => T (m + N)) (fun m => p (m + N))
      (fun m => U (m + N)) (fun m => ψ (m + N)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun m => h1 (m + N), fun K hK => (tendsto_add_atTop_nat N).eventually (h2 K hK),
    fun m => h3 (m + N),
    fun K hK m ε hε => (tendsto_add_atTop_nat N).eventually (h4 K hK m ε hε)⟩

/-- Coordinate convergence passes to the tail `m ↦ m + N`. -/
theorem SplitCoordinatesConverge.shift {X : ℕ → ClosedUnitRicciSource.{u} E} {n : ℕ}
    {T : ℕ → ℝ} {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    (h : SplitCoordinatesConverge X n T ψ y) (N : ℕ) :
    SplitCoordinatesConverge (fun m => X (m + N)) n (fun m => T (m + N))
      (fun m => ψ (m + N)) (fun m => y (m + N)) :=
  fun K hK m ε hε => (tendsto_add_atTop_nat N).eventually (h K hK m ε hε)

/-- **The Cheeger–Gromov child** (`Lem_improve_rrm_10`, TeX lines 7101–7154, metric part).
Same hypotheses as `CentredBlowDownSubseqEntropyStatement`. Along a subsequence `φ` there
are `R i → ∞`, `R i ≥ 1`, such that for EVERY choice of scales `1 ≤ ρ i ≤ R i` the rescaled
rows `(Mᵢ, ρᵢ⁻² g(zᵢ), pᵢ)` converge to `(ℝ⁴, 0)` by charts and the rescaled coordinates
`ρᵢ⁻¹ B (y - y(pᵢ, zᵢ))` converge to the last two coordinate projections.

*Why true.* After passing to an `𝔽`-convergent subsequence (line 7106), `(pᵢ, zᵢ) → x∞ ∈ ℛ`
(Claim, lines 7114–7121, from `r_Rm ≥ 1`), the coordinates converge smoothly on `ℛ` to
`y∞`, and the component of `ℛ_{(-3/2,0)}` through `x∞` is the constant flow on `ℝ⁴`
(lines 7134–7148: `Thm_limit_from_strong_splitting`, `Prop_eps_reg_codim_2`,
`Thm_limit_from_static` at `Δ ≤ 2`, the complete flat fiber from the fiber floor,
`HKThmNLC`, pseudolocality). The convergence is smooth on `ℛ`, so the time-`zᵢ` slices
converge to `ℝ⁴` on every compact set, with `y∞` linear (Hessian zero) and orthonormal (the
Gram error tends to `0`), vanishing at `x∞`; rotating the charts makes `y∞` the last two
coordinates. `ℝ⁴` and linear maps are invariant under `x ↦ ρ x`, `y ↦ ρ⁻¹ y`; for each
fixed `R` the convergence is uniform over `ρ ∈ [1, R]` (closeness at scale `ρ` on a ball of
radius `L` is closeness at scale one on the ball of radius `ρ L`), and a diagonal choice
gives `R i → ∞`.

*Refutation check.* Not a restatement of the target: no entropy, selfsimilarity or
staticity appears. The quantifier over all `ρ ≤ R i` is consistent: the constant scale
`ρ ≡ 1` is the plain Cheeger–Gromov convergence at the regular point `x∞`. -/
def CentredBlowDownChartsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (hdim : Module.finrank ℝ E = 4), WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ),
  ∀ (h1 : ∀ i, 0 < δ i), Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  Tendsto D atTop atTop → (∀ i, (B i).det ≠ 0) →
  ∀ (h6 : ∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆
    (X i).domain.regular),
  (∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1) →
  (∀ i, (z i).time + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (z i).time (δ i) 1) (z i).time (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1 (p i)) →
  (∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧ (∀ i, 1 ≤ R i) ∧
      ∀ (ρ : ℕ → ℝ) (hρ : ∀ i, 1 ≤ ρ i), (∀ i, ρ i ≤ R i) →
        ∃ (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
          (ψ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M),
          EuclideanChartsConverge
            (fun i => centredBlowDownRow (X (φ i)) (neZero_finrank_of_eq_four hdim)
              (z (φ i)).time (δ (φ i)) (h1 (φ i)) (h6 (φ i)) (ρ i)
              (one_pos.trans_le (hρ i)))
            4 (fun _ => 0) (fun i => p (φ i)) U ψ ∧
          SplitCoordinatesConverge
            (fun i => centredBlowDownRow (X (φ i)) (neZero_finrank_of_eq_four hdim)
              (z (φ i)).time (δ (φ i)) (h1 (φ i)) (h6 (φ i)) (ρ i)
              (one_pos.trans_le (hρ i)))
            4 (fun _ => 0) ψ
            (fun i => centredBlowDownCoordinates (y (φ i)) (B (φ i)) (z (φ i)).time
              (p (φ i)) (ρ i))

/-- **The blow-down child, subsequence form** (`CentredBlowDownSubseqEntropyStatement`), over
`Lem_weak_bckwds_pseudo` and the Cheeger–Gromov child. Monotonicity gives
`-A ≤ 𝒩(τ) ≤ 0` for `τ ≤ δ⁻¹`; pigeonhole picks scales `ρ ≤ R` with a small Nash drop;
`isAlmostSelfsimilar_of_nash_drop` makes the rescaled rows selfsimilar; staticity and
splitting pass from scale one; `Lem_weak_bckwds_pseudo` gives `𝒩(ρ²) → 0`. -/
theorem centredBlowDownSubseqEntropy_of_children
    (hWeak : LemWeakBckwdsPseudoStatement.{u} E)
    (hCharts : CentredBlowDownChartsStatement.{u} E) :
    CentredBlowDownSubseqEntropyStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have hn : NeZero (Module.finrank ℝ E) := neZero_finrank_of_eq_four hdim
  obtain ⟨φ, hφ, R, hR, hR1, hC⟩ := hCharts hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have hent : ∀ i τ, 0 < τ → τ ≤ (δ i)⁻¹ →
      -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel ((z i).time - τ)
        (z i).time (p i) ∧
      pointedNashEntropy (X i).data.S.base.metric (X i).kernel ((z i).time - τ)
        (z i).time (p i) ≤ 0 := by
    intro i τ hτ hτδ
    have hss : splittingStart (z i).time (δ i) 1 = (z i).time - (δ i)⁻¹ := by
      simp only [splittingStart, one_pow, mul_one]
    have hm := (X i).entropy_antitone_nonpos_of_regular_window hdim
      (splittingStart_unit_lt (h1 i)) (blowDown_window (h6 i)) (h7 i) (by linarith [h8 i])
      (p i) hτ hτδ (by rw [hss, sub_sub_cancel])
    have hA := h11 i
    rw [hss] at hA
    exact ⟨hA.trans hm.1, hm.2⟩
  obtain ⟨ρ, ε, θ, hρR, hρ, hε, hpt, hev⟩ := exists_blowDown_scales
    (fun i τ => pointedNashEntropy (X (φ i)).data.S.base.metric (X (φ i)).kernel
      ((z (φ i)).time - τ) (z (φ i)).time (p (φ i))) A (fun i => δ (φ i)) R
    (fun ε => nashSelfsimilarThreshold (Module.finrank ℝ E) A ε) (fun i => h1 (φ i))
    (h2.comp hφ.tendsto_atTop) hR hR1 (fun _ hε => nashSelfsimilarThreshold_pos _ _ hε)
    (fun i τ hτ hτδ => hent (φ i) τ hτ hτδ)
  obtain ⟨U, ψ, hU, hY⟩ := hC ρ (fun i => (hρR i).1) (fun i => (hρR i).2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hρpos : ∀ i, 0 < ρ i := fun i => one_pos.trans_le (hρR i).1
  have hNm : ∀ m, _ := fun m => hN (m + N) (Nat.le_add_left N m)
  have hρsq : ∀ m, ρ (m + N) ^ 2 ≤ (δ (φ (m + N)))⁻¹ := by
    intro m
    have hb := (hNm m).1
    have hδm := h1 (φ (m + N))
    have hε1 := (hpt (m + N)).1.2
    calc ρ (m + N) ^ 2 = (δ (φ (m + N)))⁻¹ * (δ (φ (m + N)) * ρ (m + N) ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hδm.ne', one_mul]
      _ ≤ (δ (φ (m + N)))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hδm.le)
      _ = (δ (φ (m + N)))⁻¹ := mul_one _
  refine ⟨fun m => φ (m + N), hφ.comp fun a b hab => Nat.add_lt_add_right hab N,
    fun m => ρ (m + N), hρ.comp (tendsto_add_atTop_nat N), hρsq, ?_⟩
  have hεinv : Tendsto (fun m => (ε (m + N))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨hε.comp (tendsto_add_atTop_nat N), Eventually.of_forall fun m => (hpt (m + N)).1.1⟩)
  have hD : Tendsto (fun m => (ρ (m + N) ^ 2)⁻¹ * (δ (φ (m + N)))⁻¹) atTop atTop := by
    refine tendsto_atTop_mono (fun m => ?_) hεinv
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos (pow_pos (hρpos _) 2) (h1 _))
      (by rw [mul_comm]; exact (hNm m).1)
  have hW := hWeak 4 hdim (by norm_num) A
    (fun m => centredBlowDownRow (X (φ (m + N))) hn (z (φ (m + N))).time (δ (φ (m + N)))
      (h1 (φ (m + N))) (h6 (φ (m + N))) (ρ (m + N)) (hρpos (m + N)))
    (fun _ => 0) (fun m => (ρ (m + N) ^ 2)⁻¹ * (δ (φ (m + N)))⁻¹) (fun m => ε (m + N))
    (fun m => p (φ (m + N)))
    (fun m => centredBlowDownCoordinates (y (φ (m + N))) (B (φ (m + N)))
      (z (φ (m + N))).time (p (φ (m + N))) (ρ (m + N)))
    (fun m => U (m + N)) (fun m => ψ (m + N)) hD (fun m => (hpt (m + N)).1.1)
    (hε.comp (tendsto_add_atTop_nat N))
    (fun m => centredBlowDownRow_regular _ hn _ _ (h1 _) (h6 _) _ (hρpos _))
    (fun m => (centredBlowDownRow_kernelStart _ hn _ _ (h1 _) (h6 _) _ (hρpos _)).le)
    (fun m => le_rfl)
    (fun m => (centredBlowDownRow_coordinates _ hn _ _ (h1 _) (h6 _) _ (hρpos _) _ _ _ (h9 _)
      (h10 _)).1)
    (fun m => (centredBlowDownRow_coordinates _ hn _ _ (h1 _) (h6 _) _ (hρpos _) _ _ _ (h9 _)
      (h10 _)).2)
    (fun m => (hent (φ (m + N)) _ (pow_pos (hρpos _) 2) (hρsq m)).1.trans_eq (by
      have := centredBlowDownRow_entropy _ hn _ _ (h1 (φ (m + N))) (h6 (φ (m + N))) _
        (hρpos (m + N)) (h7 _) (by linarith [h8 (φ (m + N))]) (p (φ (m + N))) one_pos
        (by rw [mul_one]; exact hρsq m)
      rw [mul_one] at this
      exact this.symm))
    (fun m => centredBlowDownRow_selfsimilar _ hn _ _ (h1 _) (h6 _) _ (hρpos _) (h7 _)
      (by linarith [h8 (φ (m + N))]) (hpt (m + N)).2.1 (hpt (m + N)).2.2.2 (hpt (m + N)).1
      (hpt (m + N)).2.2.1 (hNm m).2.1 _
      (hent (φ (m + N)) _ (pow_pos (hρpos _) 2) (hρsq m)).1 (hNm m).2.2)
    (fun m => centredBlowDownRow_static _ hn _ _ (h1 _) (h6 _) _ (hρpos _) (h7 _)
      (by linarith [h8 (φ (m + N))]) (hρR (m + N)).1 (hpt (m + N)).1.2 (hNm m).1 _ (h14 _))
    (fun m => centredBlowDownRow_split _ hn _ _ (h1 _) (h6 _) _ (hρpos _) (h7 _)
      (by linarith [h8 (φ (m + N))]) (hρR (m + N)).1 (hpt (m + N)).1.1 (hpt (m + N)).1.2
      (hNm m).1 _ _ (h13 _))
    (hU.shift N) (hY.shift N)
  refine hW.congr fun m => ?_
  have := centredBlowDownRow_entropy _ hn _ _ (h1 (φ (m + N))) (h6 (φ (m + N))) _
    (hρpos (m + N)) (h7 _) (by linarith [h8 (φ (m + N))]) (p (φ (m + N))) one_pos
    (by rw [mul_one]; exact hρsq m)
  rw [mul_one] at this
  exact this

/-- **In dimension four**, over the two binders. -/
theorem centredBlowDownSubseqEntropy_four
    (hWeak : LemWeakBckwdsPseudoStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : CentredBlowDownChartsStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    CentredBlowDownSubseqEntropyStatement.{0} (EuclideanSpace ℝ (Fin 4)) :=
  centredBlowDownSubseqEntropy_of_children hWeak hCharts

end RicciFlow.Bamler.Structure

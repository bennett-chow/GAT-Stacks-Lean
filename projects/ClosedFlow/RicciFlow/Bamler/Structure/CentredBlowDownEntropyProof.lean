/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredSplitStaticEntropyLimitProof

/-! # The blow-down child, over its subsequence form

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX line 7078), lines 7154–7160. The source works with a sequence of counterexamples
and passes to subsequences freely (first for `𝔽`-convergence, line 7106, then for the
blow-down scales `r'ᵢ` of `Prop_NN_almost_constant_selfsimilar`, line 7154). Its literal
output is therefore a subsequence statement.

* `CentredBlowDownSubseqEntropyStatement`: the named child, the source's line 7160
  output along a subsequence.
* `exists_diagonal_scale_tendsto_zero`: if `F i k → 0` for every fixed integer `k ≥ 1`,
  there are scales `ρ i → ∞` with `ρ i ² ≤ c i` and `F i (ρ i) → 0`, provided
  `c i → ∞`.
* `centredEntropy_fixedScale_tendsto_zero`: the subsequence principle, with the squeeze
  `centredEntropy_tendsto_zero_of_blowDown`, gives vanishing at every fixed scale
  `Λ ≥ 1` along the full sequence.
* `centredBlowDownEntropy_of_subseq`: `CentredBlowDownEntropyStatement` from the child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The blow-down child, subsequence form** (`Lem_improve_rrm_10`, TeX lines 7154–7160).
Same hypotheses as `CentredBlowDownEntropyStatement`. Along some subsequence `φ` there are
scales `ρ i → ∞` inside the strong splitting window (`ρ i ² ≤ (δ (φ i))⁻¹`) at which the
centred entropies tend to `0`.

*Why true.* This is the source's argument verbatim, which passes to subsequences. The rows
are counterexample data of `Lem_improve_rrm_10` at `r = 1` with `ε = δ i → 0`,
`D i → ∞`, `𝒩(δ⁻¹) ≥ -A`; lines 7101–7160 never use the failure of `r_Rm ≥ 10`. After
passing to an `𝔽`-convergent subsequence (line 7106), the limit has a complete flat fiber
(lines 7134–7143) and the component of the regular part through `x∞` is constant flat
`ℝ⁴` (`HKThmNLC` and pseudolocality; `Thm_limit_from_strong_splitting`,
`Prop_eps_reg_codim_2`, `Thm_limit_from_static` at `Δ ≤ 2`).
`Prop_NN_almost_constant_selfsimilar` gives `r'ᵢ → ∞`, `r'ᵢ² ≤ εᵢ⁻¹`, at which the rows
are selfsimilar, static, split and Cheeger–Gromov close to `ℝ⁴` (line 7154), and
`Lem_weak_bckwds_pseudo` (line 7164; its entropy bound `𝒩(r'ᵢ²) ≥ -A` comes from
monotonicity) gives `lim 𝒩_{xᵢ,-1}(r'ᵢ²) = 0` (line 7160). Only the working assumption
at `Δ = 2` is used, as the source notes at line 7152. -/
def CentredBlowDownSubseqEntropyStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  Tendsto D atTop atTop → (∀ i, (B i).det ≠ 0) →
  (∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆ (X i).domain.regular) →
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
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : ℕ → ℝ, Tendsto ρ atTop atTop ∧
      (∀ i, ρ i ^ 2 ≤ (δ (φ i))⁻¹) ∧
      Tendsto (fun i => pointedNashEntropy (X (φ i)).data.S.base.metric (X (φ i)).kernel
        ((z (φ i)).time - ρ i ^ 2) (z (φ i)).time (p (φ i))) atTop (𝓝 0)

/-- **Diagonal choice of scales.** If `F i k → 0` as `i → ∞` for every integer `k ≥ 1`
and `c i → ∞`, there are scales `ρ i → ∞` with `ρ i ² ≤ c i` and `F i (ρ i) → 0`. -/
theorem exists_diagonal_scale_tendsto_zero (F : ℕ → ℝ → ℝ) (c : ℕ → ℝ)
    (hc : Tendsto c atTop atTop) (hc0 : ∀ i, 0 ≤ c i)
    (hF : ∀ k : ℕ, 1 ≤ k → Tendsto (fun i => F i k) atTop (𝓝 0)) :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop atTop ∧ (∀ i, ρ i ^ 2 ≤ c i) ∧
      Tendsto (fun i => F i (ρ i)) atTop (𝓝 0) := by
  classical
  let S : ℕ → Finset ℕ := fun i => (Finset.range (i + 1)).filter
    (fun k => 1 ≤ k ∧ (k : ℝ) ^ 2 ≤ c i ∧ |F i k| ≤ 1 / (k : ℝ))
  let κ : ℕ → ℕ := fun i => (S i).sup id
  have hmem : ∀ k : ℕ, 1 ≤ k → ∀ᶠ i in atTop, k ∈ S i := by
    intro k hk
    have hk0 : (0 : ℝ) < 1 / (k : ℝ) := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have h1 : ∀ᶠ i in atTop, k ≤ i := eventually_ge_atTop k
    have h2 : ∀ᶠ i in atTop, (k : ℝ) ^ 2 ≤ c i := hc.eventually_ge_atTop _
    have h3 : ∀ᶠ i in atTop, F i k ∈ Metric.closedBall (0 : ℝ) (1 / (k : ℝ)) :=
      (hF k hk).eventually (Metric.closedBall_mem_nhds 0 hk0)
    filter_upwards [h1, h2, h3] with i hi1 hi2 hi3
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hi3
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hk, hi2, hi3⟩
  have hspec : ∀ i, (S i).Nonempty → κ i ∈ S i := by
    intro i hne
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup (S i) hne id
    simp only [κ, hmeq, id]
    exact hm
  have hκ : Tendsto κ atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hmem (max k 1) (le_max_right _ _)] with i hi
    exact (le_max_left k 1).trans (Finset.le_sup (f := id) hi)
  have hρ : Tendsto (fun i => (κ i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hκ
  refine ⟨fun i => (κ i : ℝ), hρ, ?_, ?_⟩
  · intro i
    by_cases hne : (S i).Nonempty
    · have h := hspec i hne
      simp only [S, Finset.mem_filter] at h
      exact h.2.2.1
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp only [κ, hne, Finset.sup_empty, bot_eq_zero', Nat.cast_zero]
      simpa using hc0 i
  · have hb : ∀ᶠ i in atTop, ‖F i (κ i : ℝ)‖ ≤ 1 / (κ i : ℝ) := by
      filter_upwards [hmem 1 le_rfl] with i hi
      have h := hspec i ⟨1, hi⟩
      simp only [S, Finset.mem_filter] at h
      rw [Real.norm_eq_abs]
      exact h.2.2.2
    refine squeeze_zero_norm' hb ?_
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp hρ

/-- **Fixed scales, full sequence.** Over the subsequence child: by the subsequence
principle and the squeeze `centredEntropy_tendsto_zero_of_blowDown`, the centred entropies
at every fixed scale `Λ ≥ 1` tend to `0` along the full sequence. -/
theorem centredEntropy_fixedScale_tendsto_zero
    (hSub : CentredBlowDownSubseqEntropyStatement.{u} E) (hdim : Module.finrank ℝ E = 4)
    (hWA : WorkingAssumptionStatement.{u} E 2) (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h1 : ∀ i, 0 < δ i) (h2 : Tendsto δ atTop (𝓝 0)) (h3 : ∀ i, δ i ≤ 1 / 100)
    (h4 : Tendsto D atTop atTop) (h5 : ∀ i, (B i).det ≠ 0)
    (h6 : ∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆
      (X i).domain.regular)
    (h7 : ∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1)
    (h8 : ∀ i, (z i).time + 100 ≤ (X i).time)
    (h9 : ∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ))
    (h10 : ∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
      HasDerivWithinAt (fun s => y i j s x)
        (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
        (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s)
    (h11 : ∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      (splittingStart (z i).time (δ i) 1) (z i).time (p i))
    (h12 : ∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time)
    (h13 : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1
      (p i) (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i))))
    (h14 : ∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1
      (p i))
    (h15 : ∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i))
    (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    Tendsto (fun i => pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      ((z i).time - Λ ^ 2) (z i).time (p i)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, -, ρ, hρ, hρδ, hN⟩ := hSub hdim hWA A (fun i => X (ns i)) (fun i => e (ns i))
    (fun i => y (ns i)) (fun i => w (ns i)) (fun i => T₀ (ns i)) (fun i => L (ns i))
    (fun i => z (ns i)) (fun i => p (ns i)) (fun i => B (ns i)) (fun i => δ (ns i))
    (fun i => D (ns i)) (fun i => h1 (ns i)) (h2.comp hns) (fun i => h3 (ns i))
    (h4.comp hns) (fun i => h5 (ns i)) (fun i => h6 (ns i)) (fun i => h7 (ns i))
    (fun i => h8 (ns i)) (fun i => h9 (ns i)) (fun i => h10 (ns i)) (fun i => h11 (ns i))
    (fun i => h12 (ns i)) (fun i => h13 (ns i)) (fun i => h14 (ns i)) (fun i => h15 (ns i))
  exact ⟨φ, centredEntropy_tendsto_zero_of_blowDown hdim (fun i => X (ns (φ i)))
    (fun i => p (ns (φ i))) (fun i => (z (ns (φ i))).time) (fun i => δ (ns (φ i)))
    (fun i => h1 _) (fun i => h6 _) (fun i => h7 _) (fun i => h8 _) ρ hρ hρδ hN Λ hΛ⟩

/-- **The blow-down child** (`CentredBlowDownEntropyStatement`), over its subsequence
form: fixed scales vanish along the full sequence, and a diagonal choice of integer scales
inside the windows `ρ i ² ≤ (δ i)⁻¹` gives the blow-down scales. -/
theorem centredBlowDownEntropy_of_subseq
    (hSub : CentredBlowDownSubseqEntropyStatement.{u} E) :
    CentredBlowDownEntropyStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have hc : Tendsto (fun i => (δ i)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall h1⟩)
  exact exists_diagonal_scale_tendsto_zero
    (fun i ρ => pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      ((z i).time - ρ ^ 2) (z i).time (p i)) (fun i => (δ i)⁻¹) hc
    (fun i => (inv_pos.mpr (h1 i)).le)
    (fun k hk => centredEntropy_fixedScale_tendsto_zero hSub hdim hWA A X e y w T₀ L z p B δ D
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 k (by exact_mod_cast hk))

/-- **`hBlow` in dimension four**, over the subsequence child. -/
theorem centredBlowDownEntropy_four
    (hSub : CentredBlowDownSubseqEntropyStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    CentredBlowDownEntropyStatement.{0} (EuclideanSpace ℝ (Fin 4)) :=
  centredBlowDownEntropy_of_subseq hSub

end RicciFlow.Bamler.Structure

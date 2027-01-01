/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HLimGenFloorPack
import RicciFlow.Bamler.Structure.CentredSplitStaticEntropyLimitProof
import RicciFlow.Bamler.Structure.CentredBlowDownSubseqEntropyProof
import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudoConeDischarged

/-! # hLim in dimension `n` over its stage children (top-down closure)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7095–7161). Target: the frozen `CentredSplitStaticEntropyLimitStatementGen E n`
(`Prop173FrontierGen.lean`), closed here by
`centredSplitStaticEntropyLimitGen_of_children` over two open stage children, stated over
the row bundle `CentredSplitRowsGen n (fiberFloorGen (n - 2))` of `HLimGenFloorPack.lean`
(which is the frozen premise list, `centredSplitStaticEntropyLimitStatementGen_iff_bundled`):

* `CentredSplitStaticLimitStatementGen` (stages 1–2, lines 7101–7144): the centred static
  `(n - 2)`-split limit with its complete fiber, i.e. `CentredSplitStaticLimitGen`;
* `CentredBlowDownEntropyStatementGen` (stages 3–4, lines 7145–7160): the flat `ℝⁿ`
  component and the blow-down; scales `ρᵢ → ∞`, `ρᵢ² ≤ δᵢ⁻¹`, with `𝒩(ρᵢ²) → 0`.

Proved here (dimension-generic, no open input):

* `ClosedUnitRicciSource.entropy_antitone_nonpos_of_regular_window_pos`: scale monotonicity
  and sign of the pointed Nash entropy on a regular window, for `0 < dim`;
* `centredEntropy_tendsto_zero_of_blowDownGen`: the squeeze from the blow-down scales to
  every fixed scale `Λ ≥ 1`;
* `centredSplitStaticEntropyLimitGen_of_children`: the assembly (limits are unique, so the
  limit entropies vanish).

Child 2 is further reduced here (the dimension-`n` port of the n=4 blow-down composites):

* `CentredBlowDownChartsStatementGen` (grandchild 2a, stage 3, lines 7145–7157): the
  rescaled rows converge to `(ℝⁿ, 0)` by charts, uniformly over scales `1 ≤ ρ ≤ Rᵢ`;
* `centredBlowDownSubseqEntropyGen_of_children`, `centredEntropy_fixedScale_tendsto_zeroGen`,
  `centredBlowDownEntropyGen_of_children`: child 2 over 2a and the threaded
  `Lem_weak_bckwds_pseudo` (`LemWeakBckwdsPseudoWAStatement`, `∀ n`);
* `centredSplitStaticEntropyLimitGen_of_stageChildren`: the target over child 1, 2a and the
  flat-development child `WeakBckwdsFlatDevelopmentWAStatement` (`hDevWA`, `∀ n`), through
  `lemWeakBckwdsPseudoWA_of_dev`.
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

/-! ## The stage children -/

/-- **Child 1 (stages 1–2): the centred static split limit with complete fiber, dimension
`n`.** Bamler III, proof of `Lem_improve_rrm_10`, lines 7101–7144. Rows satisfying the
premises of `CentredSplitStaticEntropyLimitStatementGen` (bundled at the source floor
`fiberFloorGen`) have a centred static `(n - 2)`-split limit `CentredSplitStaticLimitGen`:
convergent centred entropies at every scale `Λ ≥ 1`, a Ricci-flat limit splitting off
`ℝ^{n-2}` along the limit coordinates, and a complete fiber component through the basepoint
with `|Rm| ≤ 4` near it.

*Why true (source).* `𝔽`-compactness and the Claim (lines 7104–7121, from `r_Rm(pᵢ, sᵢ) ≥ 1`)
give `(pᵢ, sᵢ) → x∞ ∈ ℛ`; `Lem_splitting_map_HE_control_beyond` and `Lem_conv_P_star` give
`yᵢ → y∞` smoothly on `ℛ`; `Thm_limit_from_strong_splitting`, `Prop_eps_reg_codim_2` and
`Thm_limit_from_static` at `Δ ≤ 2` give the splitting `ℛ' × ℝ^{n-2}` and `Ric ≡ 0`
(lines 7126–7132); the IFT lift of `Σ∞` points into `Σᵢ` and the intrinsic floor
(hypothesis (v)) give the complete fiber with `r_Rm ≥ 1/2` (lines 7134–7141). The centred
entropies lie in `[-A, 0]` and are monotone in the scale, so they converge along a
subsequence at every scale. `n` enters only through the factor `ℝ^{n-2}` and the model
`ℝⁿ`. Non-vacuous on static flat rows `ℝⁿ`. -/
def CentredSplitStaticLimitStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D →
    Nonempty (CentredSplitStaticLimitGen n (n - 2) X
      (fun i => splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i)))
      p s)

/-- **Child 2 (stages 3–4): the flat `ℝⁿ` component and the blow-down, dimension `n`.**
Bamler III, proof of `Lem_improve_rrm_10`, lines 7145–7160. Same premises as child 1. There
are scales `ρ i → ∞` inside the strong splitting window (`ρ i ² ≤ (δ i)⁻¹`) at which the
centred entropies `𝒩_{pᵢ,sᵢ}(ρᵢ²)` tend to `0`.

*Why true (source).* The component of `ℛ_{(-3/2,-1)}` through `x∞` is a constant flow on
`ℝⁿ/Γ` (the flat complete fiber times `ℝ^{n-2}`), `Γ` trivial by non-collapsing
(`HKThmNLC`), and constant flat `ℝⁿ` on `(-3/2, 0)` by pseudolocality (lines 7145–7150);
`Prop_NN_almost_constant_selfsimilar` gives `r'ᵢ → ∞`, `r'ᵢ² ≤ εᵢ⁻¹`, with the rows
selfsimilar, static, split and Cheeger–Gromov close to `ℝⁿ` at scale `r'ᵢ`, and
`Lem_weak_bckwds_pseudo` (∀ n, `LemWeakBckwdsPseudoStatement`) gives `𝒩(r'ᵢ²) → 0`
(lines 7154–7160). The full-sequence form follows from the subsequence principle. The
dimension enters only through the model `ℝⁿ`. -/
def CentredBlowDownEntropyStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D →
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop atTop ∧ (∀ i, ρ i ^ 2 ≤ (δ i)⁻¹) ∧
      Tendsto (fun i => pointedNashEntropy (X i).data.S.base.metric (X i).kernel
        (s i - ρ i ^ 2) (s i) (p i)) atTop (𝓝 0)

/-! ## Monotonicity and the squeeze, in every positive dimension -/

/-- **Scale monotonicity and sign on a regular window** (Bamler I, Prop. 5.2), in every
positive dimension. If `[a, T]` is regular and lies in the supplied kernel slab, then for
`0 < τ₁ ≤ τ₂ ≤ T - a`, `𝒩_{x,T}(τ₂) ≤ 𝒩_{x,T}(τ₁) ≤ 0`. -/
theorem ClosedUnitRicciSource.entropy_antitone_nonpos_of_regular_window_pos
    (hn : 0 < Module.finrank ℝ E) (X : ClosedUnitRicciSource.{u} E) {a T : ℝ}
    (haT : a < T) (hJ : Icc a T ⊆ X.domain.regular) (ha : X.kernelStart ≤ a)
    (hT : T ≤ X.time) (x : X.data.M) {τ₁ τ₂ : ℝ} (h1 : 0 < τ₁) (h12 : τ₁ ≤ τ₂)
    (h2 : τ₂ ≤ T - a) :
    pointedNashEntropy X.data.S.base.metric X.kernel (T - τ₂) T x ≤
        pointedNashEntropy X.data.S.base.metric X.kernel (T - τ₁) T x ∧
      pointedNashEntropy X.data.S.base.metric X.kernel (T - τ₁) T x ≤ 0 := by
  have : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have hK : IsEvolvingHeatKernel X.data.S.base.metric a T
      (X.atRegularPole a T haT hJ).kernel := (X.atRegularPole a T haT hJ).isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo a T ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcar : Icc a T ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have hm := pointedNashEntropy_antitoneOn_scale X.data.S X.data.isSolution hK hg le_rfl
    hflow hcar hn x
  have hτ₁ : τ₁ ∈ Ioc 0 (T - a) := ⟨h1, h12.trans h2⟩
  have hτ₂ : τ₂ ∈ Ioc 0 (T - a) := ⟨h1.trans_le h12, h2⟩
  have hnp := pointedNashEntropy_nonpos X.data.S X.data.isSolution hK hg le_rfl hflow hcar
    hτ₁ x
  have heq : ∀ τ ∈ Ioc 0 (T - a),
      pointedNashEntropy X.data.S.base.metric (X.atRegularPole a T haT hJ).kernel
          (T - τ) T x =
        pointedNashEntropy X.data.S.base.metric X.kernel (T - τ) T x := by
    intro τ hτ
    exact pointedNashEntropy_eq_of_kernel_row_eq _ fun y =>
      X.atRegularPole_kernel_eq a T haT hJ ha hT (by linarith [hτ.2]) (by linarith [hτ.1])
        le_rfl x y
  have hm' := hm hτ₁ hτ₂ h12
  simp only [SolutionOn.family] at hm' hnp
  rw [heq τ₁ hτ₁, heq τ₂ hτ₂] at hm'
  rw [heq τ₁ hτ₁] at hnp
  exact ⟨hm', hnp⟩

/-- **Squeeze from the blow-down, every positive dimension.** If the centred entropies
vanish in the limit at scales `ρ i ² ≤ (δ i)⁻¹` with `ρ i → ∞`, they vanish in the limit at
every fixed scale `Λ² ≥ 1`. -/
theorem centredEntropy_tendsto_zero_of_blowDownGen (hn : 0 < Module.finrank ℝ E)
    (X : ℕ → ClosedUnitRicciSource.{u} E) (p : ∀ i, (X i).data.M) (T δ : ℕ → ℝ)
    (hδ : ∀ i, 0 < δ i)
    (hreg : ∀ i, Icc (splittingStart (T i) (δ i) 1) (T i + 100) ⊆ (X i).domain.regular)
    (hstart : ∀ i, (X i).kernelStart ≤ splittingStart (T i) (δ i) 1)
    (htime : ∀ i, T i + 100 ≤ (X i).time) (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop atTop)
    (hρδ : ∀ i, ρ i ^ 2 ≤ (δ i)⁻¹)
    (hN : Tendsto (fun i => pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      (T i - ρ i ^ 2) (T i) (p i)) atTop (𝓝 0)) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    Tendsto (fun i => pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      (T i - Λ ^ 2) (T i) (p i)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ i in atTop,
      pointedNashEntropy (X i).data.S.base.metric (X i).kernel (T i - ρ i ^ 2) (T i) (p i) ≤
          pointedNashEntropy (X i).data.S.base.metric (X i).kernel (T i - Λ ^ 2) (T i)
            (p i) ∧
        pointedNashEntropy (X i).data.S.base.metric (X i).kernel (T i - Λ ^ 2) (T i)
          (p i) ≤ 0 := by
    filter_upwards [hρ.eventually_ge_atTop Λ] with i hi
    have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
    have hsq : Λ ^ 2 ≤ ρ i ^ 2 := pow_le_pow_left₀ hΛ0.le hi 2
    have hwin : T i - splittingStart (T i) (δ i) 1 = (δ i)⁻¹ := by
      simp only [splittingStart, one_pow, mul_one, sub_sub_cancel]
    have hinv : 0 < (δ i)⁻¹ := inv_pos.mpr (hδ i)
    have haT : splittingStart (T i) (δ i) 1 < T i := by linarith
    have hJ : Icc (splittingStart (T i) (δ i) 1) (T i) ⊆ (X i).domain.regular :=
      (Icc_subset_Icc le_rfl (by linarith)).trans (hreg i)
    exact (X i).entropy_antitone_nonpos_of_regular_window_pos hn haT hJ (hstart i)
      (by linarith [htime i]) (p i) (pow_pos hΛ0 2) hsq (by rw [hwin]; exact hρδ i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hN tendsto_const_nhds
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

/-! ## Child 2 over the blow-down charts and `Lem_weak_bckwds_pseudo` -/

omit [FiniteDimensional ℝ E] in
/-- Dimension `n ≥ 2` is positive. -/
theorem neZero_finrank_of_eq_ge_two {n : ℕ} (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n) :
    NeZero (Module.finrank ℝ E) :=
  ⟨by omega⟩

/-- **Grandchild 2a (stage 3): Cheeger–Gromov convergence of the blow-downs to `ℝⁿ`.**
Bamler III, lines 7145–7157. The dimension-`n` form of `CentredBlowDownChartsStatement`:
along a subsequence there are ceilings `R i → ∞` such that for all scales `1 ≤ ρ i ≤ R i`
the rows re-based at `(pᵢ, sᵢ)` and rescaled by `ρᵢ⁻²` (`centredBlowDownRow`) converge to
`(ℝⁿ, 0)` by charts, with the rescaled coordinates `ρᵢ⁻¹ B (y - y(pᵢ, sᵢ))` converging to
the last `n - 2` coordinate projections.

*Why true (source).* The component of `ℛ_{(-3/2,0)}` through `x∞` is the constant flow on
`ℝⁿ` (lines 7145–7150: the flat complete fiber times `ℝ^{n-2}`, `HKThmNLC`,
pseudolocality); the convergence is smooth on `ℛ`, so the time-`sᵢ` slices converge to `ℝⁿ`
on compact sets with `y∞` linear and orthonormal, vanishing at `x∞`; `ℝⁿ` and linear maps
are invariant under `x ↦ ρ x`, `y ↦ ρ⁻¹ y`, uniformly for `ρ ∈ [1, R]`, and a diagonal
choice gives `R i → ∞`. No entropy, selfsimilarity or staticity appears in the conclusion.
The constant scale `ρ ≡ 1` is the plain convergence at the regular point `x∞`. -/
def CentredBlowDownChartsStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n), WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (hrows : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D),
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧ (∀ i, 1 ≤ R i) ∧
      ∀ (ρ : ℕ → ℝ) (hρ : ∀ i, 1 ≤ ρ i), (∀ i, ρ i ≤ R i) →
        ∃ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
          (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M),
          EuclideanChartsConverge
            (fun i => centredBlowDownRow (X (φ i)) (neZero_finrank_of_eq_ge_two hdim hn)
              (s (φ i)) (δ (φ i)) (hrows.tol_pos (φ i)) (hrows.regular (φ i)) (ρ i)
              (one_pos.trans_le (hρ i)))
            n (fun _ => 0) (fun i => p (φ i)) U ψ ∧
          SplitCoordinatesConverge
            (fun i => centredBlowDownRow (X (φ i)) (neZero_finrank_of_eq_ge_two hdim hn)
              (s (φ i)) (δ (φ i)) (hrows.tol_pos (φ i)) (hrows.regular (φ i)) (ρ i)
              (one_pos.trans_le (hρ i)))
            n (fun _ => 0) ψ
            (fun i => centredBlowDownCoordinates (y (φ i)) (B (φ i)) (s (φ i)) (p (φ i)) (ρ i))

/-- **The blow-down, subsequence form, in dimension `n`**, over `Lem_weak_bckwds_pseudo`
(threaded, `∀ n`) and the blow-down charts: the port of
`centredBlowDownSubseqEntropy_of_children` with the bundle as premise. -/
theorem centredBlowDownSubseqEntropyGen_of_children {n : ℕ}
    (hWeak : LemWeakBckwdsPseudoWAStatement.{u} E)
    (hCharts : CentredBlowDownChartsStatementGen.{u} E n)
    (hdim : Module.finrank ℝ E = n) (hn2 : 2 ≤ n) (hWA : WorkingAssumptionStatement.{u} E 2)
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (hrows : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : ℕ → ℝ, Tendsto ρ atTop atTop ∧
      (∀ i, ρ i ^ 2 ≤ (δ (φ i))⁻¹) ∧
      Tendsto (fun i => pointedNashEntropy (X (φ i)).data.S.base.metric (X (φ i)).kernel
        (s (φ i) - ρ i ^ 2) (s (φ i)) (p (φ i))) atTop (𝓝 0) := by
  have hn : NeZero (Module.finrank ℝ E) := neZero_finrank_of_eq_ge_two hdim hn2
  have hpos : 0 < Module.finrank ℝ E := by omega
  have h1 := hrows.tol_pos
  have h2 := hrows.tol_tendsto
  have h6 := hrows.regular
  have h7 := hrows.kernel_start
  have h8 := hrows.pole_after
  have h9 := hrows.smooth
  have h10 := hrows.heat
  have h11 := hrows.entropy_lower
  have h13 := hrows.split
  have h14 := hrows.static
  obtain ⟨φ, hφ, R, hR, hR1, hC⟩ := hCharts hdim hn2 hWA A X y s p B δ D hrows
  have hent : ∀ i τ, 0 < τ → τ ≤ (δ i)⁻¹ →
      -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel (s i - τ) (s i) (p i) ∧
      pointedNashEntropy (X i).data.S.base.metric (X i).kernel (s i - τ) (s i) (p i) ≤ 0 := by
    intro i τ hτ hτδ
    have hss : splittingStart (s i) (δ i) 1 = s i - (δ i)⁻¹ := by
      simp only [splittingStart, one_pow, mul_one]
    have hm := (X i).entropy_antitone_nonpos_of_regular_window_pos hpos
      (splittingStart_unit_lt (h1 i)) (blowDown_window (h6 i)) (h7 i) (by linarith [h8 i])
      (p i) hτ hτδ (by rw [hss, sub_sub_cancel])
    have hA := h11 i
    rw [hss] at hA
    exact ⟨hA.trans hm.1, hm.2⟩
  obtain ⟨ρ, ε, θ, hρR, hρ, hε, hpt, hev⟩ := exists_blowDown_scales
    (fun i τ => pointedNashEntropy (X (φ i)).data.S.base.metric (X (φ i)).kernel
      (s (φ i) - τ) (s (φ i)) (p (φ i))) A (fun i => δ (φ i)) R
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
  have hW := hWeak hWA n hdim hn2 A
    (fun m => centredBlowDownRow (X (φ (m + N))) hn (s (φ (m + N))) (δ (φ (m + N)))
      (h1 (φ (m + N))) (h6 (φ (m + N))) (ρ (m + N)) (hρpos (m + N)))
    (fun _ => 0) (fun m => (ρ (m + N) ^ 2)⁻¹ * (δ (φ (m + N)))⁻¹) (fun m => ε (m + N))
    (fun m => p (φ (m + N)))
    (fun m => centredBlowDownCoordinates (y (φ (m + N))) (B (φ (m + N)))
      (s (φ (m + N))) (p (φ (m + N))) (ρ (m + N)))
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

/-- The row bundle restricts along any sequence of indices tending to infinity. -/
theorem CentredSplitRowsGen.comp {n : ℕ} {Φ : FiberFloorPack.{u} E (n - 2)} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {s : ℕ → ℝ} {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ}
    {δ D : ℕ → ℝ} (h : CentredSplitRowsGen n Φ A X y s p B δ D) (ns : ℕ → ℕ)
    (hns : Tendsto ns atTop atTop) :
    CentredSplitRowsGen n Φ A (fun i => X (ns i)) (fun i => y (ns i)) (fun i => s (ns i))
      (fun i => p (ns i)) (fun i => B (ns i)) (fun i => δ (ns i)) (fun i => D (ns i)) :=
  ⟨fun _ => h.tol_pos _, h.tol_tendsto.comp hns, fun _ => h.tol_le _,
    h.radius_tendsto.comp hns, fun _ => h.det_ne _, fun _ => h.regular _,
    fun _ => h.kernel_start _, fun _ => h.pole_after _, fun _ => h.smooth _,
    fun _ => h.heat _, fun _ => h.entropy_lower _, fun _ => h.centre_radius _,
    fun _ => h.split _, fun _ => h.static _, fun _ => h.floor _⟩

/-- **Fixed scales, full sequence, dimension `n`**: by the subsequence principle and the
squeeze, the centred entropies at every fixed scale `Λ ≥ 1` tend to `0`. -/
theorem centredEntropy_fixedScale_tendsto_zeroGen {n : ℕ}
    (hWeak : LemWeakBckwdsPseudoWAStatement.{u} E)
    (hCharts : CentredBlowDownChartsStatementGen.{u} E n)
    (hdim : Module.finrank ℝ E = n) (hn2 : 2 ≤ n) (hWA : WorkingAssumptionStatement.{u} E 2)
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (hrows : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D)
    (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    Tendsto (fun i => pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      (s i - Λ ^ 2) (s i) (p i)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, -, ρ, hρ, hρδ, hN⟩ := centredBlowDownSubseqEntropyGen_of_children hWeak hCharts
    hdim hn2 hWA A (fun i => X (ns i)) (fun i => y (ns i)) (fun i => s (ns i))
    (fun i => p (ns i)) (fun i => B (ns i)) (fun i => δ (ns i)) (fun i => D (ns i))
    (hrows.comp ns hns)
  exact ⟨φ, centredEntropy_tendsto_zero_of_blowDownGen (by omega) (fun i => X (ns (φ i)))
    (fun i => p (ns (φ i))) (fun i => s (ns (φ i))) (fun i => δ (ns (φ i)))
    (fun _ => hrows.tol_pos _) (fun _ => hrows.regular _) (fun _ => hrows.kernel_start _)
    (fun _ => hrows.pole_after _) ρ hρ hρδ hN Λ hΛ⟩

/-- **Child 2 is proved over the blow-down charts and `Lem_weak_bckwds_pseudo`**: fixed
scales vanish along the full sequence, and a diagonal choice of integer scales inside the
windows `ρ i ² ≤ (δ i)⁻¹` gives the blow-down scales. -/
theorem centredBlowDownEntropyGen_of_children {n : ℕ}
    (hWeak : LemWeakBckwdsPseudoWAStatement.{u} E)
    (hCharts : CentredBlowDownChartsStatementGen.{u} E n) :
    CentredBlowDownEntropyStatementGen.{u} E n := by
  intro hdim hn2 hWA A X y s p B δ D hrows
  have hc : Tendsto (fun i => (δ i)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨hrows.tol_tendsto, Eventually.of_forall hrows.tol_pos⟩)
  exact exists_diagonal_scale_tendsto_zero
    (fun i ρ => pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      (s i - ρ ^ 2) (s i) (p i)) (fun i => (δ i)⁻¹) hc
    (fun i => (inv_pos.mpr (hrows.tol_pos i)).le)
    (fun k hk => centredEntropy_fixedScale_tendsto_zeroGen hWeak hCharts hdim hn2 hWA A X y s
      p B δ D hrows k (by exact_mod_cast hk))

/-! ## The assembly -/

/-- **hLim in dimension `n` over its two stage children** (`Lem_improve_rrm_10`, lines
7101–7161): the static split limit with complete fiber (child 1) and the blow-down
(child 2). The blow-down squeezes the centred entropies to `0` at every fixed scale, and
limits are unique, so the limit entropies of child 1 vanish. -/
theorem centredSplitStaticEntropyLimitGen_of_children {n : ℕ}
    (hLimit : CentredSplitStaticLimitStatementGen.{u} E n)
    (hBlow : CentredBlowDownEntropyStatementGen.{u} E n) :
    CentredSplitStaticEntropyLimitStatementGen.{u} E n := by
  refine centredSplitStaticEntropyLimitStatementGen_of_bundled ?_
  intro hdim hn hW A X y s p B δ D hrows
  obtain ⟨Lim⟩ := hLimit hdim hn hW A X y s p B δ D hrows
  obtain ⟨ρ, hρ, hρδ, hN⟩ := hBlow hdim hn hW A X y s p B δ D hrows
  refine ⟨{ toCentredSplitStaticLimitGen := Lim, entropy_zero := fun Λ hΛ => ?_ }⟩
  have hfull := centredEntropy_tendsto_zero_of_blowDownGen (by omega) X p s δ
    hrows.tol_pos hrows.regular hrows.kernel_start hrows.pole_after ρ hρ hρδ hN Λ hΛ
  exact tendsto_nhds_unique (Lim.entropy_converges Λ hΛ)
    (hfull.comp Lim.strictMono.tendsto_atTop)

/-- **hLim in dimension `n` over three children**: the static split limit with complete
fiber (child 1), the blow-down charts (grandchild 2a) and the flat development `hDevWA`
(`WeakBckwdsFlatDevelopmentWAStatement`, `∀ n`, which gives `Lem_weak_bckwds_pseudo` at
`Δ = 2` through `lemWeakBckwdsPseudoWA_of_dev`). -/
theorem centredSplitStaticEntropyLimitGen_of_stageChildren {n : ℕ}
    (hLimit : CentredSplitStaticLimitStatementGen.{u} E n)
    (hCharts : CentredBlowDownChartsStatementGen.{u} E n)
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{u} E) :
    CentredSplitStaticEntropyLimitStatementGen.{u} E n :=
  centredSplitStaticEntropyLimitGen_of_children hLimit
    (centredBlowDownEntropyGen_of_children (lemWeakBckwdsPseudoWA_of_dev hDevWA) hCharts)

end RicciFlow.Bamler.Structure

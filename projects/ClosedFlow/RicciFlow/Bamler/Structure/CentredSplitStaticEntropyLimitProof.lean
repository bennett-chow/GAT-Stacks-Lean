/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitCentred
import RicciFlow.Bamler.Structure.ClosedUnitSourceRegularPole
import RicciFlow.Bamler.Entropy.Signs

/-! # E2″ with vanishing limit entropy, over E2″ and the blow-down

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX line 7078), last step (lines 7150–7161). The source takes a blow-down at scales
`r'ᵢ → ∞` (`Prop_NN_almost_constant_selfsimilar`, Cheeger–Gromov convergence to
`ℝ⁴`) and applies `Lem_weak_bckwds_pseudo` (line 7164) to get
`lim 𝒩_{xᵢ,-1}(r'ᵢ²) = 0`.

* `ClosedUnitRicciSource.entropy_antitone_nonpos_of_regular_window`: on a regular window
  `[a, T]` inside the kernel slab, `𝒩_{x,T}(τ₂) ≤ 𝒩_{x,T}(τ₁) ≤ 0` for `0 < τ₁ ≤ τ₂ ≤ T - a`
  (through the regular-pole kernel, which agrees with the supplied one).
* `CentredBlowDownEntropyStatement`: the named child, the source's line 7160 output.
* `centredEntropy_tendsto_zero_of_blowDown`: monotonicity and nonpositivity squeeze the
  entropies at every fixed scale `Λ² ≥ 1` between the blow-down entropies and `0`.
* `centredSplitStaticEntropyLimit_of_children`: E2″ plus the blow-down child give
  `CentredSplitStaticEntropyLimitStatement`; limits are unique, so `entropyScale Λ = 0`.

Induction staging: both children take `WorkingAssumptionStatement E 2` as a hypothesis,
exactly as E2″ does; no all-`Δ` input is used.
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

/-- **Scale monotonicity and sign on a regular window** (Bamler I, Prop. 5.2). If `[a, T]`
is regular and lies in the supplied kernel slab, then for `0 < τ₁ ≤ τ₂ ≤ T - a` the
supplied pointed entropies satisfy `𝒩_{x,T}(τ₂) ≤ 𝒩_{x,T}(τ₁) ≤ 0`. -/
theorem ClosedUnitRicciSource.entropy_antitone_nonpos_of_regular_window
    (hdim : Module.finrank ℝ E = 4) (X : ClosedUnitRicciSource.{u} E) {a T : ℝ}
    (haT : a < T) (hJ : Icc a T ⊆ X.domain.regular) (ha : X.kernelStart ≤ a)
    (hT : T ≤ X.time) (x : X.data.M) {τ₁ τ₂ : ℝ} (h1 : 0 < τ₁) (h12 : τ₁ ≤ τ₂)
    (h2 : τ₂ ≤ T - a) :
    pointedNashEntropy X.data.S.base.metric X.kernel (T - τ₂) T x ≤
        pointedNashEntropy X.data.S.base.metric X.kernel (T - τ₁) T x ∧
      pointedNashEntropy X.data.S.base.metric X.kernel (T - τ₁) T x ≤ 0 := by
  have hn : 0 < Module.finrank ℝ E := by omega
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

/-- **The blow-down child** (`Lem_improve_rrm_10`, TeX lines 7154–7160). Same hypotheses
as `CentredSplitStaticLimitStatement`. There are scales `ρ i → ∞`, inside the strong
splitting window (`ρ i ² ≤ (δ i)⁻¹`), at which the centred entropies tend to `0`.

*Why true.* The rows are a sequence of counterexample data of `Lem_improve_rrm_10` at
`r = 1` with `ε = δ i → 0`, `D i → ∞`, `𝒩(δ⁻¹) ≥ -A`; the source's argument up to line
7160 uses only these hypotheses, never the failure of `r_Rm ≥ 10`. Along a subsequence,
the limit has a complete flat fiber (lines 7134–7143) and the component of the regular
part through `x∞` is constant flat `ℝ⁴` (non-collapsing, `HKThmNLC`; pseudolocality),
using `Thm_limit_from_strong_splitting`, `Prop_eps_reg_codim_2`, `Thm_limit_from_static`
at `Δ ≤ 2` (line 7150). `Prop_NN_almost_constant_selfsimilar` gives `r'ᵢ → ∞` with
`r'ᵢ² ≤ εᵢ⁻¹` at which the rows are selfsimilar, static, split and Cheeger–Gromov close
to `ℝ⁴`; `Lem_weak_bckwds_pseudo` (line 7164, using `Thm_SS_dimension_bound_limit` and
`Thm_limit_from_almost_cone`, both at `Δ = 2`) gives `lim 𝒩(r'ᵢ²) = 0`. The full
sequence form follows from the subsequence principle (every subsequence of rows satisfies
the same hypotheses), and finitely many `ρ i` may be reset to `1 ≤ (δ i)⁻¹`. -/
def CentredBlowDownEntropyStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop atTop ∧ (∀ i, ρ i ^ 2 ≤ (δ i)⁻¹) ∧
      Tendsto (fun i => pointedNashEntropy (X i).data.S.base.metric (X i).kernel
        ((z i).time - ρ i ^ 2) (z i).time (p i)) atTop (𝓝 0)

/-- **Squeeze from the blow-down.** If the centred entropies vanish in the limit at
scales `ρ i ² ≤ (δ i)⁻¹` with `ρ i → ∞`, they vanish in the limit at every fixed scale
`Λ² ≥ 1`, along the full sequence. -/
theorem centredEntropy_tendsto_zero_of_blowDown (hdim : Module.finrank ℝ E = 4)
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
    exact (X i).entropy_antitone_nonpos_of_regular_window hdim haT hJ (hstart i)
      (by linarith [htime i]) (p i) (pow_pos hΛ0 2) hsq (by rw [hwin]; exact hρδ i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hN tendsto_const_nhds
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

/-- **E2″ with vanishing limit entropy** (`Lem_improve_rrm_10`, line 7150 with its last
step), over E2″ (`CentredSplitStaticLimitStatement`) and the blow-down child. -/
theorem centredSplitStaticEntropyLimit_of_children
    (hE2 : CentredSplitStaticLimitStatement.{u} E)
    (hBlow : CentredBlowDownEntropyStatement.{u} E) :
    CentredSplitStaticEntropyLimitStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨Lim⟩ := hE2 hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    h12 h13 h14 h15
  obtain ⟨ρ, hρ, hρδ, hN⟩ := hBlow hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7
    h8 h9 h10 h11 h12 h13 h14 h15
  refine ⟨{ toCentredSplitStaticLimit := Lim, entropy_zero := fun Λ hΛ => ?_ }⟩
  have hfull := centredEntropy_tendsto_zero_of_blowDown hdim X p (fun i => (z i).time) δ h1
    h6 h7 h8 ρ hρ hρδ hN Λ hΛ
  exact tendsto_nhds_unique (Lim.entropy_converges Λ hΛ)
    (hfull.comp Lim.strictMono.tendsto_atTop)

/-- **`hLim` in dimension four** (`Cor_17.2` frontier child), over E2″ and the
blow-down child. -/
theorem centredSplitStaticEntropyLimit_four
    (hE2 : CentredSplitStaticLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hBlow : CentredBlowDownEntropyStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)) :=
  centredSplitStaticEntropyLimit_of_children hE2 hBlow

end RicciFlow.Bamler.Structure

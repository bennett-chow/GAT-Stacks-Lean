/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularityGeneric
import RicciFlow.Bamler.Structure.CodimTwoAlmostStatic

/-! # Almost staticity of codimension-two bad rows (`Cl_eps_static`), generic model

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_eps_static`
(line 5900), in the model-generic frame of `CanonicalSplittingRegularityGeneric.lean`.
The proof is that of `CodimTwoAlmostStatic.lean` with `finrank E = n` in place of
`finrank_euclideanSpace_fin`.

* `CodimTwoFlatLimitScalarStatementGen E n`: the open limit step, generic form.
* `codimTwoFlatLimitScalarStatementGen_euclidean_iff`: at `ℝⁿ` it is
  `CodimTwoFlatLimitScalarStatement n`.
* `codimTwoAlmostStaticGen_of_children`: the claim over that child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

section Gen
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

variable (E) in
/-- **Child (limit step, lines 5910–5914)**, generic form of
`CodimTwoFlatLimitScalarStatement`. -/
def CodimTwoFlatLimitScalarStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ θ ∈ Ioc (0 : ℝ) (1 / 4), ∀ C : ℝ,
      (∀ i, IntegrableOn (fun t => ∫ x,
          normSq0S ((X i).S.base.metric t) x 2 (metricRicciAt ((X i).S.base.metric t) x)
            ∂conjugateKernelMeasure (X i).S.base.metric (X i).K (X i).T (X i).p t)
          (Icc ((X i).T - 2 * θ) ((X i).T - θ)) ∧
        (∫ t in ((X i).T - 2 * θ)..((X i).T - θ), ∫ x,
          normSq0S ((X i).S.base.metric t) x 2 (metricRicciAt ((X i).S.base.metric t) x)
            ∂conjugateKernelMeasure (X i).S.base.metric (X i).K (X i).T (X i).p t) ≤ C) →
      ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
        (∫ t in ((X i).T - 2 * θ)..((X i).T - θ), ∫ x,
          metricScalarAt ((X i).S.base.metric t) x
            ∂conjugateKernelMeasure (X i).S.base.metric (X i).K (X i).T (X i).p t) ≤ η

/-! ## Bad rows -/

variable {n : ℕ} {Y : ℝ}

/-- The pole time lies strictly after the start of the splitting window. -/
theorem CodimTwoBadRowGen.start_lt (Z : CodimTwoBadRowGen.{u} E n Y) :
    splittingStart Z.T Z.tolerance 1 < Z.T :=
  (splitting_time_order Z.tolerance_mem.1 Z.tolerance_mem.2 one_pos).1.trans
    (splitting_time_order Z.tolerance_mem.1 Z.tolerance_mem.2 one_pos).2

theorem CodimTwoBadRowGen.isSolutionOn (Z : CodimTwoBadRowGen.{u} E n Y) : IsSolutionOn Z.S :=
  Z.flow.isSolutionOn_of_ordConnected Z.interval Z.start_lt Z.window

theorem CodimTwoBadRowGen.heatKernel (Z : CodimTwoBadRowGen.{u} E n Y) :
    IsEvolvingHeatKernel Z.S.base.metric (splittingStart Z.T Z.tolerance 1) Z.T Z.K :=
  Z.kernel _ _ Z.start_lt Z.window

theorem CodimTwoBadRowGen.locallySmooth (Z : CodimTwoBadRowGen.{u} E n Y) :
    MetricFamilyLocallySmoothOn Z.S.base.metric (splittingStart Z.T Z.tolerance 1) Z.T :=
  metricFamilyLocallySmoothOn_of_locallySmoothOn Z.flow.metric_local_extension Z.window

theorem CodimTwoBadRowGen.regularSlab (Z : CodimTwoBadRowGen.{u} E n Y) :
    Ioo (splittingStart Z.T Z.tolerance 1) Z.T ⊆ Z.D.regular :=
  ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans Z.window)).trans Z.regular

theorem CodimTwoBadRowGen.slab (Z : CodimTwoBadRowGen.{u} E n Y) :
    Ioc (splittingStart Z.T Z.tolerance 1) Z.T ⊆ Z.D.carrier :=
  Ioc_subset_Icc_self.trans Z.window

theorem CodimTwoBadRowGen.start_le_sub_one (Z : CodimTwoBadRowGen.{u} E n Y) :
    splittingStart Z.T Z.tolerance 1 ≤ Z.T - 1 := by
  have h1 : 1 ≤ Z.tolerance⁻¹ := (one_le_inv₀ Z.tolerance_mem.1).mpr Z.tolerance_mem.2.le
  simp only [splittingStart, one_pow, mul_one]
  linarith

/-- **The Ricci energy bound** (use of `Prop_improved_L2`, line 5907), generic model. -/
theorem CodimTwoBadRowGen.ricciEnergy_le (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n)
    (Z : CodimTwoBadRowGen.{u} E n Y) {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (1 / 4)) :
    IntegrableOn (fun t => ∫ x,
        normSq0S (Z.S.base.metric t) x 2 (metricRicciAt (Z.S.base.metric t) x)
          ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t)
        (Icc (Z.T - 2 * θ) (Z.T - θ)) ∧
      (∫ t in (Z.T - 2 * θ)..(Z.T - θ), ∫ x,
        normSq0S (Z.S.base.metric t) x 2 (metricRicciAt (Z.S.base.metric t) x)
          ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t) ≤
        ((n : ℝ) / (2 * θ) + n) / 2 := by
  let : Nonempty Z.M := ⟨Z.p⟩
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let a := splittingStart Z.T Z.tolerance 1
  have ha1 : a ≤ Z.T - 1 := Z.start_le_sub_one
  have hs : a < Z.T - 2 * θ := by linarith [hθ.2]
  have hR (x : Z.M) : -(n : ℝ) ≤ metricScalarAt (Z.S.base.metric (Z.T - 2 * θ)) x := by
    have hT2 : Z.T - 2 * θ ≤ Z.T := by linarith [hθ.1]
    have hh := scalar_lower_bound_from_finite_past Z.S Z.isSolutionOn hs
      (fun _ hz => Z.slab ⟨hz.1, hz.2.trans hT2⟩)
      (fun _ hz => Z.regularSlab ⟨hz.1, hz.2.trans_le hT2⟩) x
    rw [hdim, neg_div] at hh
    have hd : 1 ≤ 2 * (Z.T - 2 * θ - a) := by linarith [hθ.2]
    have hq : (n : ℝ) / (2 * (Z.T - 2 * θ - a)) ≤ n :=
      div_le_self (Nat.cast_nonneg n) hd
    exact le_trans (by linarith) hh
  have hh := conjugate_ricci_energy_integrable_and_le_of_initial_scalar_lower Z.S
    (s := Z.T - 2 * θ) (d := Z.T - θ) Z.isSolutionOn Z.heatKernel
    Z.locallySmooth Z.regularSlab Z.window hs.le
    (by linarith [hθ.1]) (by linarith [hθ.1]) le_rfl
    (by rw [hdim]; omega) Z.p hR
  simp only [hdim, sub_neg_eq_add] at hh
  refine ⟨hh.1, hh.2.trans_eq ?_⟩
  congr 3
  ring

/-- One generic bad row with small tolerance and small later scalar average is almost
static at `δ`, for `2 ≤ n`. -/
theorem CodimTwoBadRowGen.isAlmostStatic_of_scalar_average (hdim : Module.finrank ℝ E = n)
    (hn : 2 ≤ n) (Z : CodimTwoBadRowGen.{u} E n Y) {δ θ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hθ : 0 < θ) (hθδ : 2 * θ ≤ δ)
    (htol : Z.tolerance < ((n : ℝ) / (2 * δ) + δ⁻¹ + 1)⁻¹)
    (havg : (∫ t in (Z.T - 2 * θ)..(Z.T - θ), ∫ x, metricScalarAt (Z.S.base.metric t) x
      ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t) ≤ θ * δ) :
    IsAlmostStatic Z.S Z.K Z.T δ 1 Z.p := by
  let : Nonempty Z.M := ⟨Z.p⟩
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have htinv : (n : ℝ) / (2 * δ) + δ⁻¹ + 1 < Z.tolerance⁻¹ := by
    have h := inv_strictAnti₀ Z.tolerance_mem.1 htol
    rwa [inv_inv] at h
  apply almostStatic_of_later_scalar_integral Z.S (u := Z.T - 2 * θ) (v := Z.T - θ)
    Z.isSolutionOn Z.p Z.heatKernel
    Z.locallySmooth Z.regularSlab Z.slab hδ
  · rw [hdim]
    simp only [splittingStart, one_pow, mul_one]
    linarith
  · simp only [splittingEnd, one_pow, mul_one]
    linarith
  · linarith
  · linarith
  · exact havg.trans_eq (by ring)

/-! ## Assembly -/

/-- **`Cl_eps_static` (line 5900) over the limit-step child**, generic model. -/
theorem codimTwoAlmostStaticGen_of_children
    (hFlat : CodimTwoFlatLimitScalarStatementGen.{u} E n) :
    CodimTwoAlmostStaticStatementGen.{u} E n := by
  intro hdim Y X hlim
  by_cases hn : n ≤ 1
  · exfalso
    have hbad := (X 0).bad
    rw [curvatureRadius_eq_top_of_finrank_le_one (X 0).S (by rw [hdim]; exact hn)] at hbad
    exact not_top_lt hbad
  have hn2 : 2 ≤ n := by omega
  apply exists_tendsto_zero_eventually_of_forall
    (P := fun δ i => IsAlmostStatic (X i).S (X i).K (X i).T δ 1 (X i).p)
  intro k
  set δ : ℝ := 1 / ((k : ℝ) + 2) with hδdef
  have hδ : δ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [hδdef, div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  set θ : ℝ := δ / 4 with hθdef
  have hθ : θ ∈ Ioc (0 : ℝ) (1 / 4) := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hc : 0 < ((n : ℝ) / (2 * δ) + δ⁻¹ + 1)⁻¹ := by
    have : 0 < δ := hδ.1
    positivity
  filter_upwards [hFlat hdim Y X hlim θ hθ (((n : ℝ) / (2 * θ) + n) / 2)
      (fun i => (X i).ricciEnergy_le hdim hn2 hθ) (θ * δ) (mul_pos hθ.1 hδ.1),
    hlim.eventually_lt_const hc] with i havg htol
  exact (X i).isAlmostStatic_of_scalar_average hdim hn2 hδ hθ.1 (by linarith [hδ.1]) htol havg

end Gen

/-! ## Bridge at `ℝⁿ` -/

/-- At `E = ℝⁿ` the generic limit-step child is `CodimTwoFlatLimitScalarStatement n`. -/
theorem codimTwoFlatLimitScalarStatementGen_euclidean_iff (n : ℕ) :
    CodimTwoFlatLimitScalarStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n ↔
      CodimTwoFlatLimitScalarStatement.{u} n := by
  constructor
  · intro h Y X hlim
    exact h finrank_euclideanSpace_fin Y (fun i => (X i).toGen) hlim
  · intro h _ Y X hlim
    exact h Y (fun i => (X i).toCanonical) hlim

end RicciFlow.Bamler.Structure

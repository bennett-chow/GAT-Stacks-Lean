/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedPastThreeSplitRegularity

/-! # Prop 16.1 in a model-generic canonical frame

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition
`Prop_eps_reg_codim_2` (line 5862) and its proof (lines 5876–5976).

The canonical frame of `EpsRegCodimTwo.lean` fixes the model `EuclideanSpace ℝ (Fin n)`.
Here the model is an arbitrary finite-dimensional inner product space `E`, and the
number `n` of the statement is a separate parameter; the open children require
`Module.finrank ℝ E = n`. At `E = EuclideanSpace ℝ (Fin n)` every generic statement
has the binders of the canonical one, so the bridges are definitional.

* `CanonicalCodimTwoRegularityGen E n`, `CanonicalCodimTwoUnitRegularityGen E n Y`,
  `CodimTwoBadRowGen E n Y`: the generic statements and bad rows.
* `canonicalCodimTwoRegularityGen_euclidean_iff`: at `ℝⁿ` the generic statement is
  `CanonicalCodimTwoRegularity n`.
* `nativeCodimTwoRegularity_of_gen`: for `finrank E = n` it is
  `NativeCodimTwoRegularity E`; no model transport is involved.
* Proved generic steps: the counterexample sequence, the negative entropy gap
  (Bamler I, Theorem 10.2, applied in the model `E`), scale normalization, and the
  assembly over the two geometric children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Statements -/

section Statements
variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Prop 16.1** (`Prop_eps_reg_codim_2`, line 5862) in the model `E`, every scale,
with `n - 1` strong coordinates. -/
def CanonicalCodimTwoRegularityGen (n : ℕ) : Prop :=
  ∀ Y : ℝ, ∃ ε : ℝ, ε ∈ Ioo (0 : ℝ) 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [CompactSpace M]
      (D : RealTimeInterval) (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D),
      OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
      RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
      ∀ K : KernelFunction M, IsEvolvingHeatKernelOn S.base.metric D.carrier K →
      ∀ (p : M) (T r : ℝ), 0 < r →
        Icc (splittingStart T ε r) T ⊆ D.carrier →
        -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
        IsStronglySplit S.base.metric K T ε r p ((n : ℤ) - 1) →
        ENNReal.ofReal (ε * r) ≤ curvatureRadius S p T

/-- Prop 16.1 in the model `E` at unit scale for one entropy bound `Y`. -/
def CanonicalCodimTwoUnitRegularityGen (n : ℕ) (Y : ℝ) : Prop :=
  ∃ ε : ℝ, ε ∈ Ioo (0 : ℝ) 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [CompactSpace M]
      (D : RealTimeInterval) (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D),
      OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
      RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
      ∀ K : KernelFunction M, IsEvolvingHeatKernelOn S.base.metric D.carrier K →
      ∀ (p : M) (T : ℝ),
        Icc (splittingStart T ε 1) T ⊆ D.carrier →
        -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p →
        IsStronglySplit S.base.metric K T ε 1 p ((n : ℤ) - 1) →
        ENNReal.ofReal ε ≤ curvatureRadius S p T

/-- One bad row of the unit statement in the model `E`; the fields are those of
`CodimTwoBadRow` with `E` in place of `ℝⁿ`. -/
structure CodimTwoBadRowGen (n : ℕ) (Y : ℝ) where
  /-- The closed manifold. -/
  M : Type u
  [topology : TopologicalSpace M]
  [charted : ChartedSpace E M]
  [smooth : IsManifold 𝓘(ℝ, E) ∞ M]
  [t2 : T2Space M]
  [compact : CompactSpace M]
  /-- The time domain. -/
  D : RealTimeInterval
  /-- The solution. -/
  S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D
  interval : OrdConnected D.carrier
  regular : interior D.carrier ⊆ D.regular
  flow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier
  /-- The full kernel on the domain. -/
  K : KernelFunction M
  kernel : IsEvolvingHeatKernelOn S.base.metric D.carrier K
  /-- The pole. -/
  p : M
  /-- The pole time. -/
  T : ℝ
  /-- The tolerance. -/
  tolerance : ℝ
  tolerance_mem : tolerance ∈ Ioo (0 : ℝ) 1
  window : Icc (splittingStart T tolerance 1) T ⊆ D.carrier
  entropy : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p
  split : IsStronglySplit S.base.metric K T tolerance 1 p ((n : ℤ) - 1)
  bad : curvatureRadius S p T < ENNReal.ofReal tolerance

attribute [instance] CodimTwoBadRowGen.topology CodimTwoBadRowGen.charted
  CodimTwoBadRowGen.smooth CodimTwoBadRowGen.t2 CodimTwoBadRowGen.compact

/-- **Child (almost staticity, `Cl_eps_static`, line 5900)**, generic form. -/
def CodimTwoAlmostStaticStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p

/-- **Child (cone and half-space contradiction, lines 5915–5976)**, generic form. -/
def CodimTwoStaticConeContradictionStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∃ κ : ℝ, 0 < κ ∧ ∀ᶠ i in atTop,
      pointedNashEntropy (X i).S.base.metric (X i).K ((X i).T - 1) (X i).T (X i).p < -κ) →
    False

end Statements

/-! ## Bridges to the canonical and native frames -/

/-- At `E = ℝⁿ` the generic statement is the canonical one. -/
theorem canonicalCodimTwoRegularityGen_euclidean_iff (n : ℕ) :
    CanonicalCodimTwoRegularityGen.{u} (EuclideanSpace ℝ (Fin n)) n ↔
      CanonicalCodimTwoRegularity.{u} n :=
  Iff.rfl

/-- At `E = ℝⁿ` the generic unit statement is the canonical one. -/
theorem canonicalCodimTwoUnitRegularityGen_euclidean_iff (n : ℕ) (Y : ℝ) :
    CanonicalCodimTwoUnitRegularityGen.{u} (EuclideanSpace ℝ (Fin n)) n Y ↔
      CanonicalCodimTwoUnitRegularity.{u} n Y :=
  Iff.rfl

section Rows
variable {n : ℕ} {Y : ℝ}

/-- A canonical bad row as a generic bad row at `E = ℝⁿ`. -/
def CodimTwoBadRow.toGen (X : CodimTwoBadRow.{u} n Y) :
    CodimTwoBadRowGen.{u} (EuclideanSpace ℝ (Fin n)) n Y :=
  ⟨X.M, X.D, X.S, X.interval, X.regular, X.flow, X.K, X.kernel, X.p, X.T, X.tolerance,
    X.tolerance_mem, X.window, X.entropy, X.split, X.bad⟩

/-- A generic bad row at `E = ℝⁿ` as a canonical bad row. -/
def CodimTwoBadRowGen.toCanonical (X : CodimTwoBadRowGen.{u} (EuclideanSpace ℝ (Fin n)) n Y) :
    CodimTwoBadRow.{u} n Y :=
  ⟨X.M, X.D, X.S, X.interval, X.regular, X.flow, X.K, X.kernel, X.p, X.T, X.tolerance,
    X.tolerance_mem, X.window, X.entropy, X.split, X.bad⟩

end Rows

/-- At `E = ℝⁿ` the generic almost-static child is the canonical one. -/
theorem codimTwoAlmostStaticStatementGen_euclidean_iff (n : ℕ) :
    CodimTwoAlmostStaticStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n ↔
      CodimTwoAlmostStaticStatement.{u} n := by
  constructor
  · intro h Y X hlim
    exact h finrank_euclideanSpace_fin Y (fun i => (X i).toGen) hlim
  · intro h _ Y X hlim
    exact h Y (fun i => (X i).toCanonical) hlim

/-- At `E = ℝⁿ` the generic cone contradiction child is the canonical one. -/
theorem codimTwoStaticConeContradictionStatementGen_euclidean_iff (n : ℕ) :
    CodimTwoStaticConeContradictionStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n ↔
      CodimTwoStaticConeContradictionStatement.{u} n := by
  constructor
  · intro h Y X δ hlim hδ hst hgap
    exact h finrank_euclideanSpace_fin Y (fun i => (X i).toGen) δ hlim hδ hst hgap
  · intro h _ Y X δ hlim hδ hst hgap
    exact h Y (fun i => (X i).toCanonical) δ hlim hδ hst hgap

section Model
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For `finrank E = n` the generic statement is the native one. -/
theorem nativeCodimTwoRegularity_of_gen {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (h : CanonicalCodimTwoRegularityGen.{u} E n) : NativeCodimTwoRegularity.{u} E := by
  subst hdim
  exact h

/-! ## Bamler I, Theorem 10.2 in the model `E` -/

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle

/-- `exists_canonical_entropy_regularity_scale_all_dimensions` in the model `E`. -/
theorem exists_entropy_regularity_scale_model :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
        [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (D : RealTimeInterval) (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D),
        OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
        RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
        ∀ K : KernelFunction M, IsEvolvingHeatKernelOn S.base.metric D.carrier K →
          ∀ (x : M) (t r : ℝ), 0 < r →
            Icc (t - r ^ 2) t ⊆ D.carrier →
            -ε ≤ pointedNashEntropy S.base.metric K (t - r ^ 2) t x →
            ENNReal.ofReal (ε * r) ≤ curvatureRadius S x t := by
  by_cases hn : Module.finrank ℝ E = 0
  · refine ⟨1, by norm_num, le_rfl, ?_⟩
    intro M _ _ _ _ _ _ D S _ _ _ _ _ x t r _ _ _
    rw [curvatureRadius_eq_top_of_finrank_le_one S (by omega) x t]
    exact le_top
  have : NeZero (Module.finrank ℝ E) := ⟨hn⟩
  obtain ⟨ε, hε, hbound⟩ := exists_entropy_regularity_scale.{u, uE, uE} (I := 𝓘(ℝ, E))
  refine ⟨min ε 1, lt_min hε (by norm_num), min_le_right _ _, ?_⟩
  intro M _ _ _ _ _ _ D S hinterval hregular hflow K hK x t r hr hwindow hN
  have htime : t - r ^ 2 < t := by nlinarith [sq_pos_of_pos hr]
  have hS : IsSolutionOn S :=
    hflow.isSolutionOn_of_ordConnected hinterval htime hwindow
  let F : PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) D :=
    { M := M
      basepoint := x
      S := S
      isSolution := hS }
  let : CompactSpace F.M := inferInstanceAs (CompactSpace M)
  let : ConnectedSpace F.M := inferInstanceAs (ConnectedSpace M)
  have hNε : -ε ≤ pointedNashEntropy S.base.metric K (t - r ^ 2) t x :=
    (neg_le_neg (min_le_left ε 1)).trans hN
  have hraw : ENNReal.ofReal (ε * r) ≤ curvatureRadius S x t :=
    hbound D F hinterval hregular hflow K hK t r hr hwindow x hNε
  exact (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (min_le_left ε 1) hr.le)).trans hraw

/-! ## Proved steps -/

/-- Failure of the generic unit statement gives bad rows at the tolerances `1/(i+2)`. -/
theorem exists_codimTwoBadRowGen_sequence {n : ℕ} {Y : ℝ}
    (hfail : ¬ CanonicalCodimTwoUnitRegularityGen.{u} E n Y) :
    ∃ X : ℕ → CodimTwoBadRowGen.{u} E n Y,
      Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) := by
  have hrow (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
      ∃ X : CodimTwoBadRowGen.{u} E n Y, X.tolerance = ε := by
    by_contra hnone
    apply hfail
    refine ⟨ε, hε, ?_⟩
    intro M _ _ _ _ _ D S hi hreg hflow K hK p T hwindow hN hsplit
    by_contra hbad
    exact hnone ⟨⟨M, D, S, hi, hreg, hflow, K, hK, p, T, ε, hε, hwindow, hN, hsplit,
      lt_of_not_ge hbad⟩, rfl⟩
  have hmem (i : ℕ) : (1 / ((i : ℝ) + 2)) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  choose X hX using fun i => hrow _ (hmem i)
  refine ⟨X, ?_⟩
  simp only [hX]
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
    one_add_one_eq_two] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)

/-- Bamler I, Theorem 10.2, on generic bad rows with tolerances tending to zero: the
unit entropies have a uniform negative gap. -/
theorem CodimTwoBadRowGen.exists_negative_entropy_gap {n : ℕ} {Y : ℝ}
    (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ i in atTop,
      pointedNashEntropy (X i).S.base.metric (X i).K ((X i).T - 1) (X i).T (X i).p < -κ := by
  obtain ⟨e, he, -, hreg⟩ := exists_entropy_regularity_scale_model.{u} (E := E)
  refine ⟨e, he, ?_⟩
  filter_upwards [hlim.eventually_lt_const he] with i hi
  by_contra hn
  set Z := X i
  have hε := Z.tolerance_mem
  have hat : splittingStart Z.T Z.tolerance 1 < Z.T :=
    (splitting_time_order hε.1 hε.2 one_pos).1.trans (splitting_time_order hε.1 hε.2 one_pos).2
  have hKslab := Z.kernel _ _ hat Z.window
  let : PreconnectedSpace Z.M := hKslab.preconnectedSpace hat
  let : ConnectedSpace Z.M := ⟨⟨Z.p⟩⟩
  have hstart : splittingStart Z.T Z.tolerance 1 ≤ Z.T - 1 := by
    have h1 : 1 ≤ Z.tolerance⁻¹ := (one_le_inv₀ hε.1).mpr hε.2.le
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hwin : Icc (Z.T - 1 ^ 2) Z.T ⊆ Z.D.carrier := by
    rw [one_pow]
    exact (Icc_subset_Icc hstart le_rfl).trans Z.window
  have hN : -e ≤ pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1 ^ 2) Z.T Z.p := by
    rw [one_pow]
    exact le_of_not_gt hn
  have hb := hreg Z.M Z.D Z.S Z.interval Z.regular Z.flow Z.K Z.kernel Z.p Z.T 1 one_pos
    hwin hN
  rw [mul_one] at hb
  exact (not_lt_of_ge ((ENNReal.ofReal_le_ofReal hi.le).trans hb)) Z.bad

/-- **Scale normalization, generic** (first line of the proof of Prop 16.1):
parabolic rescaling by `r⁻²` about the pole. -/
theorem codimTwoScaleNormalizationGen {n : ℕ}
    (hunit : ∀ Y : ℝ, CanonicalCodimTwoUnitRegularityGen.{u} E n Y) :
    CanonicalCodimTwoRegularityGen.{u} E n := by
  intro Y
  obtain ⟨ε, hε, H⟩ := hunit Y
  refine ⟨ε, hε, ?_⟩
  intro M _ _ _ _ _ D S hD hreg hflow K hK p T r hr hwin hN hsplit
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  let c := (r ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr hr2
  have hstart : splittingStart T ε r < T :=
    (splitting_time_order hε.1 hε.2 hr).1.trans (splitting_time_order hε.1 hε.2 hr).2
  have hTD : T ∈ D.carrier := hwin ⟨hstart.le, le_rfl⟩
  have hinv : 1 < ε⁻¹ := (one_lt_inv₀ hε.1).mpr hε.2
  have hslab : Icc (T - r ^ 2) T ⊆ D.carrier := by
    refine (Icc_subset_Icc ?_ le_rfl).trans hwin
    simp only [splittingStart]
    nlinarith
  have hlt : T - r ^ 2 < T := by linarith
  let Shat := parabolicSolution S T c hc hTD
  let Khat := rescaledKernel (Module.finrank ℝ E) K c T
  have hKhat : IsEvolvingHeatKernelOn Shat.base.metric (parabolicInterval D T c hTD).carrier
      Khat :=
    hK.parabolic_rescale hflow.metric_local_extension c hc T
  have hflowhat : RicciFlow.Geometry.Flow.IsRicciFlowOn Shat.base.metric
      (parabolicInterval D T c hTD).carrier :=
    hflow.parabolic c hc T
  have hcr : c * r ^ 2 = 1 := inv_mul_cancel₀ hr2.ne'
  have h0 : c * (T - T) = 0 := by ring
  have h1 : c * (T - r ^ 2 - T) = 0 - 1 := by linear_combination -hcr
  have hsqrt : Real.sqrt c * r = 1 := by
    rw [Real.sqrt_inv, Real.sqrt_sq hr.le, inv_mul_cancel₀ hr.ne']
  have hwinhat : Icc (splittingStart 0 ε 1) 0 ⊆ (parabolicInterval D T c hTD).carrier := by
    apply parabolicInterval_Icc_subset_carrier T c hc hTD
    have hs : T + splittingStart 0 ε 1 / c = splittingStart T ε r := by
      simp only [splittingStart, c, one_pow, mul_one, zero_sub, div_inv_eq_mul]
      ring
    rw [hs, zero_div, add_zero]
    exact hwin
  have hentropy : pointedNashEntropy Shat.base.metric Khat (0 - 1) 0 p =
      pointedNashEntropy S.base.metric K (T - r ^ 2) T p := by
    have h := pointedNashEntropy_parabolic_rescale (hK (T - r ^ 2) T hlt hslab) le_rfl hlt
      le_rfl c hc T p
    rw [h0, h1] at h
    exact h
  have hsplithat : IsStronglySplit Shat.base.metric Khat 0 ε 1 p ((n : ℤ) - 1) := by
    have h := hsplit.rescaled hc T hε hr
    rw [h0, hsqrt] at h
    exact h
  have hb := H M (parabolicInterval D T c hTD) Shat
    (parabolicInterval_ordConnected hD T c hc hTD)
    (parabolicInterval_interior_subset_regular hreg T c hc hTD) hflowhat Khat hKhat p 0
    hwinhat (by rw [hentropy]; exact hN) hsplithat
  have hradius : curvatureRadius Shat p 0 =
      ENNReal.ofReal (Real.sqrt c) * curvatureRadius S p T := by
    rw [curvatureRadius_parabolicSolution]
    simp only [parabolicTime, zero_div, add_zero]
  rw [hradius] at hb
  calc ENNReal.ofReal (ε * r) = ENNReal.ofReal r * ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul hr.le, mul_comm]
    _ ≤ ENNReal.ofReal r * (ENNReal.ofReal (Real.sqrt c) * curvatureRadius S p T) :=
        mul_le_mul_right hb _
    _ = curvatureRadius S p T := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_comm r, hsqrt, ENNReal.ofReal_one,
          one_mul]

/-! ## Assembly -/

/-- **Prop 16.1 at unit scale in the model `E` over its geometric children.** -/
theorem canonicalCodimTwoUnitRegularityGen_of_children {n : ℕ}
    (hdim : Module.finrank ℝ E = n)
    (hStatic : CodimTwoAlmostStaticStatementGen.{u} E n)
    (hCone : CodimTwoStaticConeContradictionStatementGen.{u} E n) (Y : ℝ) :
    CanonicalCodimTwoUnitRegularityGen.{u} E n Y := by
  by_contra hfail
  obtain ⟨X, hlim⟩ := exists_codimTwoBadRowGen_sequence hfail
  obtain ⟨δ, hδ, hst⟩ := hStatic hdim Y X hlim
  exact hCone hdim Y X δ hlim hδ hst (CodimTwoBadRowGen.exists_negative_entropy_gap X hlim)

/-- **Prop 16.1 (`Prop_eps_reg_codim_2`) in the model `E` over its geometric
children**; scale normalization, the counterexample sequence and the entropy gap are
proved. -/
theorem canonicalCodimTwoRegularityGen_of_children {n : ℕ}
    (hdim : Module.finrank ℝ E = n)
    (hStatic : CodimTwoAlmostStaticStatementGen.{u} E n)
    (hCone : CodimTwoStaticConeContradictionStatementGen.{u} E n) :
    CanonicalCodimTwoRegularityGen.{u} E n :=
  codimTwoScaleNormalizationGen (canonicalCodimTwoUnitRegularityGen_of_children hdim hStatic hCone)

/-- **`NativeCodimTwoRegularity E` over the generic geometric children**, without
model transport. -/
theorem nativeCodimTwoRegularity_of_gen_children {n : ℕ}
    (hdim : Module.finrank ℝ E = n)
    (hStatic : CodimTwoAlmostStaticStatementGen.{u} E n)
    (hCone : CodimTwoStaticConeContradictionStatementGen.{u} E n) :
    NativeCodimTwoRegularity.{u} E :=
  nativeCodimTwoRegularity_of_gen hdim
    (canonicalCodimTwoRegularityGen_of_children hdim hStatic hCone)

end Model

end RicciFlow.Bamler.Structure

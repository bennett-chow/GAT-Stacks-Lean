/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable, Claude-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullbackSmooth
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.TypeOneOne
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.CurrentLinear
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.ConvergenceRestriction
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.PositivityStokes
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrentOriginal

/-!
# Assembly of the canonical potential current family (parent unit U2)

`output2` assembles the Output 2 clauses: (a) from L4 `output2a_clause`; (b) from parent
`currentValue_jPullback`; (c) from L4 `output2c_clause`; (d) from L3 `output2d_clause`;
(e) from parent `formDc_ofFunction` and `formDdc_ofFunction`.

`localFamilyAt` produces `hJ := jPullbackSmooth` (O1) with O2 `testUniversalProperty` and
O3 `canonicalJ_isComplexI`, and Outputs 1–5 for that same `hJ`; `compactPairingAt` gives
Output 6 for the same produced witness. The two universal contracts and `fullFamilyContract`
follow.

The original correspondence: the local passage of the original sources is derived from the
family's Outputs 1–3 for the family's own witness (positivity on `U` by the pointwise wedge
lemma, since the original approximants are semipositive only on `U`); the normalization is
`formDdc_ofFunction`; the pairing clause carries no orientation hypothesis, so it is derived
from the same Stokes lemma as Output 6 (i), for the family's witness and every basis.
-/

noncomputable section

open Set Filter MeasureTheory Bundle IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

universe uE uM

namespace ComplexManifold.PotentialCurrent

open DifferentialGeometry

section OneManifold

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [SecondCountableTopology M]

attribute [local instance] ComplexManifold.realIsManifold

/-- **Output 2**, assembled from its five clauses. -/
theorem output2 (hJ : JPullbackSmoothStatement (E := E) (M := M)) {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2) : Output2 hJ b hm := by
  intro g θ φ hθ hφ hlin _
  obtain ⟨ha1, ha2⟩ := output2a_clause hJ b hm g θ hφ hlin
  exact ⟨ha1, ha2, fun η _ => currentValue_jPullback hJ b hm hθ φ η,
    output2c_clause hJ b hm θ φ, output2d_clause g hφ b,
    fun ψ hψ => ⟨formDc_ofFunction hJ ψ hψ, formDdc_ofFunction hJ ψ hψ⟩⟩

/-- **Outputs 1–5 with the produced obligations**, on one manifold (no compactness). -/
theorem localFamilyAt : LocalFamilyAt (E := E) (M := M) :=
  ⟨jPullbackSmooth, testUniversalProperty, canonicalJ_isComplexI, fun b hm =>
    ⟨output1 jPullbackSmooth b hm, output2 jPullbackSmooth b hm, output3 jPullbackSmooth b hm,
      PositivityStokes.output4_of_outputs jPullbackSmooth b hm (output1 jPullbackSmooth b hm)
        (output2 jPullbackSmooth b hm) (output3 jPullbackSmooth b hm),
      output5 jPullbackSmooth b hm⟩⟩

/-- **Output 6 with the produced witness**, on one compact manifold. -/
theorem compactPairingAt [CompactSpace M] : CompactPairingAt (E := E) (M := M) :=
  ⟨jPullbackSmooth, fun b hm => PositivityStokes.output6 jPullbackSmooth b hm⟩

end OneManifold

/-- **The general local family** on every original manifold. -/
theorem localFamilyContract : LocalFamilyContract.{uE, uM} := by
  intro E _ _ _ _ _ M _ _ _ _ _
  exact localFamilyAt

/-- **The separate compact pairing** on every compact original manifold. -/
theorem compactPairingContract : CompactPairingContract.{uE, uM} := by
  intro E _ _ _ _ _ M _ _ _ _ _ _
  exact compactPairingAt

/-- **The full universal family.** -/
theorem fullFamilyContract : FullFamilyContract.{uE, uM} :=
  ⟨localFamilyContract, compactPairingContract⟩

end ComplexManifold.PotentialCurrent

namespace ComplexManifold.PotentialCurrent.Original

open DifferentialGeometry ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential (manifoldDdc)

section Pointwise

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] ComplexManifold.realIsManifold

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

/-- The pointwise wedge positivity at ONE point `x`: if `τ x (v, J v) ≥ 0` for all `v` at `x`,
then `τ ∧ η` has nonnegative coefficient at `x` on a complex oriented basis, for strongly
positive `η` of degree `2 (n - 1)`. Same route as
`PositiveCone.wedge_apply_nonneg_of_isSemipositive11`, which assumes it at every point. -/
theorem wedge_apply_nonneg_of_apply_nonneg_at [FiniteDimensional ℂ E] {n m : ℕ}
    (hm : m + 2 = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hb : ComplexManifold.IsComplexOriented b)
    {τ : Form E M 2} {x : M} (hτ : ∀ v : TangentSpace 𝓘(ℝ, E) x, 0 ≤ τ x ![v, J x v])
    (hmp : m = 2 * (n - 1)) {η : Form E M m} (hη : IsStronglyPositive (castForm hmp η)) :
    0 ≤ castForm (by omega : 2 + m = n * 2) (wedge τ η) x
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) := by
  let Jx : E →L[ℝ] E := J x
  let τx : E [⋀^Fin 2]→L[ℝ] ℝ := τ x
  let ηx : E [⋀^Fin m]→L[ℝ] ℝ := η x
  have hJx : ∀ v : E, Jx v = Complex.I • v := fun v => canonicalJ_isComplexI x v
  have hτx : ∀ v : E, 0 ≤ τx ![v, Jx v] := fun v => hτ v
  have hηx : ContinuousAlternatingMap.domDomCongr (finCongr hmp) ηx ∈
      stronglyPositiveCone Jx (n - 1) := hη x
  exact PositiveCone.wedge_apply_nonneg_of_cast_mem_stronglyPositiveCone Jx hJx hmp (by omega)
    b hb τx hτx hηx

end Pointwise

section Clauses

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [SecondCountableTopology M]

attribute [local instance] ComplexManifold.realIsManifold

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

/-- Positivity of the limit on test forms supported in `U`, from Outputs 1–3, when the smooth
approximants are semipositive only on `U`. -/
theorem currentValue_nonneg_of_locally_semipositive
    (hJ : JPullbackSmoothStatement (E := E) (M := M)) {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (h1 : Output1 hJ b hm) (h2 : Output2 hJ b hm) (h3 : Output3 hJ b hm)
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {θ : Form E M 2} {φ : M → ℝ}
    (hθ : IsClosedReal11 θ) (hφ : IsPhysicalL1Loc g φ)
    (hb : ComplexManifold.IsComplexOriented b) (U : Set M) (S : SmoothApproximation g θ φ)
    (hS : ∀ j, ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      0 ≤ (S.θs j + manifoldDdc (J (E := E) (M := M)) (S.φs j) (S.smooth j)) x ![v, J x v])
    {η : Form E M m} {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) (hη : VanishesOff η K)
    (hmp : m = 2 * (n - 1)) (hηsp : IsStronglyPositive (castForm hmp η)) :
    0 ≤ currentValue hJ b hm θ φ η := by
  refine ge_of_tendsto' (h3 g θ φ hθ hφ hb S η K hK hη).2.2 fun j => ?_
  have hφj : IsPhysicalL1Loc g (S.φs j) :=
    PositivityStokes.isPhysicalL1Loc_of_contMDiff g (S.smooth j)
  have hlin := (h1 g (S.θs j) (S.φs j) (S.closed11 j) hφj).1
  change 0 ≤ currentValue hJ b hm (S.θs j) (S.φs j) η
  rw [(h2 g (S.θs j) (S.φs j) (S.closed11 j) hφj hlin hb).2.2.2.1 (S.smooth j) η
    ⟨K, hK, hη⟩]
  refine PositiveIntegral.topIntegral_nonneg_of_apply_nonneg b _ fun x => ?_
  by_cases hx : x ∈ K
  · exact wedge_apply_nonneg_of_apply_nonneg_at hm b hb (hS j x (hKU hx)) hmp hηsp
  · have h0 : castForm (show 2 + m = n * 2 by omega)
        (wedge (S.θs j + manifoldDdc (J (E := E) (M := M)) (S.φs j) (S.smooth j)) η) x = 0 :=
      vanishesOff_castForm _ (vanishesOff_wedge_right _ hη) x hx
    rw [h0]
    exact le_rfl

/-- The original local passage (P37), from the family's Outputs 1–3 for the same witness. -/
theorem originalLinearCurrentPassage_of_outputs
    (hJ : JPullbackSmoothStatement (E := E) (M := M)) {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (h1 : Output1 hJ b hm) (h2 : Output2 hJ b hm) (h3 : Output3 hJ b hm) :
    OriginalLinearCurrentPassage hJ b hm := by
  intro g θ φ hθ hφ hb U S hS η K hK hKU hη
  exact ⟨(h3 g θ φ hθ hφ hb S η K hK hη).2.2, fun hmp hηsp =>
    currentValue_nonneg_of_locally_semipositive hJ b hm h1 h2 h3 hθ hφ hb (U : Set M) S
      (fun j x hx v => (hS j x hx v v).2) hK hKU hη hmp hηsp⟩

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SecondCountableTopology M] in
/-- The original normalization (main12): on functions `ddᶜ` is the production `manifoldDdc`. -/
theorem originalNormalization (hJ : JPullbackSmoothStatement (E := E) (M := M)) :
    OriginalNormalization hJ :=
  fun φ hφ => formDdc_ofFunction hJ φ hφ

/-- The original pairing clause, for every basis (no orientation hypothesis): `ddᶜ(h^{n-1}) = 0`
by closedness and `J`-invariance of `h`, so the current is the smooth pairing (the Stokes lemma
of Output 6 (i)). -/
theorem originalPairing (hJ : JPullbackSmoothStatement (E := E) (M := M)) {n m : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2) : OriginalPairing hJ b hm := by
  intro θ h φ _ _ _ hh _ hmp
  have hdH : exteriorDerivative (castForm hmp.symm (formWedgePow h (n - 1))) = 0 := by
    rw [exteriorDerivative_castForm, PositivityStokes.exteriorDerivative_formWedgePow hh.1,
      castForm_zero]
  have hjH : jPullback hJ (castForm hmp.symm (formWedgePow h (n - 1))) =
      castForm hmp.symm (formWedgePow h (n - 1)) := by
    rw [jPullback_castForm, PositivityStokes.jPullback_formWedgePow hJ hh.2]
  exact PositivityStokes.currentValue_eq_topIntegral_of_formDdc_eq_zero hJ b hm
    (PositivityStokes.formDdc_eq_zero_of_jPullback_eq hJ hjH hdH) θ φ

end Clauses

/-- **Correspondence, local part**: the general local family implies the original local clauses
(for the family's own produced witness), without compactness. -/
theorem originalLocalImpliedByFamily : OriginalLocalImpliedByFamily.{uE, uM} := by
  intro hF E _ _ _ _ _ M _ _ _ _ _
  obtain ⟨hJ, -, -, hO⟩ := hF E M
  exact ⟨hJ, originalNormalization hJ, fun b hm =>
    originalLinearCurrentPassage_of_outputs hJ b hm (hO b hm).1 (hO b hm).2.1 (hO b hm).2.2.1⟩

/-- **Correspondence, pairing part**: for the family's produced witness on every compact
manifold. -/
theorem originalPairingImpliedByFamily : OriginalPairingImpliedByFamily.{uE, uM} := by
  intro hF E _ _ _ _ _ M _ _ _ _ _ _
  obtain ⟨hJ, -⟩ := hF E M
  exact ⟨hJ, fun b hm => originalPairing hJ b hm⟩

/-- **The literal original correspondence.** -/
theorem originalImpliedByFamily : OriginalImpliedByFamily.{uE, uM} :=
  ⟨originalLocalImpliedByFamily, originalPairingImpliedByFamily⟩

/-- **The original local clauses**, produced on every original manifold. -/
theorem originalLocalHolds : OriginalLocalHolds.{uE, uM} :=
  originalLocalImpliedByFamily localFamilyContract

/-- **The original pairing**, produced on every compact original manifold. -/
theorem originalPairingHolds : OriginalPairingHolds.{uE, uM} :=
  originalPairingImpliedByFamily compactPairingContract

end ComplexManifold.PotentialCurrent.Original

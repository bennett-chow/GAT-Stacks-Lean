/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable Helper2, Claude-assisted)
-/
/-
Unit P2r (the related development): repair of the frozen P2 `PositivityStokes.lean`
(seal a5e148e9…, compiled as attempt P017 with the added `Support` import) from the real
compiler diagnostics of P017 (2 errors, 16 warnings); elaborated in the final whole-chain run.
No `sorry`, `admit`, `axiom`, `native_decide` or placeholder proof, and no hypothesis
containing its own conclusion. Same declaration names and statements as P2; nothing weakened.
See the project notes (one line per diagnostic).

Base contract (read-only): A04 `RicciFlow/Analysis/Complex/CanonicalPotentialCurrent.lean`,
sha256 ae21830cb2b07e5dd58b1ac5c14037c5a5f7ec80bbcd804245d7732cf6c334ba.
P1 (frozen, seal e2b702e6…): modules `…CanonicalPotentialCurrent.PositiveCone` and
`…CanonicalPotentialCurrent.TopIntegralNonneg`.

Contents. Output 4 (i)–(iii) and Output 6 (i)–(iv), plus the `formWedgePow` lemmas that
Helper2 owns (`d(h^p) = 0`, `J^*(h^p) = h^p`, `ddᶜ(h^p) = 0`) and two Stokes-after-Leibniz
lemmas. The following belong to Helper1 and are referenced BY NAME ONLY (the project notes §5):
the degree-cast algebra, the `jPullback` lemmas, DD, and the weighted-integral zero lemma.
Outputs 1–3 are consumed as the contract propositions `Output1/2/3 hJ b hm`.

Output 6 takes `[CompactSpace M]` as a binder of the theorem, so the same text elaborates
against the A04 signature (`def Output6 [CompactSpace M]`) and the A05 signature (no argument).
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.PositiveCone
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.TopIntegralNonneg
import RicciFlow.LinearAlgebra.CompatibleTwoFormVolume
-- Helper1 modules (requested; named only, not implemented here):
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.Cast
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.FormDc
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.Support
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.WeightedIntegral

/-!
# Positivity, closedness and the compact pairing of the canonical potential current (P2)

* Output 4 (i): positivity passes to the limit through the LINEAR values `T_{θⱼ,φⱼ}(η)`
  (Output 3 (ii)). Each smooth value is `∫ (θⱼ + ddᶜφⱼ) ∧ η ≥ 0` (Output 2 (c) + P1). No
  nonlinear wedge limit is taken.
* Output 4 (ii): `T(dξ) = ∫ θ ∧ dξ + ∫ φ · ddᶜ(dξ) = 0`, by Leibniz/Stokes for closed `θ` and
  by DD `ddᶜ ∘ d = 0`.
* Output 4 (iii): arithmetic.
* Output 6: `H := h^{n-1}` is closed and `J`-invariant, so `ddᶜH = 0` (i). `∫ ddᶜφ ∧ H = 0`
  by Leibniz/Stokes (ii). `H` is strongly positive by P1 (iii). At `n = 1`, `θ ∧ 1 = θ` (iv).
-/

noncomputable section

open Set Filter MeasureTheory Bundle IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent.PositivityStokes

open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge reindex chartTopCoefficient
  chartTopIntegral chartPullback)
open DifferentialGeometry.ComplexDifferential (manifoldDc manifoldDdc)
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)

universe uE uM

-- (P2r) Only the binders every lemma uses (`unusedSectionVars`, P017), as in the parent's
-- P002 repairs of `Cast` and `JPullback`. The finite-dimensional, Borel and topological
-- hypotheses are section variables of §2 and §5 and explicit binders of §4, where they are used.
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

-- The real manifold structure of the original holomorphic atlas, as in the accepted
-- `ComplexTopFormIntegral` leaf.
attribute [local instance] ComplexManifold.realIsManifold

-- The Borel σ-algebra of the ORIGINAL topology.
-- (final lint) `private`, as in production and the statement modules (`defsWithUnderscore`,
-- `docBlame`, `docBlameThm` on the auto-named local instances).
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

-- (repair 1, project review) Local compactness is DERIVED from the original finite-dimensional
-- complex charted structure; σ-compactness then follows from Mathlib's instance
-- `sigmaCompactSpace_of_locallyCompact_secondCountable` with the original second-countable
-- topology. No caller hypothesis is added; this also covers every open submanifold `U`.
-- (A03 correction) As a local instance this has no synthesis order (`ChartedSpace E M` needs the
-- topology of `E`), so the same derived instance is supplied by `letI` where it is used: in `μ`.

-- (repair 3, project review) The existing DG normed structures on tangent spaces, as local instances.
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

/-! ## §1 Zero, support and closedness algebra of forms (Helper2-owned)

The only degree casts used here go through Helper1 names: `castForm_zero`, `castForm_castForm`,
`castForm_rfl`, `exteriorDerivative_castForm`. -/

section Algebra

/-- Left zero of the wedge of forms. -/
theorem form_zero_wedge {k l : ℕ} (β : Form E M l) : wedge (0 : Form E M k) β = 0 := by
  have h := DifferentialGeometry.DifferentialForm.smul_wedge (0 : ℝ) (0 : Form E M k) β
  rwa [zero_smul, zero_smul] at h

/-- Right zero of the wedge of forms. -/
theorem form_wedge_zero {k l : ℕ} (α : Form E M k) : wedge α (0 : Form E M l) = 0 := by
  have h := DifferentialGeometry.DifferentialForm.wedge_smul (0 : ℝ) α (0 : Form E M l)
  rwa [zero_smul, zero_smul] at h

/-- `d 0 = 0`. -/
theorem form_exteriorDerivative_zero {k : ℕ} : exteriorDerivative (0 : Form E M k) = 0 := by
  have h := DifferentialGeometry.DifferentialForm.exteriorDerivative_smul (0 : ℝ)
    (0 : Form E M k)
  rwa [zero_smul, zero_smul] at h

/-- Every form vanishes off `univ`. -/
theorem vanishesOff_univ {k : ℕ} (α : Form E M k) : VanishesOff α univ :=
  fun x hx => absurd (mem_univ x) hx

/-- Support of a wedge: if the left factor vanishes off `K`, so does the wedge. -/
theorem vanishesOff_wedge_left {k l : ℕ} {γ : Form E M k} {K : Set M}
    (hγ : VanishesOff γ K) (β : Form E M l) : VanishesOff (wedge γ β) K := fun x hx => by
  change ContinuousAlternatingMap.wedgeProduct
      (γ x : TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℝ)
      (β x : TangentSpace 𝓘(ℝ, E) x [⋀^Fin l]→L[ℝ] ℝ) (ContinuousLinearMap.mul ℝ ℝ) = 0
  rw [hγ x hx]
  exact PositiveCone.wedge_zero_of_left _

/-- Support of a wedge: if the right factor vanishes off `K`, so does the wedge. -/
theorem vanishesOff_wedge_right {k l : ℕ} (θ : Form E M k) {ξ : Form E M l} {K : Set M}
    (hξ : VanishesOff ξ K) : VanishesOff (wedge θ ξ) K := fun x hx => by
  change ContinuousAlternatingMap.wedgeProduct
      (θ x : TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℝ)
      (ξ x : TangentSpace 𝓘(ℝ, E) x [⋀^Fin l]→L[ℝ] ℝ) (ContinuousLinearMap.mul ℝ ℝ) = 0
  rw [hξ x hx]
  exact PositiveCone.wedge_zero_of_right _

/-- The constant `0`-form one is a right unit of the wedge (production scalar-unit lemma). -/
theorem wedge_oneForm {k : ℕ} (θ : Form E M k) : wedge θ (oneForm E M) = θ := by
  apply ContMDiffSection.ext
  intro x
  exact ContinuousAlternatingMap.wedgeProduct_scalar_unit
    (θ x : TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℝ)

/-- The constant function one is closed. -/
theorem exteriorDerivative_oneForm : exteriorDerivative (oneForm E M) = 0 := by
  apply ContMDiffSection.ext
  intro x
  change (exteriorDerivative (oneForm E M) x : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) = 0
  ext v
  -- (P2r) `v : Fin (0 + 1) → _`; instance search does not see `Fin (0 + 1)` as `Fin 1` (P017
  -- l.145), so the explicit core lemma `Fin.fin_one_eq_zero` replaces `Subsingleton.elim`.
  have hv : v = fun _ : Fin 1 => v 0 := funext fun i => congrArg v (Fin.fin_one_eq_zero i)
  have hd := DifferentialGeometry.DifferentialForm.exteriorDerivative_ofFunction_apply
    (IM := 𝓘(ℝ, E)) (fun _ : M => (1 : ℝ)) contMDiff_const x (v 0)
  rw [mvfderiv_const] at hd
  rw [hv]
  exact hd

/-- Closed wedge closed is closed (DG Leibniz; `Fin.finAddFlipAssoc` is a `finCongr`). -/
theorem exteriorDerivative_wedge_eq_zero {k l : ℕ} {α : Form E M k} {β : Form E M l}
    (hα : exteriorDerivative α = 0) (hβ : exteriorDerivative β = 0) :
    exteriorDerivative (wedge α β) = 0 := by
  have hL := DifferentialGeometry.DifferentialForm.exteriorDerivative_wedge α β
  rw [hα, hβ, form_zero_wedge, form_wedge_zero, smul_zero, add_zero] at hL
  have hL' : castForm (Nat.add_assoc k l 1) (exteriorDerivative (wedge α β)) =
      castForm (by omega : k + 1 + l = k + (l + 1)) (0 : Form E M (k + 1 + l)) := hL
  rw [castForm_zero] at hL'
  have h2 := congrArg (castForm (Nat.add_assoc k l 1).symm) hL'
  rwa [castForm_zero, castForm_castForm, castForm_rfl] at h2

/-- `d(h^p) = 0` for a closed 2-form `h` (Helper2 export). -/
theorem exteriorDerivative_formWedgePow {h : Form E M 2} (hh : exteriorDerivative h = 0) :
    ∀ p : ℕ, exteriorDerivative (formWedgePow h p) = 0
  | 0 => by
    change exteriorDerivative (castForm (by omega : 0 = 2 * 0) (oneForm E M)) = 0
    rw [exteriorDerivative_castForm, exteriorDerivative_oneForm, castForm_zero]
  | p + 1 => by
    change exteriorDerivative (castForm (by omega : 2 + 2 * p = 2 * (p + 1))
      (wedge h (formWedgePow h p))) = 0
    rw [exteriorDerivative_castForm,
      exteriorDerivative_wedge_eq_zero hh (exteriorDerivative_formWedgePow hh p), castForm_zero]

end Algebra

/-! ## §2 Stokes after Leibniz -/

section Stokes

-- (P2r) Both lemmas use all five: `FiniteDimensional` for the derived local compactness, the
-- Borel structure of `E` for `topIntegral`, and `T2Space` and second countability (with the
-- derived local compactness: `SigmaCompactSpace`) for global Stokes.
variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SecondCountableTopology M]

/-- `∫ θ ∧ dξ = 0` for closed `θ` and compactly supported `ξ`, in any degrees, after any
degree cast to the top degree. -/
theorem topIntegral_castForm_wedge_exteriorDerivative_eq_zero {k l N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) {θ : Form E M k} (hθ : exteriorDerivative θ = 0)
    (ξ : Form E M l) (e : k + (l + 1) = N) {K : Set M} (hK : IsCompact K)
    (hξ : VanishesOff ξ K) :
    ComplexManifold.topIntegral b (castForm e (wedge θ (exteriorDerivative ξ))) = 0 := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  have hL := DifferentialGeometry.DifferentialForm.exteriorDerivative_wedge θ ξ
  rw [hθ, form_zero_wedge] at hL
  have hL' : castForm (Nat.add_assoc k l 1) (exteriorDerivative (wedge θ ξ)) =
      castForm (by omega : k + 1 + l = k + (l + 1)) (0 : Form E M (k + 1 + l)) +
        (-1 : ℝ) ^ k • wedge θ (exteriorDerivative ξ) := hL
  rw [castForm_zero, zero_add] at hL'
  have hsq : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hX : wedge θ (exteriorDerivative ξ) =
      ((-1 : ℝ) ^ k) • castForm (Nat.add_assoc k l 1) (exteriorDerivative (wedge θ ξ)) := by
    rw [hL', smul_smul, hsq, one_smul]
  rw [hX, castForm_smul, ComplexManifold.topIntegral_smul, castForm_castForm,
    topIntegral_castForm, ComplexManifold.topIntegral_exteriorDerivative_eq_zero _ (wedge θ ξ)
      hK (vanishesOff_wedge_right θ hξ), mul_zero]

/-- `∫ dγ ∧ β = 0` for a compactly supported 1-form `γ` and a closed form `β`, after a degree
cast to the top degree (used with `γ = dᶜφ`, `dγ = ddᶜφ`). -/
theorem topIntegral_castForm_exteriorDerivative_wedge_eq_zero {l N : ℕ}
    (b : Module.Basis (Fin N) ℝ E) (γ : Form E M 1) {β : Form E M l}
    (hβ : exteriorDerivative β = 0) (e : 1 + 1 + l = N) {K : Set M} (hK : IsCompact K)
    (hγ : VanishesOff γ K) :
    ComplexManifold.topIntegral b (castForm e (wedge (exteriorDerivative γ) β)) = 0 := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  have hL := DifferentialGeometry.DifferentialForm.exteriorDerivative_wedge γ β
  rw [hβ, form_wedge_zero, smul_zero, add_zero] at hL
  have hL' : castForm (Nat.add_assoc 1 l 1) (exteriorDerivative (wedge γ β)) =
      castForm (by omega : 1 + 1 + l = 1 + (l + 1)) (wedge (exteriorDerivative γ) β) := hL
  have h2 := congrArg (castForm (by omega : 1 + (l + 1) = 1 + 1 + l)) hL'
  rw [castForm_castForm, castForm_castForm, castForm_rfl] at h2
  rw [← h2, castForm_castForm, topIntegral_castForm]
  exact ComplexManifold.topIntegral_exteriorDerivative_eq_zero _ (wedge γ β) hK
    (vanishesOff_wedge_left hγ β)

end Stokes

/-! ## §3 `J`-invariance and `ddᶜ` of wedge powers (Helper2 exports) -/

section JInvariance

variable (hJ : JPullbackSmoothStatement (E := E) (M := M))

/-- `J^*(h^p) = h^p` for a `J`-invariant 2-form `h` (pointwise, via P1). -/
theorem jPullback_formWedgePow {h : Form E M 2}
    (hinv : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), h x ![J x v, J x w] = h x ![v, w])
    (p : ℕ) : jPullback hJ (formWedgePow h p) = formWedgePow h p := by
  have hx : ∀ x : M, (h x : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ).compContinuousLinearMap
      (J x) = (h x : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) := by
    intro x
    ext v
    have hJv : (⇑(J x : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) ∘ v) =
        ![J x (v 0), J x (v 1)] := by
      funext i
      fin_cases i <;> rfl
    have hv : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hJv, hinv x (v 0) (v 1), ← hv]
  apply ContMDiffSection.ext
  intro x
  change (formWedgePow h p x : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * p)]→L[ℝ] ℝ
      ).compContinuousLinearMap (J x) =
    (formWedgePow h p x : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * p)]→L[ℝ] ℝ)
  -- (P2r) Transport the data at `x` to the model `E`, as the contract's O3 and P1r do. In P017
  -- (l.248) the `rw` missed: the bundle fibre of `h x` and the `TangentSpace` instances agree
  -- only at default transparency. Every step below is a `change` or a term (default
  -- transparency); no `rw` crosses the two instance worlds.
  let hxE : E [⋀^Fin 2]→L[ℝ] ℝ := h x
  let Jx : E →L[ℝ] E := J x
  let F : E [⋀^Fin (2 * p)]→L[ℝ] ℝ := formWedgePow h p x
  have hxJ : hxE.compContinuousLinearMap Jx = hxE := hx x
  have hF : F = wedgePow p (fun _ => hxE) := PositiveCone.formWedgePow_apply h x p
  change F.compContinuousLinearMap Jx = F
  calc F.compContinuousLinearMap Jx
      = (wedgePow p fun _ => hxE).compContinuousLinearMap Jx :=
        congrArg (fun G : E [⋀^Fin (2 * p)]→L[ℝ] ℝ => G.compContinuousLinearMap Jx) hF
    _ = wedgePow p (fun _ => hxE.compContinuousLinearMap Jx) :=
        PositiveCone.wedgePow_compContinuousLinearMap Jx p _
    _ = wedgePow p (fun _ => hxE) := congrArg (wedgePow p) (funext fun _ => hxJ)
    _ = F := hF.symm

/-- `ddᶜα = 0` for a closed `J`-invariant form `α`. -/
theorem formDdc_eq_zero_of_jPullback_eq {k : ℕ} {α : Form E M k}
    (hj : jPullback hJ α = α) (hd : exteriorDerivative α = 0) : formDdc hJ α = 0 := by
  unfold formDdc formDc
  rw [hj, hd, jPullback_zero, smul_zero, form_exteriorDerivative_zero]

/-- `ddᶜ(h^p) = 0` for a closed real (1,1) form `h` (Helper2 export). -/
theorem formDdc_formWedgePow {h : Form E M 2} (hh : IsClosedReal11 h) (p : ℕ) :
    formDdc hJ (formWedgePow h p) = 0 :=
  formDdc_eq_zero_of_jPullback_eq hJ (jPullback_formWedgePow hJ hh.2 p)
    (exteriorDerivative_formWedgePow hh.1 p)

/-- `ddᶜ 1 = 0`. -/
theorem formDdc_oneForm : formDdc hJ (oneForm E M) = 0 :=
  formDdc_eq_zero_of_jPullback_eq hJ (jPullback_zero_degree hJ _) exteriorDerivative_oneForm

end JInvariance

/-! ## §4 Smooth potentials are physically locally integrable -/

/-- A smooth function is locally integrable for the native Riemannian measure of every `g`. -/
theorem isPhysicalL1Loc_of_contMDiff [FiniteDimensional ℂ E] [T2Space M]
    [SecondCountableTopology M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) : IsPhysicalL1Loc g f := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  have : IsLocallyFiniteMeasure (μ g) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isLocallyFiniteMeasure
      (I := 𝓘(ℝ, E)) (M := M) g
  exact hf.continuous.locallyIntegrable

/-! ## §5 Outputs 4 and 6 -/

section Current

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SecondCountableTopology M]
  (hJ : JPullbackSmoothStatement (E := E) (M := M))
  {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)

-- (P2r) Exactly the three binders the linter names (P017 l.288).
omit [FiniteDimensional ℂ E] [T2Space M] [SecondCountableTopology M] in
/-- If `ddᶜη = 0`, the current is the smooth pairing `∫ θ ∧ η`. -/
theorem currentValue_eq_topIntegral_of_formDdc_eq_zero {η : Form E M m}
    (hη : formDdc hJ η = 0) (θ : Form E M 2) (φ : M → ℝ) :
    currentValue hJ b hm θ φ η =
      ComplexManifold.topIntegral b (castForm (by omega) (wedge θ η)) := by
  unfold currentValue
  rw [hη, castForm_zero, weightedTopIntegral_zero, add_zero]

/-- Output 4 (ii) as a standalone lemma: `T_{θ,φ}(dξ) = 0` for closed `θ`. -/
theorem currentValue_castForm_exteriorDerivative_eq_zero {θ : Form E M 2}
    (hθ : exteriorDerivative θ = 0) (φ : M → ℝ) {m' : ℕ} (hm' : m' + 1 = m)
    (ξ : Form E M m') (hξ : IsTestForm ξ) :
    currentValue hJ b hm θ φ (castForm hm' (exteriorDerivative ξ)) = 0 := by
  subst hm'
  obtain ⟨K, hK, hξK⟩ := hξ
  rw [castForm_rfl, currentValue_eq_topIntegral_of_formDdc_eq_zero hJ b hm
    (formDdc_exteriorDerivative hJ ξ) θ φ]
  exact topIntegral_castForm_wedge_exteriorDerivative_eq_zero b hθ ξ _ hK hξK

/-- OUTPUT 4, from the contract propositions Output 1 (linearity, used only to feed Output 2),
Output 2 (clause (c), smooth agreement) and Output 3 (clause (ii), convergence). -/
theorem output4_of_outputs (h1 : Output1 hJ b hm) (h2 : Output2 hJ b hm)
    (h3 : Output3 hJ b hm) : Output4 hJ b hm := by
  intro g θ φ hθ hφ hb
  refine ⟨?_, ?_, ?_⟩
  · -- (i) positivity, passing to the limit through the linear values
    intro S hsemi hmp η hη hηsp
    obtain ⟨K, hK, hηK⟩ := hη
    refine ge_of_tendsto' (h3 g θ φ hθ hφ hb S η K hK hηK).2.2 fun j => ?_
    have hφj : IsPhysicalL1Loc g (S.φs j) := isPhysicalL1Loc_of_contMDiff g (S.smooth j)
    have hlin := (h1 g (S.θs j) (S.φs j) (S.closed11 j) hφj).1
    change 0 ≤ currentValue hJ b hm (S.θs j) (S.φs j) η
    rw [(h2 g (S.θs j) (S.φs j) (S.closed11 j) hφj hlin hb).2.2.2.1 (S.smooth j) η
      ⟨K, hK, hηK⟩]
    exact PositiveIntegral.topIntegral_wedge_nonneg_of_isSemipositive11 hm b hb (hsemi j) hmp
      hηsp
  · -- (ii) closedness
    intro m' hm' ξ hξ
    exact currentValue_castForm_exteriorDerivative_eq_zero hJ b hm hθ.1 φ hm' ξ hξ
  · -- (iii) in complex dimension one there is no test degree `m - 1`
    intro hn m' h
    omega

/-- OUTPUT 6 (compact pairing). `[CompactSpace M]` is a binder of the theorem, so the statement
elaborates against the A04 signature (`def Output6 [CompactSpace M]`) and the A05 one. -/
theorem output6 [CompactSpace M] : Output6 hJ b hm := by
  intro _ θ φ h _ _ _ hh hpos hmp
  have hdH : exteriorDerivative (castForm hmp.symm (formWedgePow h (n - 1))) = 0 := by
    rw [exteriorDerivative_castForm, exteriorDerivative_formWedgePow hh.1, castForm_zero]
  have hjH : jPullback hJ (castForm hmp.symm (formWedgePow h (n - 1))) =
      castForm hmp.symm (formWedgePow h (n - 1)) := by
    rw [jPullback_castForm, jPullback_formWedgePow hJ hh.2]
  have hi := currentValue_eq_topIntegral_of_formDdc_eq_zero hJ b hm
    (formDdc_eq_zero_of_jPullback_eq hJ hjH hdH) θ φ
  have hpow : IsStronglyPositive (formWedgePow h (n - 1)) :=
    PositiveCone.isStronglyPositive_formWedgePow_of_isClosedReal11 hh hpos (n - 1)
  refine ⟨hi, fun hφs => ?_, hpow, fun hT => ?_, fun hn1 h0 => ?_⟩
  · -- (ii) the `ddᶜφ` part integrates to zero against the closed form `h^{n-1}`
    have hd : ComplexManifold.topIntegral b (castForm (by omega : 2 + m = n * 2)
        (wedge (manifoldDdc (J (E := E) (M := M)) φ hφs)
          (castForm hmp.symm (formWedgePow h (n - 1))))) = 0 :=
      topIntegral_castForm_exteriorDerivative_wedge_eq_zero b
        (manifoldDc (J (E := E) (M := M)) φ hφs) hdH (by omega) isCompact_univ
        (vanishesOff_univ _)
    rw [DifferentialGeometry.DifferentialForm.add_wedge, castForm_add,
      ComplexManifold.topIntegral_add b _ _ isCompact_univ isCompact_univ (vanishesOff_univ _)
        (vanishesOff_univ _), hd, add_zero]
  · -- (iii), second half: a positive current pairs nonnegatively with `h^{n-1}`
    have hsp : IsStronglyPositive
        (castForm hmp (castForm hmp.symm (formWedgePow h (n - 1)))) := by
      rw [castForm_castForm, castForm_rfl]
      exact hpow
    rw [← hi]
    exact hT _ ⟨univ, isCompact_univ, vanishesOff_univ _⟩ hsp
  · -- (iv) dimension one: `T_{θ,φ}(1) = ∫ θ`
    subst h0
    rw [castForm_rfl, currentValue_eq_topIntegral_of_formDdc_eq_zero hJ b hm
      (formDdc_oneForm hJ) θ φ]
    exact congrArg
      (fun τ : Form E M 2 => ComplexManifold.topIntegral b (castForm (by omega) τ))
      (wedge_oneForm θ)

end Current

end ComplexManifold.PotentialCurrent.PositivityStokes

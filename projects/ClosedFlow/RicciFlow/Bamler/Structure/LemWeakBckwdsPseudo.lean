/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBlowDownEntropyProof

/-! # `Lem_weak_bckwds_pseudo` (frozen statement, unproved)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma `Lem_weak_bckwds_pseudo`
(lines 7165–7181, proof from line 7183). It is used at line 7160 in the proof of
`Lem_improve_rrm_10` (the blow-down step of Proposition 17.3) and is the missing step of
`CentredBlowDownSubseqEntropyStatement`.

Hypothesis (v), pointed Cheeger–Gromov convergence `(Mᵢ, g_{i,0}, xᵢ) → (ℝⁿ, 0)`, is written
here universe-polymorphically, through charts from the fixed model `ℝⁿ : Type` into the rows
`Mᵢ : Type u` (`EuclideanChartsConverge`): open domains `Uᵢ` exhausting `ℝⁿ`, smooth injective
maps `ψᵢ` with open image and `ψᵢ 0 = xᵢ`, whose pulled-back metric coefficients converge to
`δ_ab` in `C^∞` on compact sets. The splitting coordinates converge to the projection onto
the last `n - 2` factors in the same sense. This avoids the DifferentialGeometry
`PointedRiemannianConverges`, whose limit manifold must live in the universe of the
sequence.

Statement only. The owner of the proof is Lane C (coordinator, 2026-11-29).
-/

set_option autoImplicit false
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

/-- **Pointed Cheeger–Gromov convergence to `(ℝⁿ, 0)` at the times `T i`, by charts**
(hypothesis (v) of `Lem_weak_bckwds_pseudo`, line 7176, metric part). The domains `U i` are
open, contain `0`, and exhaust `ℝⁿ` (each compact set lies in `U i` eventually). The maps
`ψ i` are smooth and injective on `U i`, with open image, and `ψ i 0 = p i`. The coefficients
`gᵢ(T i)(dψᵢ eₐ, dψᵢ e_b)` converge to `δ_ab` in every `C^m` norm on every compact set. -/
def EuclideanChartsConverge (X : ℕ → ClosedUnitRicciSource.{u} E) (n : ℕ) (T : ℕ → ℝ)
    (p : ∀ i, (X i).data.M) (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M) : Prop :=
  (∀ i, IsOpen (U i) ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ U i ∧ ψ i 0 = p i) ∧
  (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∀ᶠ i in atTop, K ⊆ U i) ∧
  (∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (ψ i) (U i) ∧
    InjOn (ψ i) (U i) ∧ IsOpen (ψ i '' U i)) ∧
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ a b : Fin n,
      ‖iteratedFDeriv ℝ m (fun z => ((X i).data.S.base.metric (T i)).inner (ψ i z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (ψ i) z
            (EuclideanSpace.single a 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (ψ i) z
            (EuclideanSpace.single b 1)) - if a = b then 1 else 0) x‖ ≤ ε

/-- **The splitting coordinates converge to the last `n - 2` coordinate projections**
(hypothesis (v), line 7177): `y i j (T i) ∘ ψ i → (z ↦ z_{j+2})` in every `C^m` norm on every
compact set. -/
def SplitCoordinatesConverge (X : ℕ → ClosedUnitRicciSource.{u} E) (n : ℕ) (T : ℕ → ℝ)
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ j : Fin (n - 2),
      ‖iteratedFDeriv ℝ m (fun z => y i j (T i) (ψ i z) - z ⟨j.1 + 2, by omega⟩) x‖ ≤ ε

/-- **Bamler III, `Lem_weak_bckwds_pseudo`** (lines 7165–7181). Rows `X i` on compact
manifolds, with times `T i` and backward windows `[T i - D i, T i]` of length `D i → ∞`
inside the regular domain and the kernel interval. Splitting maps `y i : Mᵢ → ℝ^{n-2}`
solve the heat equation `□ y = 0` on the window. Suppose that for some `Y` and `ε i → 0`:
(i) `𝒩_{pᵢ,Tᵢ}(1) ≥ -Y`; (ii) `(pᵢ, Tᵢ)` is `(εᵢ, 1)`-selfsimilar; (iii) it is
`(εᵢ, 1)`-static (scale-normalized form, as in the consumer
`CentredBlowDownSubseqEntropyStatement`; the literal form implies it,
`isScaleNormalizedAlmostStatic_of_isAlmostStatic`); (iv) `y i` is a strong
`(n - 2, εᵢ, 1)`-splitting map at `(pᵢ, Tᵢ)`; (v) `(Mᵢ, g_{i,Tᵢ}, pᵢ) → (ℝⁿ, 0)` in the
pointed Cheeger–Gromov sense, with `y i (Tᵢ)` converging to the projection onto the last
`n - 2` factors. Then `𝒩_{pᵢ,Tᵢ}(1) → 0`.

*Why true.* Lines 7183 onward: pass to an `𝔽`-limit. By `Thm_SS_dimension_bound_limit` and
`Thm_limit_from_almost_cone`, its regular part splits as `(M'∞ × ℝ^{n-2}) × ℝ₋`. The
time-`0` slice is smooth flat `ℝⁿ` by (v), so the limit is static Euclidean space and the
limit entropy `W∞` vanishes. Statement only; the proof belongs to Lane C. -/
def LemWeakBckwdsPseudoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (T D ε : ℕ → ℝ)
    (p : ∀ i, (X i).data.M) (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  Tendsto D atTop atTop → (∀ i, 0 < ε i) → Tendsto ε atTop (𝓝 0) →
  (∀ i, Icc (T i - D i) (T i) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ T i - D i) → (∀ i, T i ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (T i - D i) (T i) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (T i - D i) (T i), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x) (Icc (T i - D i) (T i)) s) →
  (∀ i, -Y ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel (T i - 1) (T i) (p i)) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (T i) (ε i) 1 (p i)) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (T i) (ε i) 1 (p i)) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (T i) (ε i) 1 (p i)
    (y i)) →
  EuclideanChartsConverge X n T p U ψ → SplitCoordinatesConverge X n T ψ y →
  Tendsto (fun i => pointedNashEntropy (X i).data.S.base.metric (X i).kernel (T i - 1) (T i)
    (p i)) atTop (𝓝 0)

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218Closure
import DifferentialGeometry.Geometry.Metric.Approximation.ConvergenceIsometry

/-! # ConeALE box #7: Theorem 2.18, tangent cones of `X` come from static-cone tangent flows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18
(`Thm_metric_soliton_limit_main`, l.746–772), whose l.769 imports Assertion (e) of Theorem 2.16
(l.727–730): "if `(X', d', x')` is obtained using a sequence of blow-up factors `λ_j → ∞`, then
the same sequence produces a tangent flow of `𝒳` at any point in `{x} × (-T_∞, 0)` that is a
static cone and whose time-slices are isometric to `(X', d')`"; for 2.18 this is read with
"tangent cones … corresponding to `𝔽`-limits that are Ricci flat on their regular part"
(l.769), proof l.7660–7661. The target is `BamStructBoxes.bamStruct_thm_2_18e_Statement`
(frozen by Lane C), stated at the slice `t = -1`, where `d_{-1} = |-1|^{1/2} d = d`.

## Route

1. The witness `Wt` is the one produced by box #5 (`bamStruct_thm_2_18_of_children`), with the
   same hypotheses.
2. The tangent clause holds for **every** `Thm218Witness`: it only uses the slice map
   `φ_{-1} = Wt.Sm.phi (-1)`, which is an isometry `(𝒳_{-1}, d_{-1}) ≃ᵢ (X, d)` because
   `solitonScale (-1) = 1` (proved, `box218eSliceIso`). Pointed Gromov–Hausdorff convergence of
   the blow-ups of `(X, d, x)` therefore transfers to the blow-ups of `(𝒳_{-1}, d_{-1}, y)` for
   every `y` with `φ_{-1}(y) = x` (`comap_source_isometry`).
3. The one new child, `Box218TangentFlowStatement`, is model-free: it is stated for the metric
   slice `𝒳_{-1}` itself.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## The child -/

/-- **Child (tangent cones of `𝒳_{-1}` give static-cone tangent flows).** Under the hypothesis
of Theorem 2.18 (`𝒩_{x_∞}(τ) = W` on `(0, T_∞)`), for every point `y` of the slice `𝒳_{-1}`,
every sequence of blow-up factors `λ_j → ∞` and every complete proper pointed Gromov–Hausdorff
limit `(X', d', x')` of `(𝒳_{-1}, λ_j d_{-1}, y)`, after passing to a subsequence the same
factors produce a tangent flow `Q` of `𝒳` at `y` which is fully defined over `(-∞, 0]`, future
continuous, `H_n`-concentrated, and whose restriction to `t < 0` is a static cone with model
space `X'`.
*Source:* l.769 (2.18 inherits 2.16(e)), 2.16(e) at l.727–730, proof l.7660–7661.
*Why true:* `R` is locally bounded on `ℛ_{-1}` (`τ(R + |∇f|²) = f - W`, `R ≥ 0`, l.7655–7658),
so blow-ups at `y` have `R = 0` and hence `Ric = 0` on their regular part (`□R = 2|Ric|²`).
Tangent flows exist along a subsequence by `𝔽`-compactness (journal Thm 7.6), lie in
`𝔽^*_{(-∞,0]}(H_n)` (fully defined, future continuous, `H_n`-concentrated; Bamler III §2.3,
Thm 2.5 / box #2), and are metric solitons (Thm 2.6, box #9). Being Ricci flat on `ℛ`, they are
static by Thm 2.16, hence static cones; Claim 22.10 upgrades the Gromov–`W₁` convergence of the
slices to pointed GH convergence, so every slice is isometric to the GH limit `X'` (proper
pointed GH limits are unique up to isometry), and the static cone model can be taken on `X'`.
The conclusion is existential in `Q`, so the freedom of `𝔽`-limits up to a null set of times is
harmless. Only the slice `t = -1` is used, where the blow-up of `(𝒳_t, d_t)` matches that of
`(X, d)` without rescaling the factors. -/
def Box218TangentFlowStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (h1 : (-1 : ℝ) ∈ L.limit.times) (y : L.flow.Slice ⟨-1, h1⟩) (lam : ℕ → ℝ≥0)
      [hlam : ∀ j, NeZero (lam j)],
      Tendsto (fun j => (lam j : ℝ)) atTop atTop →
      ∀ (X' : Type) [MetricSpace X'] [CompleteSpace X'] [ProperSpace X'] (x' : X'),
        ConeALE.PointedGHConverges
          (X := fun j => ScaledMetric (lam j) (L.flow.Slice ⟨-1, h1⟩))
          (fun _ => ScaledMetric.mk y) x' →
        ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ Q : MetricFlowPair.{0} (Iic (0 : ℝ)),
          @IsTangentFlowAlong _ L.flow ⟨-1, h1⟩ y Q (lam ∘ g)
            (fun j => hlam (g j)) ∧ Q.IsFullyDefinedOn (Iic 0) ∧
          Q.flow.IsFutureContinuous ∧
          Q.flow.IsHConcentrated (bamlerHn n) ∧
          ∃ (_ : MeasurableSpace X') (_ : BorelSpace X'),
            Nonempty (StaticConeModel
              (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow X')

/-! ## Proved steps -/

/-- `solitonScale (-1) = 1`: at `t = -1` slice and model distances agree. -/
theorem solitonScale_neg_one : solitonScale (-1) = 1 := by
  simp [solitonScale]

/-- At `t = -1` the slice map of a soliton model, rescaled by any factor `c`, is an isometric
equivalence of the rescaled slice onto the rescaled model space. -/
def box218eSliceIso {I : Set ℝ} {hI : IsSolitonTimes I} {F : MetricFlow.{0} I}
    {μ : F.ConjugateHeatFlow} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (Sm : SolitonModel hI F μ X) (h1 : (-1 : ℝ) ∈ I) (c : ℝ≥0) :
    ScaledMetric c (F.Slice ⟨-1, h1⟩) ≃ᵢ ScaledMetric c X where
  toFun z := ScaledMetric.mk (Sm.phi ⟨-1, h1⟩ z.val)
  invFun w := ScaledMetric.mk (Sm.phiInv ⟨-1, h1⟩ w.val)
  left_inv z := by simp
  right_inv w := by simp
  isometry_toFun := Isometry.of_dist_eq fun a b => by
    rw [ScaledMetric.dist_def, ScaledMetric.dist_def, Sm.dist_eq ⟨-1, h1⟩ a.val b.val]
    simp [solitonScale_neg_one]

/-- **The tangent clause for every witness.** For any `Thm218Witness`, the child applied at the
preimage `y` of `x` under `φ_{-1}` gives the conclusion of box #7. -/
theorem box218e_of_witness (htf : Box218TangentFlowStatement) {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ)
    (hW : ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W)
    (h1 : (-1 : ℝ) ∈ L.limit.times) (Wt : Thm218Witness L W) :
    ∀ (x : Wt.X) (lam : ℕ → ℝ≥0) [hlam : ∀ j, NeZero (lam j)],
      Tendsto (fun j => (lam j : ℝ)) atTop atTop →
      ∀ (X' : Type) [MetricSpace X'] [CompleteSpace X'] [ProperSpace X'] (x' : X'),
        ConeALE.PointedGHConverges (X := fun j => ScaledMetric (lam j) Wt.X)
          (fun _ => ScaledMetric.mk x) x' →
        ∀ y : L.flow.Slice ⟨-1, h1⟩, Wt.Sm.phi ⟨-1, h1⟩ y = x →
          ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ Q : MetricFlowPair.{0} (Iic (0 : ℝ)),
            @IsTangentFlowAlong _ L.flow ⟨-1, h1⟩ y Q (lam ∘ g)
              (fun j => hlam (g j)) ∧ Q.IsFullyDefinedOn (Iic 0) ∧
            Q.flow.IsFutureContinuous ∧
            Q.flow.IsHConcentrated (bamlerHn n) ∧
            ∃ (_ : MeasurableSpace X') (_ : BorelSpace X'),
              Nonempty (StaticConeModel
                (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow X') := by
  intro x lam hlam hlim X' _ _ _ x' hGH y hy
  refine htf L W hW h1 y lam hlim X' x' ?_
  refine GC.MetricGeometry.PointedGHConverges.comap_source_isometry hGH
    (fun j => box218eSliceIso Wt.Sm h1 (lam j)) fun j => ?_
  change ScaledMetric.mk (Wt.Sm.phi ⟨-1, h1⟩ y) = ScaledMetric.mk x
  rw [hy]

/-- **ConeALE box #7, `bamStruct_thm_2_18e`, over named children.** The witness is the one from
box #5 (`bamStruct_thm_2_18_of_children`, same inputs); the one new child is
`Box218TangentFlowStatement`. -/
theorem bamStruct_thm_2_18e_of_children
    (hbridge : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRowBridgeStatement n)
    (h1569 : ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n 4)
    (hN : ∀ (n : ℕ) [NeZero n], RowBridgeNashTransportStatement n)
    (hSol : ∀ (n : ℕ) [NeZero n], RowBridgeSolitonTransportStatement n)
    (hfin : Box218SolitonFiniteStatement) (h24b : BamStructBoxes.bamStruct_thm_2_4b_Statement)
    (hstruct : Box218RegularStructureStatement) (hmink : Box218MinkowskiStatement)
    (htan : Box218TangentConeStatement) (hcone : Box218ConeOrPositiveStatement)
    (horb : Box218OrbifoldStatement) (htf : Box218TangentFlowStatement) :
    BamStructBoxes.bamStruct_thm_2_18e_Statement := by
  intro n _ Y₀ τ₀ Tinf L W hW h1
  obtain ⟨Wt⟩ := bamStruct_thm_2_18_of_children hbridge h1569 hcsr hN hSol hfin h24b hstruct
    hmink htan hcone horb L W hW
  exact ⟨Wt, box218e_of_witness htf L W hW h1 Wt⟩

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreKidsProof

/-! # The past flat limit charts over the developing charts and `Γ = 1`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7101–7146). `CentredPastFlatLimitChartsStatement` (child A1 of
`CentredFlatCoreKidsProof.lean`) is closed here over two children, split at line 7145:

* `CentredPastFlatDevelopingChartsStatement` (lines 7101–7144): along a subsequence there
  are centred smooth charts on open domains exhausting `ℝ⁴`, **not assumed injective**, in
  which the metrics converge to the Euclidean metric on the past window
  `[zᵢ - 1/8, zᵢ - 1/16]`. These are the developing charts of the constant flow on
  `ℝ⁴/Γ` (the component of `ℛ_{(-3/2,-1)}` through `x∞`), read in the rows;
* `CentredPastFlatChartsInjectiveStatement` (line 7145, `HKThmNLC`, so `Γ = 1`): for every
  subsequence and every such developing charts, on every ball `B(0, R)` the charts are
  eventually injective with open image.

The assembly (`centredPastFlatLimitCharts_of_children`) is generic: the proved lemma
`CentredDevelopingCharts.exists_centredChartsRegular` drops finitely many rows and shrinks
the domains to balls `B(0, Rᵢ + 1)` with `Rᵢ → ∞` (a `Nat.findGreatest` diagonal).

The window is covered by the row regularity binder: `splittingStart_le_pastWindow` gives
`splittingStart zᵢ δᵢ 1 ≤ zᵢ - 1/8` for `0 < δᵢ ≤ 1/100`.

No `hCharts`, Prop 17.3, Cor 17.2, `Unif`, `hOther`, Nash-transfer, all-`Δ` or
`CentredSplitStaticLimit` (E2″, downstream of the flat core) input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The window lies in the row regularity binder -/

/-- For `0 < δ ≤ 1/100` the splitting window starts before the past window `[T - 1/8, …]`. -/
theorem splittingStart_le_pastWindow {T δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 100) :
    splittingStart T δ 1 ≤ T - 1 / 8 := by
  have h100 : 100 ≤ δ⁻¹ := by
    rw [← one_div, le_div_iff₀ hδ]
    linarith
  simp only [splittingStart, one_pow, mul_one]
  linarith

/-- The past window `[T - 1/8, T - 1/16]` lies in any regular interval
`[splittingStart T δ 1, T + 100]` with `0 < δ ≤ 1/100`. -/
theorem pastWindow_subset_regular (X : ClosedUnitRicciSource.{u} E) {T δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 100) (hreg : Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular) :
    Icc (T - 1 / 8) (T - 1 / 16) ⊆ X.domain.regular := by
  refine (Icc_subset_Icc (splittingStart_le_pastWindow hδ hδ') ?_).trans hreg
  linarith

/-! ## Developing charts -/

/-- Centred developing charts: the clauses of `CentredChartsRegular` without injectivity and
open image. Open domains containing `0` and exhausting `ℝ⁴`, `χ i 0 = p i`, and smooth maps. -/
def CentredDevelopingCharts (X : ℕ → ClosedUnitRicciSource.{u} E) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M) : Prop :=
  (∀ i, IsOpen (U i) ∧ (0 : EuclideanSpace ℝ (Fin 4)) ∈ U i ∧ χ i 0 = p i) ∧
  (∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∀ᶠ i in atTop, K ⊆ U i) ∧
  (∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ∞ (χ i) (U i))

/-- **Shrinking developing charts to centred charts.** If developing charts are eventually
injective with open image on every ball `B(0, R)`, then after dropping finitely many rows
the balls `B(0, Rᵢ + 1)`, `Rᵢ → ∞`, are domains of centred charts. -/
theorem CentredDevelopingCharts.exists_centredChartsRegular
    {X : ℕ → ClosedUnitRicciSource.{u} E} {p : ∀ i, (X i).data.M}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin 4))}
    {χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M} (hdev : CentredDevelopingCharts X p U χ)
    (hinj : ∀ R : ℝ, ∀ᶠ i in atTop,
      InjOn (χ i) (Metric.ball 0 R) ∧ IsOpen (χ i '' Metric.ball 0 R)) :
    ∃ M : ℕ, ∃ U' : ℕ → Set (EuclideanSpace ℝ (Fin 4)),
      CentredChartsRegular (fun i => X (i + M)) (fun i => p (i + M)) U'
        (fun i => χ (i + M)) := by
  classical
  let Q : ℕ → ℕ → Prop := fun i n =>
    Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) ((n : ℝ) + 1) ⊆ U i ∧
      InjOn (χ i) (Metric.ball 0 ((n : ℝ) + 1)) ∧ IsOpen (χ i '' Metric.ball 0 ((n : ℝ) + 1))
  have hQ : ∀ n : ℕ, ∀ᶠ i in atTop, Q i n := by
    intro n
    filter_upwards [hdev.2.1 _ (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4))
      ((n : ℝ) + 1)), hinj ((n : ℝ) + 1)] with i hi hi'
    exact ⟨Metric.ball_subset_closedBall.trans hi, hi'⟩
  obtain ⟨M, hM⟩ := (hQ 0).exists_forall_of_atTop
  let r : ℕ → ℕ := fun i => Nat.findGreatest (Q (i + M)) i
  have hr : ∀ i, Q (i + M) (r i) := fun i => Nat.findGreatest_spec (Nat.zero_le i)
    (hM (i + M) (Nat.le_add_left M i))
  refine ⟨M, fun i => Metric.ball 0 ((r i : ℝ) + 1), ⟨fun i => ⟨Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity), (hdev.1 (i + M)).2.2⟩, ?_, fun i =>
    ⟨(hdev.2.2 (i + M)).mono (hr i).1, (hr i).2.1, (hr i).2.2⟩⟩⟩
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin 4))
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have hev : ∀ᶠ i in atTop, Q (i + M) n :=
    (tendsto_add_atTop_nat M).eventually (hQ n)
  filter_upwards [hev, eventually_ge_atTop n] with i hi hni
  have hle : n ≤ r i := Nat.le_findGreatest hni hi
  refine hR.trans (Metric.ball_subset_ball ?_)
  have : (n : ℝ) ≤ r i := by exact_mod_cast hle
  linarith

/-! ## The children -/

/-- **Child A1a: the past flat developing charts** (`Lem_improve_rrm_10`, TeX lines
7101–7144). Same hypotheses as `CentredPastFlatLimitChartsStatement`. Along a subsequence
there are centred smooth charts `χ i` on open domains exhausting `ℝ⁴`, not necessarily
injective, in which the metrics converge to the Euclidean metric on the past window
`[zᵢ - 1/8, zᵢ - 1/16]`.

*Why true.* (Units `r = 1`.) `𝔽`-convergence of the rows (lines 7102–7106), smooth on `ℛ`;
the Claim (lines 7111–7119, `r_Rm(pᵢ, zᵢ) ≥ 1`) gives a regular limit `x∞` of the centres;
the coordinates converge on `ℛ` (lines 7128–7129); by `Thm_limit_from_strong_splitting`,
`Prop_eps_reg_codim_2` and `Thm_limit_from_static` the past part splits off `ℝ²` and is
flat (lines 7130–7135); the fiber floor (`Dᵢ → ∞`) gives a complete flat fiber through
`x∞` (lines 7137–7140), so the component of `ℛ_{(z∞ - 1/4, z∞)}` through `x∞` is a constant
flow on a complete flat `ℝ⁴/Γ` (lines 7141–7144). Its developing map
`ℝ⁴ → ℝ⁴/Γ` (the exponential map at `x∞`) composed with the convergence charts, on balls of
radii `→ ∞` (diagonal), and recentred at the lifts of `pᵢ` (translation; the limit
`⟪v, w⟫` is translation invariant), gives the charts; compactness of `[-1/8, -1/16]` in the
open time interval of the component gives convergence on the window. The window lies in the
row regular set (`pastWindow_subset_regular`).

*Strictly smaller.* No injectivity and no open image: `Γ` is not identified. -/
def CentredPastFlatDevelopingChartsStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
      (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M),
      CentredDevelopingCharts (fun i => X (φ i)) (fun i => p (φ i)) U χ ∧
      FlatWindowConverges (fun i => X (φ i)) (fun i => (z (φ i)).time) χ (-1 / 8) (-1 / 16)

/-- **Child A1b: `Γ = 1`, injectivity of the developing charts** (`Lem_improve_rrm_10`, TeX
line 7145, `HKThmNLC`). Same hypotheses as `CentredPastFlatLimitChartsStatement`. For every
subsequence `φ` and every family of centred developing charts in which the metrics converge
to the Euclidean metric on the past window, on every ball `B(0, R)` the charts are
eventually injective with open image.

*Why true.* Open image: on `B(0, R)` the pulled-back metrics are eventually close to `δ`,
so `dχᵢ` is injective, hence invertible (`finrank E = 4`), and `χᵢ` is a local
diffeomorphism (inverse function theorem); injective local diffeomorphisms are open.
Injectivity: suppose it fails along a further subsequence. The hypotheses pass to
subsequences, so the source's argument applies to it: the entropy bound
`𝒩 ≥ -A` and `HKThmNLC` give the flat limit component `ℝ⁴/Γ` positive asymptotic volume
ratio, so `Γ` is finite and torsion free, hence trivial, and the component is flat `ℝ⁴`
(line 7145). So along a further subsequence the metric balls `B(pᵢ, 3R)` at a window time
are `C²`-close to Euclidean balls through injective charts `ψᵢ` with `ψᵢ 0 = pᵢ`. Then
`fᵢ = ψᵢ⁻¹ ∘ χᵢ` is defined on `B(0, R)` (the images have length distance `≤ (1 + o(1)) R`
from `pᵢ`), fixes `0`, and intertwines two metrics `C¹`-close to `δ`; so `dfᵢ` is close
to orthogonal and `d²fᵢ → 0` (transformation law of the Christoffel symbols), whence `fᵢ`,
and so `χᵢ`, is injective on the convex ball `B(0, R)`: a contradiction. The window lies
in the row regular set (`pastWindow_subset_regular`).

*Strictly smaller.* No charts are produced; the charts are given. -/
def CentredPastFlatChartsInjectiveStatement (E : Type uE) [NormedAddCommGroup E]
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
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M),
  CentredDevelopingCharts (fun i => X (φ i)) (fun i => p (φ i)) U χ →
  FlatWindowConverges (fun i => X (φ i)) (fun i => (z (φ i)).time) χ (-1 / 8) (-1 / 16) →
    ∀ R : ℝ, ∀ᶠ i in atTop, InjOn (χ i) (Metric.ball 0 R) ∧ IsOpen (χ i '' Metric.ball 0 R)

/-! ## The assembly -/

/-- **`CentredPastFlatLimitChartsStatement` over its two children.** Take the developing
charts of A1a, apply A1b to them, and shrink with
`CentredDevelopingCharts.exists_centredChartsRegular`; the window convergence passes to the
tail subsequence `i ↦ i + M`. -/
theorem centredPastFlatLimitCharts_of_children
    (hA1a : CentredPastFlatDevelopingChartsStatement.{u} E)
    (hA1b : CentredPastFlatChartsInjectiveStatement.{u} E) :
    CentredPastFlatLimitChartsStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨φ, hφ, U, χ, hdev, hflat⟩ := hA1a hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have hinj := hA1b hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 φ hφ U χ hdev hflat
  obtain ⟨M, U', hreg⟩ := hdev.exists_centredChartsRegular hinj
  have hM : StrictMono fun i : ℕ => i + M := fun a b hab => Nat.add_lt_add_right hab M
  exact ⟨fun i => φ (i + M), hφ.comp hM, U', fun i => χ (i + M), hreg, hflat.subseq hM⟩

end RicciFlow.Bamler.Structure
